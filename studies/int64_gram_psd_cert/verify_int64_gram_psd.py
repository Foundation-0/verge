"""Deterministic exact-integer Gram-residual Gershgorin PSD certification.

Trusted path: exact int / Fraction only, signed int64 overflow guards.
Untrusted path: find_approx_factor uses float Cholesky plus rounding and
only proposes an integer factor.  A proposal never proves anything by
itself; certify_psd_int64 recomputes E = M - G*G^T exactly and checks
the strict Gershgorin margin u > 0.

Theorem: if E is strictly diagonally dominant with positive diagonal
then E is positive definite.  Since G*G^T is positive semidefinite for
every real G, M = G*G^T + E is positive definite, and A = M / scale_f
is positive definite for scale_f > 0.
"""
import hashlib
import json
import math
import sys
from fractions import Fraction
from pathlib import Path

INT64_MIN = -9223372036854775808
INT64_MAX = 9223372036854775807

TOTAL = 0
FAILURES = 0
FAILURE_LABELS = []


def check(cond, label):
    global TOTAL, FAILURES
    TOTAL += 1
    if not cond:
        FAILURES += 1
        FAILURE_LABELS.append(label)
    return bool(cond)


def in_i64(v):
    return isinstance(v, int) and not isinstance(v, bool) and INT64_MIN <= v <= INT64_MAX


def is_int_matrix(mat, n):
    if not isinstance(mat, list) or len(mat) != n:
        return False
    for row in mat:
        if not isinstance(row, list) or len(row) != n:
            return False
        for v in row:
            if not isinstance(v, int) or isinstance(v, bool):
                return False
    return True


def certify_psd_int64(M, G, scale_f):
    """Trusted exact certifier. Returns a plain dict of exact ints/bools."""
    out = {
        "certified": False,
        "reasons": [],
        "u": None,
        "u_via_double_diag": None,
        "g_max": None,
        "m_max": None,
        "bound": None,
        "bound_ok": False,
        "compact_sufficient_ok": None,
        "n": None,
        "scale_f": scale_f if isinstance(scale_f, int) and not isinstance(scale_f, bool) else None,
        "e_diag_min": None,
    }
    if not isinstance(scale_f, int) or isinstance(scale_f, bool) or scale_f <= 0:
        out["reasons"].append("invalid_scale_f")
        return out
    if not isinstance(M, list) or not isinstance(G, list) or len(M) == 0 or len(M) != len(G):
        out["reasons"].append("shape_mismatch")
        return out
    n = len(M)
    out["n"] = n
    if not is_int_matrix(M, n) or not is_int_matrix(G, n):
        out["reasons"].append("non_integer_or_ragged")
        return out
    for i in range(n):
        for j in range(n):
            if not in_i64(M[i][j]) or not in_i64(G[i][j]):
                out["reasons"].append("entry_outside_int64")
                return out
    for i in range(n):
        for j in range(i + 1, n):
            if M[i][j] != M[j][i]:
                out["reasons"].append("asymmetric_M")
                return out
    for i in range(n):
        for j in range(i + 1, n):
            if G[i][j] != 0:
                out["reasons"].append("G_not_lower_triangular")
                return out
    g_max = 0
    m_max = 0
    for i in range(n):
        for j in range(n):
            if abs(G[i][j]) > g_max:
                g_max = abs(G[i][j])
            if abs(M[i][j]) > m_max:
                m_max = abs(M[i][j])
    out["g_max"] = g_max
    out["m_max"] = m_max
    # Conservative analytical int64 bound, computed with exact Python ints
    # only to test the bound itself against INT64_MAX.
    n_sq = n * g_max * g_max
    bound = (n + 2) * (m_max + n_sq)
    out["bound"] = bound
    out["bound_ok"] = bound <= INT64_MAX
    if m_max <= n_sq:
        out["compact_sufficient_ok"] = (4 * n * (n + 3) * g_max * g_max) < INT64_MAX
    else:
        out["compact_sufficient_ok"] = False
    if not out["bound_ok"]:
        out["reasons"].append("overflow_guard_bound")
        return out
    # Exact Gram residual with step-by-step int64 range checks.
    E = [[0] * n for _ in range(n)]
    for i in range(n):
        for j in range(n):
            acc = 0
            for k in range(n):
                prod = G[i][k] * G[j][k]
                if not in_i64(prod):
                    out["reasons"].append("overflow_product")
                    return out
                acc_new = acc + prod
                if not in_i64(acc_new):
                    out["reasons"].append("overflow_partial_sum")
                    return out
                acc = acc_new
            e_val = M[i][j] - acc
            if not in_i64(e_val):
                out["reasons"].append("overflow_residual")
                return out
            E[i][j] = e_val
    u = None
    u2 = None
    e_diag_min = None
    for i in range(n):
        row_abs_sum = 0
        for j in range(n):
            nxt = row_abs_sum + abs(E[i][j])
            if not in_i64(nxt):
                out["reasons"].append("overflow_row_sum")
                return out
            row_abs_sum = nxt
        off_abs = row_abs_sum - abs(E[i][i])
        margin = E[i][i] - off_abs
        margin2 = 2 * E[i][i] - row_abs_sum
        if not in_i64(margin) or not in_i64(margin2):
            out["reasons"].append("overflow_margin")
            return out
        if margin != margin2:
            out["reasons"].append("margin_identity_failed")
            return out
        if u is None or margin < u:
            u = margin
        if u2 is None or margin2 < u2:
            u2 = margin2
        if e_diag_min is None or E[i][i] < e_diag_min:
            e_diag_min = E[i][i]
    out["u"] = u
    out["u_via_double_diag"] = u2
    out["e_diag_min"] = e_diag_min
    if u is not None and u > 0 and e_diag_min is not None and e_diag_min > 0:
        out["certified"] = True
    else:
        out["reasons"].append("gershgorin_margin_not_positive")
    return out


def find_approx_factor(M, delta=0):
    """Untrusted proposal only: float Cholesky of M - delta*I, rounded.

    Returns an integer lower-triangular matrix, or None when the float
    shifted matrix is not numerically positive definite.  The caller must
    still pass any proposal through certify_psd_int64.
    """
    n = len(M)
    F = [[float(M[i][j]) - (float(delta) if i == j else 0.0) for j in range(n)] for i in range(n)]
    L = [[0.0] * n for _ in range(n)]
    for i in range(n):
        for j in range(i + 1):
            s = F[i][j]
            for k in range(j):
                s -= L[i][k] * L[j][k]
            if i == j:
                if not (s > 0.0) or math.isnan(s) or math.isinf(s):
                    return None
                L[i][j] = math.sqrt(s)
            else:
                if L[j][j] == 0.0:
                    return None
                L[i][j] = s / L[j][j]
    G = [[0] * n for _ in range(n)]
    for i in range(n):
        for j in range(i + 1):
            x = L[i][j]
            if x >= 0.0:
                G[i][j] = int(math.floor(x + 0.5))
            else:
                G[i][j] = -int(math.floor(-x + 0.5))
    return G


def bareiss_det(mat):
    """Exact fraction-free determinant (integer Bareiss), independent oracle."""
    n = len(mat)
    if n == 0:
        return 1
    A = [row[:] for row in mat]
    sign = 1
    prev = 1
    for k in range(n - 1):
        if A[k][k] == 0:
            swap = -1
            for r in range(k + 1, n):
                if A[r][k] != 0:
                    swap = r
                    break
            if swap < 0:
                return 0
            A[k], A[swap] = A[swap], A[k]
            sign = -sign
        for i in range(k + 1, n):
            for j in range(k + 1, n):
                A[i][j] = (A[i][j] * A[k][k] - A[i][k] * A[k][j]) // prev
            A[i][k] = 0
        prev = A[k][k]
        if prev == 0:
            return 0
    return sign * A[n - 1][n - 1]


def leading_principal_minors_pd(M):
    """Sylvester oracle: all leading principal minors strictly positive."""
    n = len(M)
    minors = []
    all_pos = True
    for k in range(1, n + 1):
        prefix = [row[:k] for row in M[:k]]
        d = bareiss_det(prefix)
        minors.append(d)
        if not (d > 0):
            all_pos = False
    return all_pos, minors


def frac_str(fr):
    return str(fr.numerator) + "/" + str(fr.denominator)


def mat_zero(n):
    return [[0] * n for _ in range(n)]


def fam_tridiag(n):
    S = 1000000
    M = mat_zero(n)
    for i in range(n):
        M[i][i] = 3 * S
        if i + 1 < n:
            M[i][i + 1] = -S
            M[i + 1][i] = -S
    return M, S, S // 2


def fam_hilbert(n):
    L = 1
    for d in range(1, 2 * n):
        L = L * d // math.gcd(L, d)
    K = 1000000
    shift = K * L // 50
    M = mat_zero(n)
    for i in range(n):
        for j in range(n):
            val = Fraction(K * L, i + j + 1)
            M[i][j] = val.numerator // val.denominator
        M[i][i] += shift
    scale_f = K * L
    delta = shift // 2
    return M, scale_f, delta


def fam_gram_dense(n):
    # Exact construction: lower-triangular integer B with large diagonal,
    # scaled by 1000.  M = B*B^T + delta*I is dense and positive definite.
    B = mat_zero(n)
    for i in range(n):
        for j in range(i + 1):
            if j == i:
                B[i][j] = 8000 + 1000 * ((i % 3) + 1)
            else:
                B[i][j] = ((i * 7 + j * 13 + (i * j) % 5) % 5) - 2
                B[i][j] *= 1000
    delta = 10000000
    M = mat_zero(n)
    for i in range(n):
        for j in range(n):
            s = 0
            for k in range(n):
                s += B[i][k] * B[j][k]
            M[i][j] = s
        M[i][i] += delta
    return M, 1000000, delta


def fam_near_singular(n, eps_num):
    # Cleared form of v*v^T + (eps_num/10^6)*I scaled by 10^6: eps_num here
    # is the diagonal shift in cleared units, recorded exactly.
    v = [((i * 3 + 1) % 5) - 1 for i in range(n)]
    for i in range(n):
        if v[i] == 0:
            v[i] = 1
    Q = 1000000
    M = mat_zero(n)
    for i in range(n):
        for j in range(n):
            M[i][j] = Q * v[i] * v[j]
        M[i][i] += eps_num
    return M, Q, eps_num // 2


def record_case(cases, label, M, scale_f, delta, want_certified):
    G = find_approx_factor(M, delta)
    if G is None:
        rec = {"label": label, "n": len(M), "scale_f": scale_f,
               "delta": delta, "factor_found": False, "certified": False,
               "u": None, "bound_ok": False, "g_max": None, "reasons": ["factorisation_failed"]}
        cases.append(rec)
        check(not want_certified, label + ":expected_abstention_factor_failed")
        return rec
    res = certify_psd_int64(M, G, scale_f)
    rec = {"label": label, "n": len(M), "scale_f": scale_f, "delta": delta,
           "factor_found": True, "certified": res["certified"], "u": res["u"],
           "u_via_double_diag": res["u_via_double_diag"], "bound_ok": res["bound_ok"],
           "compact_sufficient_ok": res["compact_sufficient_ok"],
           "bound": res["bound"], "g_max": res["g_max"], "m_max": res["m_max"],
           "e_diag_min": res["e_diag_min"], "reasons": res["reasons"]}
    cases.append(rec)
    check(res["certified"] == want_certified, label + ":certified_matches_expectation")
    if want_certified:
        check(res["u"] is not None and res["u"] > 0, label + ":u_positive")
        check(res["bound_ok"], label + ":bound_ok")
    return rec


def exact_gg_residual_margin(M, G):
    n = len(M)
    E = [[0] * n for _ in range(n)]
    for i in range(n):
        for j in range(n):
            s = 0
            for k in range(n):
                s += G[i][k] * G[j][k]
            E[i][j] = M[i][j] - s
    u = None
    for i in range(n):
        off = 0
        for j in range(n):
            if j != i:
                off += abs(E[i][j])
        mgn = E[i][i] - off
        if u is None or mgn < u:
            u = mgn
    return E, u


def main():
    here = Path(__file__).resolve().parent
    cert_path = here / "INT64_GRAM_PSD_CERT.json"
    cases = []
    crosscheck = {"compared": 0, "agree": 0, "false_positives": 0, "missed_positives": 0}
    n64_total = 0
    n64_certified = 0

    def crosscheck_case(label, M, scale_f, delta):
        G = find_approx_factor(M, delta)
        if G is None:
            check(False, label + ":crosscheck_factor_missing")
            return None
        res = certify_psd_int64(M, G, scale_f)
        oracle_pd, minors = leading_principal_minors_pd(M)
        crosscheck["compared"] += 1
        if res["certified"] and not oracle_pd:
            crosscheck["false_positives"] += 1
        if oracle_pd and not res["certified"]:
            crosscheck["missed_positives"] += 1
        if res["certified"] == oracle_pd:
            crosscheck["agree"] += 1
        check(res["certified"] == oracle_pd, label + ":bareiss_agreement")
        check(all(d > 0 for d in minors) == oracle_pd, label + ":minor_signs")
        minor_strings = [str(d) for d in minors]
        return {"label": label, "n": len(M), "certified": res["certified"],
                "oracle_pd": oracle_pd, "u": res["u"], "minors": minor_strings}

    cross_records = []
    # Pillar 2 families.
    fam_specs = []
    for n in (4, 8, 16, 32, 64):
        fam_specs.append(("tridiag_n" + str(n), fam_tridiag(n)))
    for n in (4, 6, 8):
        fam_specs.append(("hilbert_n" + str(n), fam_hilbert(n)))
    for n in (8, 16, 32, 64):
        fam_specs.append(("gram_dense_n" + str(n), fam_gram_dense(n)))
    for n in (8, 16):
        fam_specs.append(("near_singular_eps1000000_n" + str(n), fam_near_singular(n, 1000000)))
    fam_specs.append(("near_singular_eps1_n8_expected_abstain", fam_near_singular(8, 1)))
    # Last entry handled specially below by label suffix.
    for label, (M, scale_f, delta) in fam_specs:
        want = not label.endswith("expected_abstain")
        rec = record_case(cases, label, M, scale_f, delta, want)
        if len(M) == 64:
            n64_total += 1
            if rec["certified"]:
                n64_certified += 1
        if len(M) <= 16 and want:
            cc = crosscheck_case(label, M, scale_f, delta)
            if cc is not None:
                cross_records.append(cc)
    check(crosscheck["compared"] > 0, "crosscheck_nonempty")
    if crosscheck["compared"] > 0:
        check(crosscheck["agree"] == crosscheck["compared"], "crosscheck_100pct_agreement")
        check(crosscheck["false_positives"] == 0, "crosscheck_zero_false_positives")
        check(crosscheck["missed_positives"] == 0, "crosscheck_zero_missed_positives")

    # Pillar 3: unshifted versus epsilon-shifted proposals.
    pillar3 = []
    p3_specs = []
    for n in (8, 16, 32, 64):
        p3_specs.append(("p3_tridiag_n" + str(n), fam_tridiag(n)))
        p3_specs.append(("p3_gram_dense_n" + str(n), fam_gram_dense(n)))
    for n in (16, 32, 64):
        p3_specs.append(("p3_gram_dense_extra_n" + str(n), fam_gram_dense(n)))
    unshifted_pass = 0
    shifted_pass = 0
    for label, (M, scale_f, delta) in p3_specs:
        G_u = find_approx_factor(M, 0)
        G_s = find_approx_factor(M, delta)
        if G_u is None:
            u_u = None
            cert_u = False
        else:
            r_u = certify_psd_int64(M, G_u, scale_f)
            u_u = r_u["u"]
            cert_u = r_u["certified"]
        if G_s is None:
            u_s = None
            cert_s = False
        else:
            r_s = certify_psd_int64(M, G_s, scale_f)
            u_s = r_s["u"]
            cert_s = r_s["certified"]
        if cert_u:
            unshifted_pass += 1
        if cert_s:
            shifted_pass += 1
        pillar3.append({"label": label, "n": len(M), "delta": delta,
                        "u_unshifted": u_u, "unshifted_certified": cert_u,
                        "u_shifted": u_s, "shifted_certified": cert_s})
        check(cert_s, label + ":shifted_certifies")
        check(u_s is not None and u_s > 0, label + ":shifted_u_positive")
    p3_total = len(pillar3)

    # Pillar 4: adversarial negative controls. Each must be rejected.
    adv = []

    def adv_add(name, M, G, scale_f, extra_exact=None):
        res = certify_psd_int64(M, G, scale_f)
        entry = {"name": name, "n": len(M) if isinstance(M, list) else None,
                 "certified": res["certified"], "u": res["u"],
                 "g_max": res["g_max"], "m_max": res["m_max"],
                 "bound_ok": res["bound_ok"], "bound": res["bound"],
                 "reasons": res["reasons"], "rejected": (not res["certified"])}
        if extra_exact is not None:
            entry["extra_exact"] = extra_exact
        adv.append(entry)
        check(not res["certified"], name + ":rejected")
        return entry

    # 1. Singular rank-deficient PSD matrix v*v^T with exact rank-1 factor.
    v1 = [1, 2, 3, 4]
    M1 = [[v1[i] * v1[j] * 1000000 for j in range(4)] for i in range(4)]
    G1 = mat_zero(4)
    for i in range(4):
        G1[i][0] = v1[i] * 1000
    adv_add("singular_rank_deficient", M1, G1, 1000000)
    # 2. Indefinite: cleared lambda_min = -1 with the same exact factor, E=-I.
    M2 = [[M1[i][j] - (1 if i == j else 0) for j in range(4)] for i in range(4)]
    adv_add("indefinite_tiny_negative_eigenvalue", M2, G1, 1000000)
    # 3. Asymmetric matrix.
    M3, s3, d3 = fam_tridiag(4)
    M3a = [row[:] for row in M3]
    M3a[0][1] += 7
    G3 = find_approx_factor(M3, d3)
    adv_add("asymmetric_matrix", M3a, G3, s3)
    # 4. Overflow attack: huge factor entries breach the analytical bound.
    M4 = [[0, 0], [0, 0]]
    M4[0][0] = 1000000000000000000
    M4[1][1] = 1000000000000000000
    G4 = [[10000000000, 0], [0, 10000000000]]
    adv_add("int64_overflow_attack", M4, G4, 1000000)
    # 5. Forged factor: triple the first diagonal entry of a valid factor.
    M5, s5, d5 = fam_gram_dense(8)
    G5base = find_approx_factor(M5, d5)
    G5 = [row[:] for row in G5base]
    G5[0][0] = G5[0][0] * 3
    _E5, u5_exact = exact_gg_residual_margin(M5, G5)
    adv_add("forged_corrupted_factor", M5, G5, s5, {"u_exact_recomputed": u5_exact})
    # 6. Invalid scale_f values are both rejected (one control).
    M6, _s6, d6 = fam_tridiag(4)
    G6 = find_approx_factor(M6, d6)
    r6a = certify_psd_int64(M6, G6, 0)
    r6b = certify_psd_int64(M6, G6, -5)
    adv.append({"name": "invalid_scale_f", "n": 4, "certified": r6a["certified"] or r6b["certified"],
                "u": None, "g_max": r6a["g_max"], "m_max": r6a["m_max"], "bound_ok": False,
                "bound": None, "reasons": sorted(set(r6a["reasons"] + r6b["reasons"])),
                "rejected": (not r6a["certified"]) and (not r6b["certified"])})
    check(not r6a["certified"] and not r6b["certified"], "invalid_scale_f:rejected")
    # 7. Boundary u = 0 exactly: rejected because strict positivity is required.
    G7 = [[1000, 0], [0, 1000]]
    E7 = [[10, 10], [10, 10]]
    M7 = [[G7[i][0] * G7[j][0] + G7[i][1] * G7[j][1] + E7[i][j] for j in range(2)] for i in range(2)]
    adv_add("boundary_u_zero", M7, G7, 1000000, {"u_exact_recomputed": 0})
    # 8. Near-miss sweep: off-diagonal 9 gives u=+1 (certifies), 10 gives
    # u=0 and 11 gives u=-1 (both rejected). One control, three sub-cases.
    near = []
    for off, want in ((9, True), (10, False), (11, False)):
        E8 = [[10, off], [off, 10]]
        M8 = [[G7[i][0] * G7[j][0] + G7[i][1] * G7[j][1] + E8[i][j] for j in range(2)] for i in range(2)]
        r8 = certify_psd_int64(M8, G7, 1000000)
        near.append({"off": off, "u": r8["u"], "certified": r8["certified"], "want_certified": want})
        check(r8["certified"] == want, "near_miss_off" + str(off) + ":outcome")
        check(r8["u"] == 10 - off, "near_miss_off" + str(off) + ":u_exact")
    adv.append({"name": "near_miss_u_flip", "n": 2,
                "certified": near[1]["certified"] or near[2]["certified"],
                "u": near[1]["u"], "g_max": 1000, "m_max": None, "bound_ok": True, "bound": None,
                "reasons": ["gershgorin_margin_not_positive"], "rejected": (not near[1]["certified"]) and (not near[2]["certified"]),
                "extra_exact": {"subcases": near}})
    adv_kills = 0
    for entry in adv:
        if entry["rejected"]:
            adv_kills += 1
    check(len(adv) == 8, "adversarial_control_count_8")
    check(adv_kills == 8, "adversarial_kill_rate_8_of_8")

    # Deterministic certificate: sorted keys, exact ints only.
    cert = {
        "adversarial_controls": adv,
        "adversarial_kill_rate": str(adv_kills) + "/8",
        "bareiss_crosscheck": {
            "agree": crosscheck["agree"],
            "compared": crosscheck["compared"],
            "false_positives": crosscheck["false_positives"],
            "missed_positives": crosscheck["missed_positives"],
            "records": cross_records,
        },
        "cases": cases,
        "compact_sufficient_condition": "4*n*(n+3)*g_max^2 < 2^63-1 when m_max <= n*g_max^2",
        "failures": FAILURES,
        "failure_labels": FAILURE_LABELS,
        "families": ["tridiag", "hilbert", "gram_dense", "near_singular"],
        "gershgorin_definition": "u = min_i (2*E[i][i] - sum_j |E[i][j]|), E = M - G*G^T",
        "int64_max": INT64_MAX,
        "int64_min": INT64_MIN,
        "n64_certified": str(n64_certified) + "/" + str(n64_total),
        "n64_total": n64_total,
        "n64_certified_count": n64_certified,
        "pillar3_shifted_vs_unshifted": {
            "records": pillar3,
            "shifted_pass": shifted_pass,
            "shifted_total": p3_total,
            "unshifted_pass": unshifted_pass,
            "unshifted_total": p3_total,
        },
        "schema": "int64_gram_psd_cert_v1",
        "theorem": "E strictly diagonally dominant with E[i][i] > 0 implies E positive definite; M = G*G^T + E and A = M/scale_f are then positive definite",
        "total_checks": TOTAL,
        "trusted_path": "exact integer arithmetic with step-by-step int64 range checks",
        "untrusted_path": "float Cholesky proposal in find_approx_factor only",
    }
    text = json.dumps(cert, sort_keys=True, indent=2) + "\n"
    cert_path.write_text(text, encoding="utf-8")
    digest = hashlib.sha256(text.encode("utf-8")).hexdigest()
    print("unshifted=" + str(unshifted_pass) + "/" + str(p3_total) + " shifted=" + str(shifted_pass) + "/" + str(p3_total))
    print("total=" + str(TOTAL) + " failures=" + str(FAILURES))
    print("cert_sha256=" + digest)
    print("n64_certified=" + str(n64_certified) + "/" + str(n64_total))
    print("adversarial_kill_rate=" + str(adv_kills) + "/8")
    print("bareiss_agreement=" + str(crosscheck["agree"]) + "/" + str(crosscheck["compared"]))
    if FAILURES:
        for lab in FAILURE_LABELS:
            print("FAIL " + lab)
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())
