// Prove, refute, tighten: a JavaScript port of verge/lakatos.py (Suite A).
//
// For a family of quadratic forms M(α) = αA + C, find the exact α where the
// claim "M(α) never goes negative" switches from false to true.

import { Q, q, ZERO, ONE, gcd, lcm, quadEval, primitiveIntVec } from "./exact.js";

export { quadEval, primitiveIntVec };

// Row-reduce a list of vectors to a canonical basis of whole-number vectors.
export function rrefBasis(vecs) {
  if (!vecs.length) return [];
  const n = vecs[0].length;
  const M = vecs.map((row) => row.slice());
  let r = 0;
  for (let c = 0; c < n; c++) {
    let piv = -1;
    for (let i = r; i < M.length; i++)
      if (!M[i][c].isZero) {
        piv = i;
        break;
      }
    if (piv < 0) continue;
    [M[r], M[piv]] = [M[piv], M[r]];
    const inv = M[r][c].inv();
    for (let j = c; j < n; j++) M[r][j] = M[r][j].mul(inv);
    for (let i = 0; i < M.length; i++) {
      if (i !== r && !M[i][c].isZero) {
        const fac = M[i][c];
        for (let j = c; j < n; j++) M[i][j] = M[i][j].sub(fac.mul(M[r][j]));
      }
    }
    r++;
  }
  return M.slice(0, r).map(primitiveIntVec);
}

export const basisRank = (vecs) => rrefBasis(vecs).length;

// Either write M as a sum of positive multiples of squares (a proof that
// vᵀMv ≥ 0 for every v) or return whole-number vectors with vᵀMv < 0.
//
// Method: repeatedly peel off one square using a positive diagonal entry.
// Whatever is left on the diagonal when no positive entry remains decides it.
export function psdOrRefuteAll(M) {
  const n = M.length;
  const R = M.map((row) => row.slice());
  let rem = Array.from({ length: n }, (_, i) => i);
  const elim = [];
  for (;;) {
    const p = rem.find((i) => R[i][i].sign > 0);
    if (p === undefined) break;
    const d = R[p][p];
    const ell = Array(n).fill(ZERO);
    ell[p] = ONE;
    const others = rem.filter((j) => j !== p);
    for (const j of others) ell[j] = R[p][j].div(d);
    for (const i of others) for (const j of others) R[i][j] = R[i][j].sub(d.mul(ell[i]).mul(ell[j]));
    elim.push({ p, d, ell });
    rem = others;
  }

  // Lift a vector on the leftover coordinates back through the peeled squares
  // so that every peeled square evaluates to zero on it.
  const lift = (v) => {
    for (let e = elim.length - 1; e >= 0; e--) {
      const { p, ell } = elim[e];
      let acc = ZERO;
      for (let j = 0; j < n; j++) if (j !== p && !v[j].isZero) acc = acc.add(ell[j].mul(v[j]));
      v[p] = acc.neg();
    }
    return primitiveIntVec(v);
  };

  const witnesses = [];
  for (const p of rem) {
    if (R[p][p].sign < 0) {
      const v = Array(n).fill(ZERO);
      v[p] = ONE;
      witnesses.push(lift(v));
    }
  }
  if (!witnesses.length) {
    for (let a = 0; a < rem.length; a++) {
      for (let b = a + 1; b < rem.length; b++) {
        const i = rem[a];
        const j = rem[b];
        if (!R[i][j].isZero) {
          const v = Array(n).fill(ZERO);
          v[i] = ONE;
          v[j] = R[i][j].sign > 0 ? q(-1) : ONE;
          witnesses.push(lift(v));
        }
      }
    }
  }
  if (witnesses.length) return { status: "REFUTED", witnesses, elim };
  return { status: "CERTIFIED", sos: elim.map(({ d, ell }) => ({ d, ell })), elim };
}

// Multiply the certificate back out and compare with M entry by entry.
export function verifySosExact(M, sos) {
  const n = M.length;
  for (const { d, ell } of sos) if (d.sign <= 0 || ell.length !== n) return false;
  for (let i = 0; i < n; i++) {
    for (let j = 0; j < n; j++) {
      let acc = ZERO;
      for (const { d, ell } of sos) acc = acc.add(d.mul(ell[i]).mul(ell[j]));
      if (!acc.eq(M[i][j])) return false;
    }
  }
  return true;
}

export function exactDet(M) {
  const n = M.length;
  if (!n) return ONE;
  const A = M.map((row) => row.slice());
  let det = ONE;
  for (let k = 0; k < n; k++) {
    let piv = -1;
    for (let r = k; r < n; r++)
      if (!A[r][k].isZero) {
        piv = r;
        break;
      }
    if (piv < 0) return ZERO;
    if (piv !== k) {
      [A[k], A[piv]] = [A[piv], A[k]];
      det = det.neg();
    }
    det = det.mul(A[k][k]);
    for (let r = k + 1; r < n; r++) {
      const fac = A[r][k].div(A[k][k]);
      for (let c = k; c < n; c++) A[r][c] = A[r][c].sub(fac.mul(A[k][c]));
    }
  }
  return det;
}

// Polynomials in one variable as coefficient lists, lowest power first.
export function polyMul(p, r) {
  const res = Array(p.length + r.length - 1).fill(ZERO);
  p.forEach((a, i) => r.forEach((b, j) => (res[i + j] = res[i + j].add(a.mul(b)))));
  return res;
}

export function polyAdd(p, r) {
  const res = Array(Math.max(p.length, r.length)).fill(ZERO);
  p.forEach((a, i) => (res[i] = res[i].add(a)));
  r.forEach((b, i) => (res[i] = res[i].add(b)));
  return res;
}

// The unique polynomial through the given points.
export function lagrangePoly(pts) {
  let poly = [ZERO];
  pts.forEach(([xi, yi], i) => {
    let basis = [ONE];
    let denom = ONE;
    pts.forEach(([xj], j) => {
      if (i !== j) {
        basis = polyMul(basis, [xj.neg(), ONE]);
        denom = denom.mul(xi.sub(xj));
      }
    });
    const scale = yi.div(denom);
    poly = polyAdd(
      poly,
      basis.map((c) => c.mul(scale)),
    );
  });
  while (poly.length > 1 && poly[poly.length - 1].isZero) poly.pop();
  return poly;
}

export function polyEval(coeffs, x) {
  let acc = ZERO;
  for (let i = coeffs.length - 1; i >= 0; i--) acc = acc.mul(x).add(coeffs[i]);
  return acc;
}

function intDivisors(n) {
  if (n < 0n) n = -n;
  if (n === 0n) return [1n];
  const small = [];
  const large = [];
  for (let d = 1n; d * d <= n; d++) {
    if (n % d === 0n) {
      small.push(d);
      if (d !== n / d) large.push(n / d);
    }
  }
  return small.concat(large.reverse());
}

// Scale a rational polynomial to coprime whole-number coefficients.
export function primitiveIntPoly(poly) {
  let den = 1n;
  for (const c of poly) den = lcm(den, c.d);
  let ints = poly.map((c) => (c.n * den) / c.d);
  let g = 0n;
  for (const z of ints) if (z !== 0n) g = gcd(g, z);
  if (g > 1n) ints = ints.map((z) => z / g);
  return ints;
}

// Every rational root p/q has p dividing the constant term and q dividing the
// leading coefficient, so a finite search finds them all.
export function exactRationalRoots(poly) {
  poly = poly.slice();
  while (poly.length > 1 && poly[poly.length - 1].isZero) poly.pop();
  if (poly.length <= 1) return [];
  let ints = primitiveIntPoly(poly);
  const roots = [];
  const add = (r) => {
    if (!roots.some((x) => x.eq(r))) roots.push(r);
  };
  while (ints.length > 1 && ints[0] === 0n) {
    add(ZERO);
    ints = ints.slice(1);
  }
  const sorted = () => roots.sort((a, b) => a.cmp(b));
  if (ints.length <= 1) return sorted();
  const c0 = ints[0];
  const cd = ints[ints.length - 1];
  const big = 1000000000n;
  if (c0 > big || c0 < -big || cd > big || cd < -big) return sorted();
  const f = ints.map((z) => q(z));
  for (const p of intDivisors(c0)) {
    for (const den of intDivisors(cd)) {
      if (gcd(p, den) !== 1n) continue;
      for (const sgn of [1n, -1n]) {
        const cand = Q.make(sgn * p, den);
        if (polyEval(f, cand).isZero) add(cand);
      }
    }
  }
  return sorted();
}

// Restrict the form M to the span of the rows of V.
export function subspaceProject(M, V) {
  const n = M.length;
  return V.map((va) =>
    V.map((vb) => {
      let acc = ZERO;
      for (let i = 0; i < n; i++) {
        if (va[i].isZero) continue;
        for (let j = 0; j < n; j++) {
          if (!vb[j].isZero && !M[i][j].isZero) acc = acc.add(va[i].mul(M[i][j]).mul(vb[j]));
        }
      }
      return acc;
    }),
  );
}

export function pencilMat(A, C, alpha) {
  return A.map((row, i) => row.map((a, j) => alpha.mul(a).add(C[i][j])));
}

// Strategies:
//   multimode_rref     use every counterexample found, reduced to a canonical basis
//   sequential_novel   one counterexample per round, preferring a new direction
//   naive_first_only   always the first counterexample (the ablation that stalls)
export function runLakatosLoop(A, C, alpha0, strategy, maxSteps = 12) {
  let alpha = q(alpha0);
  let V = [];
  const trace = [];
  let maxAlphaBits = alpha.bits;

  for (let step = 0; step < maxSteps; step++) {
    const M = pencilMat(A, C, alpha);
    const res = psdOrRefuteAll(M);
    if (res.status === "CERTIFIED") {
      if (!verifySosExact(M, res.sos)) throw new Error("certificate failed to multiply back at " + alpha);
      trace.push({ step, alpha, alphaBits: alpha.bits, verdict: "CERTIFIED", sosTerms: res.sos.length });
      return { strategy, converged: true, alphaStar: alpha, tighteningSteps: step, maxAlphaBits, sos: res.sos, trace };
    }
    const witnesses = res.witnesses;
    for (const w of witnesses) if (quadEval(M, w).sign >= 0) throw new Error("invalid counterexample");

    let picked;
    if (strategy === "multimode_rref") picked = witnesses;
    else if (strategy === "sequential_novel") {
      const novel = witnesses.filter((w) => basisRank(V.concat([w])) > V.length);
      picked = [novel.length ? novel[0] : witnesses[0]];
    } else if (strategy === "naive_first_only") picked = [witnesses[0]];
    else throw new Error("unknown strategy " + strategy);

    // Each counterexample w rules out every α below −wᵀCw / wᵀAw.
    let bestRay = null;
    let bestW = null;
    for (const w of picked) {
      const wAw = quadEval(A, w);
      const wCw = quadEval(C, w);
      if (wAw.sign <= 0) throw new Error("the claim fails for every α along this direction");
      const ray = wCw.neg().div(wAw);
      if (!ray.gt(alpha)) throw new Error("a cut must move α forward");
      if (bestRay === null || ray.gt(bestRay)) {
        bestRay = ray;
        bestW = w;
      }
    }

    // On the span of all counterexamples so far, the restricted form loses
    // positivity exactly where its determinant vanishes.
    V = rrefBasis(V.concat(picked));
    const m = V.length;
    const AV = subspaceProject(A, V);
    const CV = subspaceProject(C, V);
    const pts = [];
    for (let k = 0; k <= m; k++) pts.push([q(k), exactDet(pencilMat(AV, CV, q(k)))]);
    const poly = lagrangePoly(pts);
    const allRoots = exactRationalRoots(poly);
    const roots = allRoots.filter((r) => r.ge(bestRay));
    let chosen = bestRay;
    let mode = "RAYLEIGH_CUT";
    for (let i = roots.length - 1; i >= 0; i--) {
      if (psdOrRefuteAll(pencilMat(AV, CV, roots[i])).status === "CERTIFIED") {
        chosen = roots[i];
        mode = "SUBSPACE_DET_DIM_" + m;
        break;
      }
    }

    maxAlphaBits = Math.max(maxAlphaBits, chosen.bits);
    if (chosen.bits > 2000) {
      trace.push({
        step,
        alpha,
        alphaBits: alpha.bits,
        verdict: "REFUTED_BIT_BLOWUP_STOP",
        subspaceDim: m,
        nextAlphaBits: chosen.bits,
        mode,
      });
      return {
        strategy,
        converged: false,
        stalledReason: "DI2_DI3_LOCAL_MODE_COEFFICIENT_SWELL",
        tighteningSteps: step + 1,
        subspaceDimReached: m,
        maxAlphaBits,
        trace,
      };
    }

    trace.push({
      step,
      alpha,
      alphaBits: alpha.bits,
      verdict: "REFUTED",
      witnessesUsed: picked.length,
      witnesses: picked,
      primaryWitness: bestW,
      witnessValue: quadEval(M, bestW),
      subspaceDim: m,
      basis: V,
      rayleighCut: bestRay,
      detPoly: poly,
      detRoots: allRoots,
      nextAlpha: chosen,
      mode,
    });
    alpha = chosen;
  }
  return {
    strategy,
    converged: false,
    stalledReason: "MAX_STEPS_REACHED",
    tighteningSteps: maxSteps,
    subspaceDimReached: V.length,
    maxAlphaBits,
    trace,
  };
}

// Halving search. It can only ever land on fractions whose denominator is a
// power of two, so it cannot hit 7/3 or 247/210 however long it runs.
export function runDyadicBisection(A, C, lo, hi, exactStar, steps = 24) {
  let a = q(lo);
  let b = q(hi);
  if (psdOrRefuteAll(pencilMat(A, C, b)).status !== "CERTIFIED") throw new Error("upper end must certify");
  const path = [];
  for (let i = 0; i < steps; i++) {
    const mid = a.add(b).div(2);
    const ok = psdOrRefuteAll(pencilMat(A, C, mid)).status === "CERTIFIED";
    if (ok) b = mid;
    else a = mid;
    path.push({ mid, certified: ok, lo: a, hi: b });
  }
  return { steps, lo: a, hi: b, exactHit: b.eq(exactStar), upperGap: b.sub(exactStar), path };
}

const diag = (ws) => ws.map((w, i) => ws.map((_, j) => (i === j ? q(w) : ZERO)));

// The three families of Suite A.
export function suiteAFamilies() {
  const A1 = [0, 1, 2].map((i) => [0, 1, 2].map((j) => (i === 0 && j === 0 ? ONE : ZERO)));
  const C1 = [
    [0, -1, -1],
    [-1, 2, -2],
    [-1, -2, 3],
  ].map((row) => row.map((x) => q(x)));

  const A2 = diag([2, 3, 5, 7]);
  const C2 = [0, 1, 2, 3].map(() => [0, 1, 2, 3].map(() => q(-1)));

  const u1 = [1, 1, 1, 1];
  const u2 = [1, -1, 1, -1];
  const u3 = [1, 1, -1, -1];
  const A3 = diag([1, 1, 1, 1]);
  const C3 = [0, 1, 2, 3].map((i) =>
    [0, 1, 2, 3].map((j) =>
      q(1, 3)
        .mul(u1[i] * u1[j])
        .add(q(1, 5).mul(u2[i] * u2[j]))
        .add(q(7, 12).mul(u3[i] * u3[j]))
        .neg(),
    ),
  );

  return [
    {
      name: "Q_Schur",
      label: "Schur",
      A: A1,
      C: C1,
      star: q(9, 2),
      ray: [2, 5, 4].map((x) => q(x)),
      blurb: "Three variables. One bad direction, so one counterexample is enough.",
    },
    {
      name: "Q_WCS",
      label: "Weighted Cauchy–Schwarz",
      A: A2,
      C: C2,
      star: q(247, 210),
      ray: [105, 70, 42, 30].map((x) => q(x)),
      blurb: "Four variables. The worst direction mixes all four, with weights 2, 3, 5, 7.",
    },
    {
      name: "Q_MM",
      label: "Multi-mode",
      A: A3,
      C: C3,
      star: q(7, 3),
      ray: [1, 1, -1, -1].map((x) => q(x)),
      blurb: "Four variables, three separate bad directions. Fixing them one at a time goes wrong.",
    },
  ];
}

export const SHARPNESS_EPSILONS = [q(1), q(1, 10), q(1, 1000), q(1, 1000000)];
