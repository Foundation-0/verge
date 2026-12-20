// Station 3: certificates you can multiply out, and sharpness on both sides.

import { q, ZERO } from "../exact.js";
import { suiteAFamilies, psdOrRefuteAll, pencilMat, verifySosExact, quadEval, SHARPNESS_EPSILONS } from "../lakatos.js";
import { parsePoly, pEq } from "../poly.js";
import { $, el, segmented, fracHTML, fracText, ledger } from "./kit.js";

const NAMES = ["x", "y", "z", "w"];
const EPS_LABEL = ["1", "10⁻¹", "10⁻³", "10⁻⁶"];

function linearFormHTML(ell) {
  let out = "";
  ell.forEach((c, i) => {
    if (c.isZero) return;
    const mag = c.abs();
    const coef = mag.eq(1) ? "" : fracHTML(mag);
    const sign = c.sign < 0 ? (out ? " − " : "−") : out ? " + " : "";
    out += `${sign}${coef}<var>${NAMES[i]}</var>`;
  });
  return out;
}

export function init() {
  const fams = suiteAFamilies();
  const atStar = fams.map((f) => {
    const M = pencilMat(f.A, f.C, f.star);
    const res = psdOrRefuteAll(M);
    return { M, sos: res.sos, status: res.status };
  });
  let fam = 0;

  function render() {
    const f = fams[fam];
    const { M, sos } = atStar[fam];
    const n = M.length;
    const vars = NAMES.slice(0, n)
      .map((v) => `<var>${v}</var>`)
      .join(", ");
    $("#cert-sos").innerHTML =
      `<span class="term">At <var>α</var> = ${fracHTML(f.star)}, for every ${vars}:</span>` +
      `<span class="term"><var>v</var>ᵀ<var>M</var><var>v</var> &nbsp;=</span>` +
      sos.map((s, i) => `<span class="term">&nbsp;&nbsp;${i ? "+ " : "&nbsp;&nbsp;"}${fracHTML(s.d)} (${linearFormHTML(s.ell)})²</span>`).join("") +
      `<span class="term fine">${n - sos.length} direction${n - sos.length === 1 ? "" : "s"} left over with weight exactly 0: the boundary.</span>`;

    const rebuilt = M.map((row, i) =>
      row.map((_, j) => {
        let acc = ZERO;
        for (const s of sos) acc = acc.add(s.d.mul(s.ell[i]).mul(s.ell[j]));
        return acc;
      }),
    );
    const grid = (mat, mark) => {
      const g = el("div", { class: "matrix", style: `grid-template-columns: repeat(${n}, auto)` });
      mat.forEach((row, i) => row.forEach((x, j) => g.append(el("span", { class: mark && x.eq(M[i][j]) ? "hit" : "" }, fracText(x)))));
      return g;
    };
    $("#cert-matrices").replaceChildren(grid(M, false), el("span", { class: "matrix-eq" }, "="), grid(rebuilt, true));
  }

  // sharpness: four steps below the line, four above, for every claim
  const sharp = $("#cert-sharp");
  const sharpResults = fams.map((f) => {
    const below = SHARPNESS_EPSILONS.map((e) => {
      const M = pencilMat(f.A, f.C, f.star.sub(e));
      const res = psdOrRefuteAll(M);
      return { ok: res.status === "REFUTED", ray: quadEval(M, f.ray) };
    });
    const above = SHARPNESS_EPSILONS.map((e) => {
      const M = pencilMat(f.A, f.C, f.star.add(e));
      const res = psdOrRefuteAll(M);
      return { ok: res.status === "CERTIFIED" && verifySosExact(M, res.sos) };
    });
    return { below, above };
  });
  fams.forEach((f, i) => {
    const cells = el("div", { class: "sharp-cells" });
    sharpResults[i].below.forEach((r, k) => cells.append(el("span", { class: "cell " + (r.ok ? "r" : "c"), title: `α* − ${SHARPNESS_EPSILONS[k]}` }, "−" + EPS_LABEL[k])));
    cells.append(el("span", { class: "edge" }));
    [...sharpResults[i].above].reverse().forEach((r, k) => cells.append(el("span", { class: "cell " + (r.ok ? "c" : "r"), title: `α* + ${SHARPNESS_EPSILONS[3 - k]}` }, "+" + EPS_LABEL[3 - k])));
    sharp.append(el("div", { class: "sharp-row" }, el("span", { html: `<var>α</var>* = ${fracHTML(f.star)}` }), cells));
  });

  segmented(
    $("#cert-family"),
    fams.map((f, i) => ({ value: i, label: `${f.label} · ${fracHTML(f.star)}` })),
    fam,
    (v) => {
      fam = v;
      render();
    },
  );
  render();

  // the identity behind the first claim, coefficient by coefficient
  const VARS = ["a", "x", "y", "z"];
  const lhs = parsePoly("2*(a*x^2 + 2*y^2 + 3*z^2 - 2*x*y - 4*y*z - 2*x*z)", VARS);
  const rhs = parsePoly("(2*a - 9)*x^2 + (2*y - 2*z - x)^2 + 2*(z - 2*x)^2", VARS);
  const monos = [
    ["0,1,1", "<var>α</var><var>x</var>²", ""],
    ["1,1", "<var>x</var>²", "−9 + 1 + 8"],
    ["2,2", "<var>y</var>²", ""],
    ["3,3", "<var>z</var>²", "4 + 2"],
    ["1,2", "<var>x</var><var>y</var>", ""],
    ["2,3", "<var>y</var><var>z</var>", ""],
    ["1,3", "<var>x</var><var>z</var>", "4 − 8"],
  ];
  const coefBody = $("#cert-coef tbody");
  let coefOk = true;
  for (const [key, label, note] of monos) {
    const l = lhs.get(key) || ZERO;
    const r = rhs.get(key) || ZERO;
    const same = l.eq(r);
    coefOk = coefOk && same;
    coefBody.append(
      el(
        "tr",
        {},
        el("td", { html: label }),
        el("td", {}, fracText(l)),
        el("td", { html: fracText(r) + (note ? ` <span class="digits">= ${note}</span>` : "") }),
        el("td", { class: same ? "ok" : "no" }, same ? "equal" : "differs"),
      ),
    );
  }

  // ---- checks
  const log = ledger.open("certificate", "Check by multiplying");
  fams.forEach((f, i) => {
    const { M, sos, status } = atStar[i];
    log.check(
      `${f.label}: the certificate at ${fracHTML(f.star)} multiplies back to the matrix`,
      status === "CERTIFIED" && verifySosExact(M, sos),
      `${M.length * M.length} entries equal · ${sos.length} squares`,
    );
  });
  log.check(
    "Refuted at <var>α</var>* − <var>ε</var> for all three claims and four sizes of <var>ε</var>",
    sharpResults.every((r) => r.below.every((b) => b.ok)),
    "12 of 12",
  );
  log.check(
    "Certified at <var>α</var>* + <var>ε</var>, each certificate multiplied back",
    sharpResults.every((r) => r.above.every((b) => b.ok)),
    "12 of 12",
  );
  log.check(
    "The repo's named direction is below zero at every <var>α</var>* − <var>ε</var>",
    sharpResults.every((r) => r.below.every((b) => b.ray.sign < 0)),
    "Schur at ε = 10⁻⁶: " + fracText(sharpResults[0].below[3].ray),
  );
  log.check("2 × form equals the sum of squares as polynomials in <var>α</var>, <var>x</var>, <var>y</var>, <var>z</var>", coefOk && pEq(lhs, rhs), `${monos.length} coefficients compared`);
  log.attempt("On (2, 5, 4) both squares are zero", () => {
    const s1 = 2 * 5 - 2 * 4 - 2;
    const s2 = 4 - 2 * 2;
    return [s1 === 0 && s2 === 0, "2·5 − 2·4 − 2 = 0 · 4 − 2·2 = 0"];
  });
  log.done();
  void q;
}
