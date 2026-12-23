// Station 6: whole numbers as pairs of counting numbers, and the algebra
// behind the Lean theorem redone as polynomial expansion.

import { parsePoly, pEq } from "../poly.js";
import { $, el, stage, readout, ledger } from "./kit.js";

const MAX = 16;
const MODULES = [
  ["SignedArith", "the pairs and their arithmetic", 50, 18],
  ["Lakatos", "the threshold 9/2", 12, 6],
  ["EFCompression", "the four definitions", 5, 0],
  ["ReverseMath", "rule footprints", 7, 1],
  ["ZeroDistortion", "exactness of the encoding", 4, 0],
];

const add = (a, b) => [a[0] + b[0], a[1] + b[1]];
const mul = (a, b) => [a[0] * b[0] + a[1] * b[1], a[0] * b[1] + a[1] * b[0]];
const same = (a, b) => a[0] + b[1] === b[0] + a[1];
const val = (a) => a[0] - a[1];
const show = (a) => `(${a[0]}, ${a[1]})`;
const signed = (n) => String(n).replace("-", "−");

export function init() {
  const ids = ["ka-p", "ka-n", "kb-p", "kb-n"];
  const read = () => ids.map((id) => Number($("#" + id).value));

  const grid = stage($("#kernel-grid"), (ctx, w, h, c) => {
    const [ap, an, bp, bn] = read();
    const A = [ap, an];
    const B = [bp, bn];
    const S = add(A, B);
    const P = mul(A, B);
    const pad = 30;
    const u = (Math.min(w, h) - 2 * pad) / MAX;
    const X = (p) => pad + p * u;
    const Y = (n) => h - pad - n * u;

    // one diagonal per whole number
    const diagonal = (cst, style, width) => {
      const p0 = Math.max(0, cst);
      const p1 = Math.min(MAX, MAX + cst);
      ctx.beginPath();
      ctx.moveTo(X(p0), Y(p0 - cst));
      ctx.lineTo(X(p1), Y(p1 - cst));
      ctx.strokeStyle = style;
      ctx.lineWidth = width;
      ctx.stroke();
    };
    for (let k = -MAX + 1; k < MAX; k++) diagonal(k, c.line, 1);
    ctx.fillStyle = c.ink2;
    for (let p = 0; p <= MAX; p++) for (let n = 0; n <= MAX; n++) ctx.fillRect(X(p) - 1, Y(n) - 1, 2, 2);

    // axes
    ctx.strokeStyle = c.ink;
    ctx.lineWidth = 1;
    ctx.beginPath();
    ctx.moveTo(X(0), Y(MAX));
    ctx.lineTo(X(0), Y(0));
    ctx.lineTo(X(MAX), Y(0));
    ctx.stroke();
    ctx.fillStyle = c.ink2;
    ctx.font = `11px ${c.mono}`;
    ctx.textAlign = "center";
    ctx.textBaseline = "top";
    for (let p = 0; p <= MAX; p += 4) ctx.fillText(String(p), X(p), Y(0) + 8);
    ctx.fillText("p", X(MAX) - 2, Y(0) + 8 + 12);
    ctx.textAlign = "right";
    ctx.textBaseline = "middle";
    for (let n = 4; n <= MAX; n += 4) ctx.fillText(String(n), X(0) - 8, Y(n));
    ctx.fillText("n", X(0) - 8, Y(MAX) - 12);

    // highlighted diagonals with the number they stand for
    const tag = (pair) => {
      const k = val(pair);
      if (Math.abs(k) >= MAX) return;
      diagonal(k, c.ink, 1.25);
      const p1 = Math.min(MAX, MAX + k);
      ctx.fillStyle = c.ink;
      ctx.font = `600 12px ${c.mono}`;
      ctx.textAlign = "left";
      ctx.textBaseline = "bottom";
      ctx.fillText(signed(k), X(p1) + 4, Y(p1 - k) - 2);
    };
    tag(A);
    tag(B);
    tag(S);

    // adding pairs adds arrows
    const arrow = (from, to, dashed) => {
      ctx.setLineDash(dashed ? [4, 3] : []);
      ctx.beginPath();
      ctx.moveTo(X(from[0]), Y(from[1]));
      ctx.lineTo(X(to[0]), Y(to[1]));
      ctx.strokeStyle = c.ink;
      ctx.lineWidth = 1.5;
      ctx.stroke();
      ctx.setLineDash([]);
    };
    arrow([0, 0], A, false);
    arrow([0, 0], B, false);
    arrow(A, S, true);
    arrow(B, S, true);

    const mark = (pair, shape, filled, label) => {
      if (pair[0] > MAX || pair[1] > MAX) return;
      const x = X(pair[0]);
      const y = Y(pair[1]);
      ctx.beginPath();
      if (shape === "circle") ctx.arc(x, y, 6, 0, 2 * Math.PI);
      else ctx.rect(x - 5.5, y - 5.5, 11, 11);
      ctx.fillStyle = filled ? c.ink : c.surface;
      ctx.fill();
      ctx.strokeStyle = c.ink;
      ctx.lineWidth = 2;
      ctx.stroke();
      ctx.fillStyle = c.ink;
      ctx.font = `600 12px ${c.body}`;
      ctx.textAlign = "left";
      ctx.textBaseline = "top";
      ctx.fillText(label, x + 9, y + 5);
    };
    mark(P, "square", false, "A×B");
    mark(S, "square", true, "A+B");
    mark(B, "circle", false, "B");
    mark(A, "circle", true, "A");
  });

  function render() {
    const [ap, an, bp, bn] = read();
    ids.forEach((id) => ($("#" + id + "-out").textContent = $("#" + id).value));
    const A = [ap, an];
    const B = [bp, bn];
    const S = add(A, B);
    const P = mul(A, B);
    readout($("#kernel-readout"), [
      ["A reads as", `${ap} − ${an} = ${signed(val(A))}`],
      ["B reads as", `${bp} − ${bn} = ${signed(val(B))}`],
      ["A + B", `${show(S)} reads as ${signed(val(S))}`],
      ["A × B", `${show(P)} reads as ${signed(val(P))}${P[0] > MAX || P[1] > MAX ? " (off the grid)" : ""}`],
      ["Same number?", `${ap} + ${bn} ${same(A, B) ? "=" : "≠"} ${bp} + ${an}, so ${same(A, B) ? "yes" : "no"}`],
    ]);
    grid.paint();
  }
  for (const id of ids) $("#" + id).addEventListener("input", render);
  render();

  $("#kernel-tally").replaceChildren(
    ...MODULES.map(([name, what, pub, priv]) => {
      const sq = el("div", { class: "tally-sq" });
      for (let i = 0; i < pub; i++) sq.append(el("i"));
      for (let i = 0; i < priv; i++) sq.append(el("i", { class: "priv" }));
      return el("div", { class: "tally-row" }, el("div", { class: "name" }, name, el("small", {}, `${what} · ${pub} public${priv ? `, ${priv} private` : ""}`)), sq);
    }),
  );

  // ---- checks
  const log = ledger.open("kernel", "Down to counting");
  const V = ["p", "q", "x", "y", "z"];
  const scaled = parsePoly("2*p*x^2 + 4*q*y^2 + 6*q*z^2 - 4*q*x*y - 8*q*y*z - 4*q*x*z", V);
  const sos = parsePoly("(2*p - 9*q)*x^2 + q*(-x + 2*y - 2*z)^2 + 2*q*(-2*x + z)^2", V);
  log.check("The two sides of the core's identity expand to the same polynomial in <var>p</var>, <var>q</var>, <var>x</var>, <var>y</var>, <var>z</var>", pEq(scaled, sos), `${scaled.size} terms each`);
  log.attempt("On (2, 5, 4) the form equals 4(2<var>p</var> − 9<var>q</var>)", () => {
    const at = parsePoly("2*p*2^2 + 4*q*5^2 + 6*q*4^2 - 4*q*2*5 - 8*q*5*4 - 4*q*2*4", V);
    return [pEq(at, parsePoly("4*(2*p - 9*q)", V)), "8p − 36q"];
  });
  log.attempt("That value is below zero exactly when 9<var>q</var> &gt; 2<var>p</var>", () => {
    let n = 0;
    for (let p = -12n; p <= 40n; p++)
      for (let qq = 0n; qq <= 8n; qq++) {
        n++;
        const value = 2n * p * 4n + 4n * qq * 25n + 6n * qq * 16n - 4n * qq * 10n - 8n * qq * 20n - 4n * qq * 8n;
        if (value < 0n !== 9n * qq > 2n * p) return [false, `fails at p = ${p}, q = ${qq}`];
      }
    return [true, `${n} pairs (p, q)`];
  });
  log.attempt("Pair addition and multiplication agree with signed arithmetic", () => {
    let n = 0;
    for (let a = 0; a < 6; a++)
      for (let b = 0; b < 6; b++)
        for (let cc = 0; cc < 6; cc++)
          for (let d = 0; d < 6; d++) {
            n++;
            const A = [a, b];
            const B = [cc, d];
            if (val(add(A, B)) !== val(A) + val(B) || val(mul(A, B)) !== val(A) * val(B)) return [false, `fails at ${show(A)}, ${show(B)}`];
            if (same(A, B) !== (val(A) === val(B))) return [false, "equality rule fails"];
          }
    return [true, `${n.toLocaleString("en")} pairs of pairs`];
  });
  log.attempt("Sliding a pair along its diagonal never changes a sum or a product", () => {
    let n = 0;
    for (let a = 0; a < 5; a++)
      for (let b = 0; b < 5; b++)
        for (let cc = 0; cc < 5; cc++)
          for (let d = 0; d < 5; d++)
            for (let s = 1; s <= 3; s++) {
              n++;
              const A = [a, b];
              const A2 = [a + s, b + s];
              const B = [cc, d];
              if (!same(add(A, B), add(A2, B)) || !same(mul(A, B), mul(A2, B))) return [false, `fails at ${show(A)}`];
            }
    return [true, `${n.toLocaleString("en")} slides, compared without subtraction`];
  });
  log.done();
}
