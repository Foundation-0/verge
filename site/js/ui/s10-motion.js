// Station 10: a stepping rule that maps the surface −u₀² + u₁² + u₂² + u₃² = −1
// to itself, compared with a general-purpose rule that does not.

import { q, Q, matMul, matEq, matVec, identity, matrix } from "../exact.js";
import { benchmarkField, START_U, metric, isMetricSkew, cayley, preservesMetric, boost, QUARTER_TURN, boostedQuarterTurn, cayleyOrbit, rk4Orbit } from "../lorentz.js";
import { $, stage, axes, segmented, readout, fracHTML, fracText, vecText, pill, ledger } from "./kit.js";

const STEPS = [
  { value: "2", label: "2" },
  { value: "1", label: "1" },
  { value: "1/2", label: fracHTML("1/2") },
  { value: "1/8", label: fracHTML("1/8") },
];
const pow10 = (e) => (e === 0 ? "1" : "10" + String(e).replace("-", "⁻").replace(/\d/g, (d) => "⁰¹²³⁴⁵⁶⁷⁸⁹"[d]));
const digits = (x) => x.n.toString().replace("-", "").length;

export function init() {
  const F = benchmarkField();
  const Bp = boost(1).map((r) => r.map((x) => x.toNumber()));
  const Bm = boost(-1).map((r) => r.map((x) => x.toNumber()));
  const u0 = START_U.map((x) => x.toNumber());
  const mulV = (M, v) => M.map((row) => row.reduce((s, x, j) => s + x * v[j], 0));
  // the true motion: a steady rotation seen from a moving frame
  const truth = (tau) => {
    const w = mulV(Bm, u0);
    const c = Math.cos(tau);
    const s = Math.sin(tau);
    return mulV(Bp, [w[0], c * w[1] - s * w[2], s * w[1] + c * w[2], w[3]]);
  };
  const loop = Array.from({ length: 241 }, (_, i) => truth((2 * Math.PI * i) / 240));

  let hText = "1";
  let steps = Number($("#motion-steps").value);
  const cache = new Map();
  const run = () => {
    const key = hText + ":" + steps;
    if (!cache.has(key)) {
      const exact = cayleyOrbit(F, hText, START_U, steps);
      cache.set(key, { exact, rk4: rk4Orbit(F, Q.of(hText).toNumber(), START_U, steps) });
    }
    return cache.get(key);
  };

  const orbit = stage($("#motion-orbit"), (ctx, w, h, c) => {
    const { exact, rk4 } = run();
    const xs = loop.map((u) => u[1]);
    const ys = loop.map((u) => u[2]);
    const padX = (Math.max(...xs) - Math.min(...xs)) * 0.18;
    const padY = (Math.max(...ys) - Math.min(...ys)) * 0.18;
    const ax = axes(ctx, w, h, c, {
      x0: Math.min(...xs) - padX,
      x1: Math.max(...xs) + padX,
      y0: Math.min(...ys) - padY,
      y1: Math.max(...ys) + padY,
      xTicks: [0.5, 1, 1.5, 2, 2.5],
      yTicks: [-1, -0.5, 0, 0.5, 1],
      xLabel: "u₁",
      yLabel: "u₂",
      pad: [12, 12, 30, 34],
    });
    ctx.save();
    ctx.beginPath();
    ctx.rect(ax.left, ax.top, ax.right - ax.left, ax.bottom - ax.top);
    ctx.clip();
    ctx.beginPath();
    loop.forEach((u, i) => (i ? ctx.lineTo(ax.X(u[1]), ax.Y(u[2])) : ctx.moveTo(ax.X(u[1]), ax.Y(u[2]))));
    ctx.strokeStyle = c.ink;
    ctx.lineWidth = 1;
    ctx.stroke();
    // the general-purpose rule
    ctx.beginPath();
    rk4.forEach((p, i) => (i ? ctx.lineTo(ax.X(p.u[1]), ax.Y(p.u[2])) : ctx.moveTo(ax.X(p.u[1]), ax.Y(p.u[2]))));
    ctx.strokeStyle = c.refute;
    ctx.lineWidth = 1;
    ctx.setLineDash([3, 3]);
    ctx.stroke();
    ctx.setLineDash([]);
    for (const p of rk4) {
      ctx.beginPath();
      ctx.arc(ax.X(p.u[1]), ax.Y(p.u[2]), 4, 0, 2 * Math.PI);
      ctx.fillStyle = c.surface;
      ctx.fill();
      ctx.strokeStyle = c.refute;
      ctx.lineWidth = 1.5;
      ctx.stroke();
    }
    // the exact step
    for (const p of exact.orbit) {
      ctx.beginPath();
      ctx.arc(ax.X(p.u[1].toNumber()), ax.Y(p.u[2].toNumber()), 3.5, 0, 2 * Math.PI);
      ctx.fillStyle = c.proof;
      ctx.fill();
    }
    // start
    ctx.beginPath();
    ctx.rect(ax.X(u0[1]) - 5, ax.Y(u0[2]) - 5, 10, 10);
    ctx.strokeStyle = c.ink;
    ctx.lineWidth = 1.5;
    ctx.stroke();
    ctx.restore();
    ctx.fillStyle = c.ink;
    ctx.font = `12px ${c.body}`;
    ctx.textAlign = "right";
    ctx.textBaseline = "middle";
    ctx.fillText("start", ax.X(u0[1]) - 10, ax.Y(u0[2]));
  });

  const drift = stage($("#motion-drift"), (ctx, w, h, c) => {
    const { rk4 } = run();
    const lo = -17;
    const ax = axes(ctx, w, h, c, {
      x0: 0,
      x1: steps,
      y0: lo,
      y1: 1,
      xTicks: [0, Math.round(steps / 2), steps],
      yTicks: [-16, -12, -8, -4, 0],
      yFmt: pow10,
      xLabel: "steps",
      yLabel: "distance from the surface",
      pad: [14, 14, 30, 46],
    });
    const Y = (v) => ax.Y(Math.max(lo, Math.log10(Math.max(v, 1e-300))));
    ctx.beginPath();
    rk4.forEach((p, i) => {
      const y = Y(Math.abs(p.shell + 1));
      if (i) ctx.lineTo(ax.X(i), y);
      else ctx.moveTo(ax.X(i), y);
    });
    ctx.strokeStyle = c.refute;
    ctx.lineWidth = 2;
    ctx.stroke();
    // the exact step sits at zero, which a log scale cannot show: draw it on the floor
    ctx.strokeStyle = c.proof;
    ctx.lineWidth = 3;
    ctx.beginPath();
    ctx.moveTo(ax.left, ax.bottom - 1.5);
    ctx.lineTo(ax.right, ax.bottom - 1.5);
    ctx.stroke();
    ctx.font = `12px ${c.body}`;
    ctx.textAlign = "right";
    ctx.textBaseline = "bottom";
    ctx.fillStyle = c.proof;
    ctx.fillText("exact step: 0 at every step", ax.right - 4, ax.bottom - 7);
    ctx.fillStyle = c.refute;
    ctx.textBaseline = "top";
    const last = rk4[rk4.length - 1];
    ctx.fillText("fourth-order rule", ax.right - 4, Math.min(ax.bottom - 44, Y(Math.abs(last.shell + 1)) + 8));
  });

  function render() {
    steps = Number($("#motion-steps").value);
    $("#motion-steps-out").textContent = String(steps);
    const { exact, rk4 } = run();
    const end = exact.orbit[steps];
    const onShell = exact.orbit.every((p) => p.shell.eq(-1));
    const hN = Q.of(hText).toNumber();
    const turn = (2 * Math.atan(hN / 2) * 180) / Math.PI;
    const rows = [
      ["Exact step, surface equation at all " + (steps + 1) + " points", onShell ? pill("certified", "EXACTLY −1") : pill("refuted", "OFF THE SURFACE")],
      ["Size of the exact numbers by the last step", `${digits(end.u[0])}-digit numerator over a ${end.u[0].d.toString().length}-digit denominator`],
      ["Fourth-order rule, surface equation at the last step", `≈ ${rk4[steps].shell.toPrecision(12).replace("-", "−")}`],
      ["Timing error of the exact step", `it turns ${turn.toFixed(2)}° per step where the true motion turns ${((hN * 180) / Math.PI).toFixed(2)}°`],
    ];
    if (hText === "2" && steps % 4 === 0) rows.push(["Position after " + steps + " steps", vecText(end.x) + ` = ${steps / 4} × (15, 9, 0, 8)`]);
    readout($("#motion-readout"), rows);
    orbit.paint();
    drift.paint();
  }
  segmented($("#motion-h"), STEPS, hText, (v) => {
    hText = v;
    render();
  });
  $("#motion-steps").addEventListener("input", render);
  render();

  // ---- checks
  const log = ledger.open("motion", "A step that stays on the surface");
  log.check("The starting velocity is on the surface", metric(START_U, START_U).eq(-1), "−9/4 + 1/4 + 0 + 1 = −1");
  log.check("The field matrix has the symmetry that makes the surface invariant", isMetricSkew(F), "16 entries");
  const Cs = STEPS.map((s) => cayley(F, s.value));
  log.check("The step matrix preserves the surface equation for all four step sizes", Cs.every((C) => preservesMetric(C)), "CᵀηC = η, 4 × 16 entries");
  log.check("At <var>h</var> = 2 the step is a quarter turn seen from a frame moving at 3/5 of light speed", matEq(Cs[0], boostedQuarterTurn()), "16 entries equal");
  log.attempt("The same moving frame turns the field into a steady rotation", () => {
    const J = matrix([
      [0, 0, 0, 0],
      [0, 0, -1, 0],
      [0, 1, 0, 0],
      [0, 0, 0, 0],
    ]);
    return [matEq(matMul(boost(1), matMul(J, boost(-1))), F) && matEq(matMul(boost(1), boost(-1)), identity(4)), "this is what the thin curve is drawn from"];
  });
  log.attempt("Four steps at <var>h</var> = 2 return the velocity exactly and move the position by (15, 9, 0, 8)", () => {
    const o = cayleyOrbit(F, 2, START_U, 4).orbit[4];
    const want = [15, 9, 0, 8].map((x) => q(x));
    return [o.u.every((x, i) => x.eq(START_U[i])) && o.x.every((x, i) => x.eq(want[i])), vecText(o.x)];
  });
  log.attempt("Four steps compose to the identity, so 100,000 steps follow by induction", () => {
    const C2 = matMul(Cs[0], Cs[0]);
    const C4 = matMul(C2, C2);
    return [matEq(C4, identity(4)), "25,000 cycles: position (375000, 225000, 0, 200000)"];
  });
  log.attempt("The field does not bend the direction of that drift", () => {
    const d = matVec(F, [15, 9, 0, 8].map((x) => q(x)));
    return [d.every((x) => x.isZero), "F · (15, 9, 0, 8) = 0"];
  });
  log.attempt("Sixty steps at <var>h</var> = 1/8: the surface equation is exactly −1 at every one", () => {
    const o = cayleyOrbit(F, "1/8", START_U, 60).orbit;
    return [o.every((p) => p.shell.eq(-1)), `whole numbers up to ${digits(o[60].u[0])} digits`];
  });
  log.attempt("The fourth-order rule leaves the surface", () => {
    const r = rk4Orbit(F, 1, START_U, 24);
    const off = Math.abs(r[24].shell + 1);
    return [off > 1e-6, `off by ${off.toExponential(2)} after 24 steps at h = 1`];
  });
  log.done();
  void fracText;
}
