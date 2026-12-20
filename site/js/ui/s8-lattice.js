// Station 8: a three-dimensional pre-loaded frame. One cell alone looks
// stable. Two cells moving against each other release energy.

import { q, Q, quadEval } from "../exact.js";
import { polyEval } from "../lakatos.js";
import { f3Cell, barDirections, residualForces, cyclicQuotient, pencilAt, inertiaCounts, alternatingTrial, f3TrialEnergy, F3_POLY, F3_BRACKET } from "../lattice.js";
import { $, stage, axes, readout, fracHTML, fracText, pill, ledger, nextFrame, reducedMotion } from "./kit.js";

const RANGE = 16;

// Shape of the trial energy as A·a² + 2B·ab + C·b² (per 16), in floats for drawing.
function wedge(k) {
  const c1 = 8 / 3 + (58 * k) / 25;
  const A = -1 + c1 + (8 * k) / 25;
  const B = -c1;
  const C = -2 + c1;
  const disc = B * B - A * C;
  if (disc <= 0) return null;
  const r = Math.sqrt(disc);
  return [(-B - r) / C, (-B + r) / C]; // slopes b/a between which energy is released
}

// Smallest whole-number trial (by its larger entry) that releases energy.
function smallestWitness(k, limit = 20000) {
  const kN = k.toNumber();
  const m = wedge(kN);
  if (!m) return null;
  for (let b = 1; b <= limit; b++) {
    const lo = Math.max(1, Math.floor(b / m[1]) - 1);
    const hi = Math.ceil(b / m[0]) + 1;
    for (let a = lo; a <= hi; a++) if (f3TrialEnergy(k, a, b).sign < 0) return [a, b];
  }
  return undefined;
}

export async function init() {
  const cell = f3Cell();
  const pts = cell.points.map((p) => p.map((x) => x.toNumber()));

  // ------------------------------------------------------------ the frame
  let yaw = 0.55;
  let pitch = 0.42;
  let phase = 0;
  let playing = false;
  const AMP = 0.2;

  const lines = [];
  for (const c of [0, 1])
    for (const bar of cell.bars) {
      const far = [c + bar.shift[0], bar.shift[1], bar.shift[2]];
      const inside = (far[0] === 0 || far[0] === 1) && far[1] === 0 && far[2] === 0;
      lines.push({ from: { joint: bar.i, cell: [c, 0, 0] }, to: { joint: bar.j, cell: far }, push: bar.stress.sign < 0, inside });
    }

  const position = (end) => {
    const parity = (((end.cell[0] + end.cell[1] + end.cell[2]) % 2) + 2) % 2 ? -1 : 1;
    const base = pts[end.joint];
    const move = phase * AMP * parity * (cell.joints[end.joint][0] === 0 ? 12 / 13 : 1);
    return [base[0] + 2 * end.cell[0] - 1 + move, base[1] + 2 * end.cell[1], base[2] + 2 * end.cell[2]];
  };

  const view = stage($("#f3-view"), (ctx, w, h, c) => {
    const cy = Math.cos(yaw);
    const sy = Math.sin(yaw);
    const cp = Math.cos(pitch);
    const sp = Math.sin(pitch);
    const scale = Math.min(w, h) / 4.1;
    const project = ([x, y, z]) => {
      const x1 = cy * x + sy * z;
      const z1 = -sy * x + cy * z;
      const y1 = cp * y - sp * z1;
      const z2 = sp * y + cp * z1;
      return [w / 2 + scale * x1, h / 2 - scale * y1, z2];
    };
    const drawn = lines
      .map((ln) => {
        const pa = position(ln.from);
        let pb = position(ln.to);
        if (!ln.inside) pb = pa.map((x, i) => x + 0.38 * (pb[i] - x)); // a stub toward the neighbouring cell
        const a = project(pa);
        const b = project(pb);
        return { ...ln, a, b, depth: (a[2] + b[2]) / 2 };
      })
      .sort((u, v) => u.depth - v.depth);
    for (const ln of drawn) {
      ctx.beginPath();
      ctx.moveTo(ln.a[0], ln.a[1]);
      ctx.lineTo(ln.b[0], ln.b[1]);
      ctx.setLineDash(ln.push ? [5, 4] : []);
      ctx.strokeStyle = ln.inside ? c.ink : c.ink2;
      ctx.lineWidth = ln.inside ? (ln.push ? 2.5 : 1.5) : 0.75;
      ctx.stroke();
    }
    ctx.setLineDash([]);
    for (const cc of [0, 1])
      for (let j = 0; j < 6; j++) {
        const p = project(position({ joint: j, cell: [cc, 0, 0] }));
        ctx.beginPath();
        ctx.arc(p[0], p[1], 4, 0, 2 * Math.PI);
        ctx.fillStyle = c.ink;
        ctx.fill();
        ctx.strokeStyle = c.surface;
        ctx.lineWidth = 1.5;
        ctx.stroke();
      }
  });

  const canvas = $("#f3-view");
  canvas.style.cursor = "grab";
  let drag = null;
  canvas.addEventListener("pointerdown", (e) => {
    drag = [e.clientX, e.clientY];
    canvas.setPointerCapture(e.pointerId);
  });
  canvas.addEventListener("pointermove", (e) => {
    if (!drag) return;
    yaw += (e.clientX - drag[0]) * 0.01;
    pitch = Math.max(-1.4, Math.min(1.4, pitch + (e.clientY - drag[1]) * 0.01));
    drag = [e.clientX, e.clientY];
    if (!playing || reducedMotion()) view.paint();
  });
  const release = () => (drag = null);
  canvas.addEventListener("pointerup", release);
  canvas.addEventListener("pointercancel", release);

  const play = $("#f3-play");
  let start = 0;
  const tick = (now) => {
    if (!playing) return;
    phase = Math.sin((now - start) / 450);
    view.paint();
    requestAnimationFrame(tick);
  };
  play.addEventListener("click", () => {
    const still = reducedMotion();
    playing = !playing;
    play.setAttribute("aria-pressed", String(playing));
    play.textContent = playing ? (still ? "Back to rest" : "Stop the motion") : "Show the buckling motion";
    if (playing && !still) {
      start = performance.now();
      requestAnimationFrame(tick);
    } else {
      // with reduced motion: one still picture of the displaced frame
      phase = playing ? 1 : 0;
      view.paint();
    }
  });

  // --------------------------------------------------- the plane of trials
  const kOf = () => q(Number($("#f3-k").value), 20);
  const cone = stage($("#f3-cone"), (ctx, w, h, c) => {
    const k = kOf();
    const m = wedge(k.toNumber());
    const ax = axes(ctx, w, h, c, {
      x0: 0,
      x1: RANGE + 0.6,
      y0: 0,
      y1: RANGE + 0.6,
      xTicks: [0, 4, 8, 12, 16],
      yTicks: [0, 4, 8, 12, 16],
      xLabel: "a",
      yLabel: "b",
      pad: [12, 12, 30, 34],
    });
    ctx.save();
    ctx.beginPath();
    ctx.rect(ax.left, ax.top, ax.right - ax.left, ax.bottom - ax.top);
    ctx.clip();
    if (m) {
      const far = 40;
      ctx.beginPath();
      ctx.moveTo(ax.X(0), ax.Y(0));
      ctx.lineTo(ax.X(far), ax.Y(far * m[0]));
      ctx.lineTo(ax.X(far), ax.Y(far * m[1]));
      ctx.closePath();
      ctx.fillStyle = c.refuteSoft;
      ctx.fill();
      ctx.strokeStyle = c.refute;
      ctx.lineWidth = 1;
      ctx.stroke();
    }
    for (let a = 0; a <= RANGE; a++)
      for (let b = 0; b <= RANGE; b++) {
        if (!a && !b) continue;
        const neg = f3TrialEnergy(k, a, b).sign < 0;
        ctx.beginPath();
        ctx.arc(ax.X(a), ax.Y(b), neg ? 3.5 : 1.6, 0, 2 * Math.PI);
        ctx.fillStyle = neg ? c.refute : c.ink2;
        ctx.fill();
      }
    const label = (a, b, text) => {
      ctx.beginPath();
      ctx.arc(ax.X(a), ax.Y(b), 6.5, 0, 2 * Math.PI);
      ctx.strokeStyle = c.ink;
      ctx.lineWidth = 1.5;
      ctx.stroke();
      ctx.fillStyle = c.ink;
      ctx.font = `12px ${c.mono}`;
      ctx.textAlign = "left";
      ctx.textBaseline = "top";
      ctx.fillText(text, ax.X(a) + 9, ax.Y(b) + 4);
    };
    label(1, 1, "(1, 1)");
    label(12, 13, "(12, 13)");
    ctx.restore();
  });

  function renderCone() {
    const k = kOf();
    $("#f3-k-out").innerHTML = `${fracHTML(k)} ≈ ${k.toNumber().toFixed(2)}`;
    const m = wedge(k.toNumber());
    const e11 = f3TrialEnergy(k, 1, 1);
    const e1213 = f3TrialEnergy(k, 12, 13);
    const wit = smallestWitness(k);
    const verdict = (e) => (e.sign < 0 ? "releases energy" : "costs energy");
    readout($("#f3-readout"), [
      ["Trial (1, 1)", `E = ${fracText(e11)} · ${verdict(e11)}`],
      ["Trial (12, 13)", `E = ${fracText(e1213)} · ${verdict(e1213)}`],
      ["Width of the red wedge", m ? `slopes ${m[0].toFixed(4)} to ${m[1].toFixed(4)}` : "closed: no motion of this family releases energy"],
      ["Smallest whole-number trial that releases energy", wit ? `(${wit[0]}, ${wit[1]}) · E = ${fracText(f3TrialEnergy(k, wit[0], wit[1]))}` : wit === null ? "none exists" : "none with entries up to 20,000"],
      ["Verdict for the two-cell frame", m ? pill("refuted", "BUCKLES") : pill("certified", "THIS FAMILY HOLDS")],
    ]);
    cone.paint();
  }
  $("#f3-k").addEventListener("input", renderCone);
  renderCone();
  await nextFrame();

  // ---- checks
  const log = ledger.open("lattice", "One cell passes, two buckle");
  const k0 = q(39, 4);
  log.attempt("Pre-loads balance at every joint", () => {
    const res = residualForces(cell);
    return [res.length === 18 && res.every((x) => x.isZero), `${res.length} force components, all 0`];
  });
  log.attempt("Bars per cell: 3 pushing, 24 pulling", () => {
    const push = cell.bars.filter((b) => b.stress.sign < 0).length;
    return [push === 3 && cell.bars.length === 27 && barDirections(cell).length === 27, `${cell.bars.length} bars`];
  });
  const want = { 1: "15,0,0", 2: "30,0,3", 3: "51,0,0", 4: "66,0,3" };
  const pencils = {};
  for (const n of [1, 2, 3, 4]) {
    pencils[n] = cyclicQuotient(cell, n);
    const r = inertiaCounts(pencilAt(pencils[n], k0));
    log.check(
      `${n} cell${n > 1 ? "s" : ""} glued in a ring at <var>k</var> = 39/4: exact count of directions`,
      [r.pos, r.zero, r.neg].join() === want[n],
      `${r.pos} cost energy · ${r.neg} release it`,
    );
    await nextFrame();
  }
  const K2 = pencilAt(pencils[2], k0);
  log.attempt("Trial (12, 13), summed bar by bar, gives −1784/15", () => {
    const e = quadEval(K2, alternatingTrial(12, 13));
    return [e.eq(q(-1784, 15)) && e.eq(f3TrialEnergy(k0, 12, 13)), fracText(e)];
  });
  log.attempt("Trial (1, 1) gives +48/25, so the obvious test reports stability", () => {
    const e = quadEval(K2, alternatingTrial(1, 1));
    return [e.eq(q(48, 25)) && e.eq(f3TrialEnergy(k0, 1, 1)), "+" + fracText(e)];
  });
  await nextFrame();
  log.attempt("The closed form equals the bar-by-bar sum on a grid of trials and stiffnesses", () => {
    let n = 0;
    for (const k of [q(1), q(39, 4), q(11)]) {
      const M = pencilAt(pencils[2], k);
      for (const [a, b] of [[1, 0], [0, 1], [2, 3], [-3, 5], [7, 7]]) {
        n++;
        if (!quadEval(M, alternatingTrial(a, b)).eq(f3TrialEnergy(k, a, b))) return [false, `differs at k = ${k}, (${a}, ${b})`];
      }
    }
    return [true, `${n} exact comparisons`];
  });
  log.attempt("At <var>k</var> = 39/4 the smallest whole-number trial that releases energy is (8, 9)", () => {
    const wit = smallestWitness(k0);
    let none = true;
    for (let a = 0; a <= 8; a++) for (let b = 0; b <= 8; b++) if ((a || b) && f3TrialEnergy(k0, a, b).sign < 0) none = false;
    return [wit[0] === 8 && wit[1] === 9 && none, `E = ${fracText(f3TrialEnergy(k0, 8, 9))}`];
  });
  await nextFrame();
  log.attempt("Just below the threshold three directions release energy, just above none do", () => {
    const lo = inertiaCounts(pencilAt(pencils[2], F3_BRACKET[0]));
    const hi = inertiaCounts(pencilAt(pencils[2], F3_BRACKET[1]));
    return [lo.neg === 3 && lo.zero === 0 && hi.neg === 0 && hi.zero === 0, `bracket width 2⁻⁴⁰ · ${lo.neg} → ${hi.neg}`];
  });
  log.attempt("696<var>k</var>² − 6325<var>k</var> − 5625 changes sign across the same bracket", () => {
    const lo = polyEval(F3_POLY, F3_BRACKET[0]);
    const hi = polyEval(F3_POLY, F3_BRACKET[1]);
    return [lo.sign < 0 && hi.sign > 0, "10889225057077/2⁴⁰ &lt; k* &lt; 10889225057078/2⁴⁰"];
  });
  log.done();
  void Q;
}
