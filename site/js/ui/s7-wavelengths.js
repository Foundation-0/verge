// Station 7: a ring of N sliders samples the energy curve at N angles.
// A proof has to cover every angle. Two kinds of proof are rebuilt here.

import { q, Q, quadEval } from "../exact.js";
import { chainParams, chainRing, chainSymbolAt, chainGram, verifyChainGram, chainCoefficients, ChainInterval, inertiaCounts } from "../lattice.js";
import { $, el, stage, axes, segmented, readout, fracHTML, fracText, pill, ledger, nextFrame } from "./kit.js";

const BASE = chainParams(1, "3/5", "-1/50");
const Kf = (theta, b = 0.6, t = -0.02) => (Math.cos(theta) - b) ** 2 + t;
const WINDOW = [Math.acos(0.6 + Math.sqrt(0.02)), Math.acos(0.6 - Math.sqrt(0.02))];
const DEG = (x) => `${Math.round((x * 180) / Math.PI)}°`;

// Least-failing ring sizes among the chains that pass rings 1 to 4, as
// tabulated in docs/TORUS.md.
const REPORTED_LEAST = { 5: 42, 6: 20, 7: 23, 8: 14, 9: 10, 10: 8, 11: 11, 12: 3, 13: 1, 14: 2, 15: 1, 16: 1, 19: 1, 20: 1, 21: 1 };

const LIFTS = [
  { value: "1/50", label: fracHTML("1/50") },
  { value: "1/1000", label: fracHTML("1/1000") },
  { value: "1/1000000", label: "10⁻⁶" },
  { value: "-1/50", label: "−" + fracHTML("1/50") + " (the buckling chain)" },
];

const pow10 = (e) => (e === 0 ? "1" : e === 1 ? "10" : "10" + String(e).replace("-", "⁻").replace(/\d/g, (d) => "⁰¹²³⁴⁵⁶⁷⁸⁹"[d]));

export async function init() {
  // ------------------------------------------------------------- one ring
  const ringCache = new Map();
  const ring = (N) => {
    if (!ringCache.has(N)) ringCache.set(N, inertiaCounts(chainRing(BASE, N)));
    return ringCache.get(N);
  };
  const samples = (N) => Array.from({ length: N }, (_, k) => (2 * Math.PI * k) / N);
  let N = Number($("#ring-n").value);

  const circle = stage($("#ring-circle"), (ctx, w, h, c) => {
    const cx = w / 2;
    const cy = h / 2;
    const R = Math.min(w, h) / 2 - 34;
    const P = (th) => [cx + R * Math.cos(th), cy - R * Math.sin(th)];
    ctx.strokeStyle = c.line;
    ctx.lineWidth = 1;
    ctx.beginPath();
    ctx.moveTo(cx - R - 12, cy);
    ctx.lineTo(cx + R + 12, cy);
    ctx.moveTo(cx, cy - R - 12);
    ctx.lineTo(cx, cy + R + 12);
    ctx.stroke();
    ctx.beginPath();
    ctx.arc(cx, cy, R, 0, 2 * Math.PI);
    ctx.strokeStyle = c.ink;
    ctx.lineWidth = 1.25;
    ctx.stroke();
    // the window of angles that release energy
    ctx.strokeStyle = c.refute;
    ctx.lineWidth = 7;
    for (const s of [1, -1]) {
      ctx.beginPath();
      ctx.arc(cx, cy, R, -s * WINDOW[0], -s * WINDOW[1], s > 0);
      ctx.stroke();
    }
    // the polygon of tested angles
    const th = samples(N);
    if (N > 2) {
      ctx.beginPath();
      th.forEach((a, i) => {
        const [x, y] = P(a);
        if (i) ctx.lineTo(x, y);
        else ctx.moveTo(x, y);
      });
      ctx.closePath();
      ctx.strokeStyle = c.ink2;
      ctx.lineWidth = 1;
      ctx.stroke();
    }
    for (const a of th) {
      const [x, y] = P(a);
      const bad = Kf(a) < 0;
      ctx.beginPath();
      ctx.arc(x, y, 5, 0, 2 * Math.PI);
      ctx.fillStyle = bad ? c.refute : c.ink;
      ctx.fill();
      ctx.strokeStyle = c.surface;
      ctx.lineWidth = 1.5;
      ctx.stroke();
    }
    // where the curve is lowest
    const [mx, my] = P(Math.acos(0.6));
    ctx.fillStyle = c.surface;
    ctx.strokeStyle = c.ink;
    ctx.lineWidth = 1.5;
    ctx.beginPath();
    ctx.rect(mx - 4, my - 4, 8, 8);
    ctx.fill();
    ctx.stroke();
    ctx.fillStyle = c.ink;
    ctx.font = `12px ${c.mono}`;
    ctx.textAlign = "left";
    ctx.textBaseline = "bottom";
    ctx.fillText("(3/5, 4/5)", mx + 8, my - 4);
  });

  const curve = stage($("#ring-curve"), (ctx, w, h, c) => {
    const y1 = 0.42;
    const ax = axes(ctx, w, h, c, {
      x0: 0,
      x1: Math.PI,
      y0: -0.06,
      y1,
      xTicks: [0, Math.PI / 3, Math.PI / 2, (2 * Math.PI) / 3, Math.PI],
      xFmt: DEG,
      yTicks: [0, 0.1, 0.2, 0.3, 0.4],
      xLabel: "θ",
      yLabel: "K",
    });
    ctx.save();
    ctx.beginPath();
    ctx.rect(ax.left, ax.top, ax.right - ax.left, ax.bottom - ax.top);
    ctx.clip();
    // below zero
    ctx.beginPath();
    for (let i = 0; i <= 80; i++) {
      const th = WINDOW[0] + ((WINDOW[1] - WINDOW[0]) * i) / 80;
      if (i) ctx.lineTo(ax.X(th), ax.Y(Kf(th)));
      else ctx.moveTo(ax.X(th), ax.Y(0));
    }
    ctx.closePath();
    ctx.fillStyle = c.refute;
    ctx.fill();
    ctx.beginPath();
    for (let i = 0; i <= 300; i++) {
      const th = (Math.PI * i) / 300;
      if (i) ctx.lineTo(ax.X(th), ax.Y(Kf(th)));
      else ctx.moveTo(ax.X(th), ax.Y(Kf(th)));
    }
    ctx.strokeStyle = c.ink;
    ctx.lineWidth = 2;
    ctx.stroke();
    // the samples a ring of N takes (the curve is symmetric, so fold them)
    const seen = new Set();
    for (const a of samples(N)) {
      const th = a > Math.PI ? 2 * Math.PI - a : a;
      const key = th.toFixed(9);
      if (seen.has(key)) continue;
      seen.add(key);
      const k = Kf(th);
      const bad = k < 0;
      ctx.strokeStyle = bad ? c.refute : c.ink2;
      ctx.lineWidth = 1;
      ctx.beginPath();
      ctx.moveTo(ax.X(th), ax.Y(0));
      ctx.lineTo(ax.X(th), ax.Y(Math.min(k, y1)));
      ctx.stroke();
      ctx.beginPath();
      ctx.arc(ax.X(th), ax.Y(Math.min(k, y1 - 0.008)), 4.5, 0, 2 * Math.PI);
      ctx.fillStyle = bad ? c.refute : c.ink;
      ctx.fill();
      ctx.strokeStyle = c.surface;
      ctx.lineWidth = 1.5;
      ctx.stroke();
    }
    ctx.restore();
    ctx.strokeStyle = c.ink;
    ctx.lineWidth = 1;
    ctx.beginPath();
    ctx.moveTo(ax.left, Math.round(ax.Y(0)) + 0.5);
    ctx.lineTo(ax.right, Math.round(ax.Y(0)) + 0.5);
    ctx.stroke();
  });

  function renderRing() {
    N = Number($("#ring-n").value);
    $("#ring-n-out").textContent = String(N);
    const r = ring(N);
    const low = Math.min(...samples(N).map((a) => Kf(a)));
    const ok = r.neg === 0 && r.zero === 0;
    const rows = [
      ["Exact sign count of the ring's energy matrix", `${r.pos} positive · ${r.zero} zero · ${r.neg} negative`],
      ["Lowest sampled value of K", `≈ ${low.toFixed(5).replace("-", "−")}`],
      ["Verdict for this ring", ok ? pill("certified", "PASSES") : pill("refuted", "BUCKLES")],
    ];
    if (N === 6) rows.push(["A whole-number motion that releases energy", `(2, 1, −1, −2, −1, 1) gives ${fracText(quadEval(chainRing(BASE, 6), [2, 1, -1, -2, -1, 1].map((x) => q(x))))}`]);
    if (ok) rows.push(["What that proves about the endless row", "nothing: the window is still there, this ring just stepped over it"]);
    readout($("#ring-readout"), rows);
    circle.paint();
    curve.paint();
  }
  $("#ring-n").addEventListener("input", renderRing);
  renderRing();

  // --------------------------------------------------------- the 500 chains
  const chains = [];
  for (let i = 0; i < 20; i++) {
    for (let j = 1; j <= 25; j++) {
      const b = q(2 * i - 19, 22);
      const a = q(i + j + 2, 10);
      const room = q(1).sub(b).lt(q(1)) ? q(1).sub(b) : q(1);
      const s = q(j <= 15 ? j : j - 15, 23).mul(room);
      let t = a.mul(s).mul(s);
      if (j <= 15) t = t.neg();
      const p = chainParams(a, b, t);
      const bad = t.sign < 0;
      const passes = [1, 2, 3, 4].map((n) => {
        const r = inertiaCounts(chainRing(p, n));
        return r.neg === 0 && r.zero === 0;
      });
      let least = Infinity;
      let gram = null;
      if (bad) {
        least = passes.indexOf(false) + 1;
        if (least === 0) {
          for (least = 5; least <= 64; least++) {
            const r = inertiaCounts(chainRing(p, least));
            if (r.neg > 0 || r.zero > 0) break;
          }
        }
      } else {
        const eps = t.div(2);
        gram = verifyChainGram(p, eps, chainGram(p, eps)).ok;
      }
      chains.push({ i, j, bad, passes, least, gram });
    }
    await nextFrame();
  }
  const maxLeast = Math.max(...chains.filter((x) => x.bad).map((x) => x.least));
  let L = Number($("#study-l").value);
  const stateOf = (ch) => (!ch.bad ? "stable" : ch.least <= L ? "caught" : "slipped");

  const study = stage($("#study-grid"), (ctx, w, h, c) => {
    const gap = 10;
    const cw = w / 20;
    const chh = (h - gap) / 25;
    for (const ch of chains) {
      const x = ch.i * cw;
      const y = (ch.j - 1) * chh + (ch.j > 15 ? gap : 0);
      const st = stateOf(ch);
      if (st === "caught") {
        ctx.fillStyle = c.refuteSoft;
        ctx.fillRect(x + 1.5, y + 1.5, cw - 3, chh - 3);
        ctx.strokeStyle = c.refute;
        ctx.lineWidth = 1;
        ctx.strokeRect(x + 2, y + 2, cw - 4, chh - 4);
      } else {
        ctx.fillStyle = st === "stable" ? c.proof : c.refute;
        ctx.fillRect(x + 1.5, y + 1.5, cw - 3, chh - 3);
      }
    }
    ctx.strokeStyle = c.ink;
    ctx.lineWidth = 1;
    ctx.beginPath();
    ctx.moveTo(0, Math.round(15 * chh + gap / 2) + 0.5);
    ctx.lineTo(w, Math.round(15 * chh + gap / 2) + 0.5);
    ctx.stroke();
  });

  function renderStudy() {
    L = Number($("#study-l").value);
    $("#study-l-out").textContent = String(L);
    const count = { stable: 0, caught: 0, slipped: 0 };
    for (const ch of chains) count[stateOf(ch)]++;
    const row = (cls, text, n) => el("div", {}, el("span", { class: "sw " + cls }), el("span", {}, text), el("span", { class: "n" }, String(n)));
    $("#study-legend").replaceChildren(
      row("slipped", `buckles, yet passes every ring up to ${L}`, count.slipped),
      row("caught", `buckles, and some ring up to ${L} shows it`, count.caught),
      row("stable", "safe, with a proof covering every wavelength", count.stable),
    );
    const released = count.stable + count.slipped;
    readout($("#study-readout"), [
      ["Designs the ring tests would release", String(released)],
      ["Of those, designs that buckle", count.slipped ? `${count.slipped} (${((100 * count.slipped) / released).toFixed(1)}%)` : "0"],
      ["Longest ring needed to catch them all", `${maxLeast} sliders`],
      count.slipped === 0 ? ["Caveat", "that number is known only because this family was built with the answer in hand"] : null,
    ]);
    study.paint();
  }
  $("#study-l").addEventListener("input", renderStudy);
  renderStudy();
  await nextFrame();

  // ------------------------------------------------------- the two proofs
  const proofs = new Map();
  const proofFor = (tText) => {
    if (!proofs.has(tText)) {
      const p = chainParams(1, "3/5", tText);
      const iv = new ChainInterval(p);
      const found = iv.search();
      const replayed = found.complete && iv.replay(found.tree);
      const theta = (u) => Math.acos(Math.max(-1, Math.min(1, (-2 * u) / (1 + u * u))));
      const steps = found.leaves.map((lf) => {
        const cN = lf.center.toNumber();
        const hN = lf.half.toNumber();
        return { a: theta(cN - hN), b: theta(cN + hN), bound: lf.value.sub(lf.delta).toNumber(), level: lf.level };
      });
      let margin = null;
      for (const lf of found.leaves) {
        const m = lf.value.sub(lf.delta);
        if (margin === null || m.lt(margin)) margin = m;
      }
      proofs.set(tText, { p, t: Q.of(tText), found, replayed, steps, margin, depth: Math.max(0, ...found.leaves.map((l) => l.level)) });
    }
    return proofs.get(tText);
  };
  let lift = "1/50";

  const weyl = stage($("#weyl-canvas"), (ctx, w, h, c) => {
    const pr = proofFor(lift);
    const tN = pr.t.toNumber();
    const xT = [0, Math.PI / 3, Math.PI / 2, (2 * Math.PI) / 3, Math.PI];
    if (!pr.found.complete) {
      const ax = axes(ctx, w, h, c, { x0: 0, x1: Math.PI, y0: -0.06, y1: 0.42, xTicks: xT, xFmt: DEG, yTicks: [0, 0.1, 0.2, 0.3, 0.4], xLabel: "θ", yLabel: "K" });
      ctx.save();
      ctx.beginPath();
      ctx.rect(ax.left, ax.top, ax.right - ax.left, ax.bottom - ax.top);
      ctx.clip();
      ctx.beginPath();
      for (let i = 0; i <= 300; i++) {
        const th = (Math.PI * i) / 300;
        if (i) ctx.lineTo(ax.X(th), ax.Y(Kf(th, 0.6, tN)));
        else ctx.moveTo(ax.X(th), ax.Y(Kf(th, 0.6, tN)));
      }
      ctx.strokeStyle = c.ink;
      ctx.lineWidth = 2;
      ctx.stroke();
      ctx.restore();
      ctx.strokeStyle = c.ink;
      ctx.lineWidth = 1;
      ctx.beginPath();
      ctx.moveTo(ax.left, Math.round(ax.Y(0)) + 0.5);
      ctx.lineTo(ax.right, Math.round(ax.Y(0)) + 0.5);
      ctx.stroke();
      const f = pr.found.failure;
      if (f) {
        const th = Math.acos(f.cos.toNumber());
        const x = ax.X(th);
        const y = ax.Y(f.value.toNumber());
        ctx.fillStyle = c.refute;
        ctx.beginPath();
        ctx.moveTo(x, y - 7);
        ctx.lineTo(x + 7, y + 6);
        ctx.lineTo(x - 7, y + 6);
        ctx.closePath();
        ctx.fill();
        ctx.font = `12px ${c.mono}`;
        ctx.textAlign = "left";
        ctx.textBaseline = "top";
        ctx.fillText("the search lands here", x + 12, y - 2);
      }
      return;
    }
    // proved case: logarithmic height so the narrow gap above zero is visible
    const lo = Math.floor(Math.log10(tN)) - 1;
    const ticks = [];
    for (let e = lo; e <= 0; e++) ticks.push(e);
    const ax = axes(ctx, w, h, c, { x0: 0, x1: Math.PI, y0: lo, y1: 0.6, xTicks: xT, xFmt: DEG, yTicks: ticks, yFmt: pow10, xLabel: "θ", yLabel: "K, log scale" });
    const Y = (v) => ax.Y(Math.max(lo, Math.log10(Math.max(v, 1e-300))));
    // staircase of proved lower bounds
    ctx.fillStyle = c.proofSoft;
    ctx.strokeStyle = c.proof;
    ctx.lineWidth = 1;
    for (const s of pr.steps) {
      const xa = ax.X(Math.min(s.a, s.b));
      const xb = ax.X(Math.max(s.a, s.b));
      const y = Y(s.bound);
      ctx.fillRect(xa, y, xb - xa, ax.bottom - y);
      ctx.beginPath();
      ctx.moveTo(xa, y);
      ctx.lineTo(xb, y);
      ctx.stroke();
    }
    if (pr.steps.length <= 400) {
      ctx.strokeStyle = c.surface;
      ctx.lineWidth = 1;
      for (const s of pr.steps) {
        const xa = Math.round(ax.X(Math.max(s.a, s.b))) + 0.5;
        ctx.beginPath();
        ctx.moveTo(xa, Y(s.bound));
        ctx.lineTo(xa, ax.bottom);
        ctx.stroke();
      }
    }
    ctx.beginPath();
    for (let i = 0; i <= 600; i++) {
      const th = (Math.PI * i) / 600;
      const y = Y(Kf(th, 0.6, tN));
      if (i) ctx.lineTo(ax.X(th), y);
      else ctx.moveTo(ax.X(th), y);
    }
    ctx.strokeStyle = c.ink;
    ctx.lineWidth = 2;
    ctx.stroke();
  });

  function renderGram() {
    const pr = proofFor(lift);
    const k = Number($("#gram-eps").value);
    const mag = pr.t.abs();
    const eps = mag.mul(q(k, 12));
    $("#gram-eps-out").innerHTML = fracHTML(eps);
    const Qm = chainGram(pr.p, eps);
    const v = verifyChainGram(pr.p, eps, Qm);
    const grid = el("div", { class: "matrix gram-matrix", style: "grid-template-columns: repeat(3, auto)" });
    Qm.forEach((row) => row.forEach((x) => grid.append(el("span", {}, fracText(x)))));
    const names = ["main diagonal", "next diagonal", "corner"];
    const wants = ["constant term − ε", "cos θ term ÷ 2", "cos 2θ term ÷ 2"];
    const rows = v.sums.map((s, r) => [`${names[r]} adds to`, `${fracText(s)} ${s.eq(v.target[r]) ? "=" : "≠"} ${fracText(v.target[r])} <span class="digits">${wants[r]}</span>`]);
    rows.push(["weights after completing the square", v.pivots.map((x) => fracText(x)).join(", ") + (v.positive ? " · all positive" : " · not all positive")]);
    let note;
    if (v.ok) note = `${pill("certified", "PROVED")} K(θ) ≥ ${fracText(eps)} for every θ, with no angle sampled.`;
    else if (pr.t.sign < 0) note = `${pill("refuted", "NO TABLE")} This table fails, and none can pass: a sum of squares is never negative, and this curve is.`;
    else note = `${pill("open", "TOO GREEDY")} At ε = t the curve touches the margin, the table loses a weight, and the check fails. Any smaller margin works.`;
    const host = $("#gram-view");
    const read = el("div", { class: "readout" });
    readout(read, rows);
    host.replaceChildren(grid, read, el("p", { class: "outcome", html: note }));
  }

  function renderProof() {
    const pr = proofFor(lift);
    const f = pr.found;
    if (f.complete) {
      readout($("#weyl-readout"), [
        ["Boxes that cover the half-circle", `${f.leaves.length}`],
        ["The whole proof", `${f.tree.length} bytes, deepest split ${pr.depth} levels`],
        ["Replayed from those bytes alone", pr.replayed ? pill("certified", "EVERY BOX POSITIVE") : pill("refuted", "FAILED")],
        ["Smallest proved bound on any box", "≈ " + pr.margin.toNumber().toExponential(2).replace("-", "−")],
      ]);
    } else {
      readout($("#weyl-readout"), [
        ["The search stops at", `cos θ = ${fracText(f.failure.cos)}`],
        ["Exact value there", `K = ${fracText(f.failure.value)}`],
        ["Verdict", pill("refuted", "NOT POSITIVE")],
      ]);
    }
    weyl.paint();
    renderGram();
  }
  segmented($("#proof-t"), LIFTS, lift, (v) => {
    lift = v;
    renderProof();
  });
  $("#gram-eps").addEventListener("input", renderGram);
  renderProof();
  await nextFrame();

  // ---- checks
  const log = ledger.open("wavelengths", "Every wavelength at once");
  log.check(
    "Rings of 1 to 5 sliders have only positive directions",
    [1, 2, 3, 4, 5].every((n) => ring(n).neg === 0 && ring(n).zero === 0),
    "exact sign counts",
  );
  log.check("The ring of 6 has a direction that releases energy", ring(6).neg > 0, `${ring(6).pos} positive · ${ring(6).neg} negative`);
  log.attempt("The motion (2, 1, −1, −2, −1, 1) on the ring of 6 gives −3/25", () => {
    const e = quadEval(chainRing(BASE, 6), [2, 1, -1, -2, -1, 1].map((x) => q(x)));
    return [e.eq(q(-3, 25)), fracText(e)];
  });
  log.attempt("For rings 1 to 24, the exact negative count equals the number of angles inside the window", () => {
    const failing = [];
    for (let n = 1; n <= 24; n++) {
      const predicted = samples(n).filter((a) => Kf(a) < 0).length;
      if (ring(n).neg !== predicted) return [false, "differs at N = " + n];
      if (predicted) failing.push(n);
    }
    return [true, "fails at N = " + failing.join(", ")];
  });
  log.check("At the 3-4-5 point the curve equals its lift exactly", chainSymbolAt(BASE, q(3, 5)).eq(q(-1, 50)) && q(9, 25).add(q(16, 25)).eq(1), "K = −1/50 at (3/5, 4/5)");
  const bad = chains.filter((x) => x.bad);
  const passN = [0, 1, 2, 3].map((k) => chains.filter((x) => x.passes[k]).length);
  const falseN = [0, 1, 2, 3].map((k) => bad.filter((x) => x.passes[k]).length);
  log.check("500 chains, 300 of them built to buckle", chains.length === 500 && bad.length === 300, `${bad.length} of ${chains.length}`);
  log.check("Chains passing a ring of 1, 2, 3, 4", passN.join() === "500,458,398,370", passN.join(" · "));
  log.check("Buckling chains among them", falseN.join() === "300,258,198,170", falseN.join(" · "));
  const all4 = chains.filter((x) => x.passes.every(Boolean));
  const slipped = all4.filter((x) => x.bad);
  log.check("Passing all four rings: 339 chains, 139 of which buckle", all4.length === 339 && slipped.length === 139, `${all4.length} · ${slipped.length}`);
  const hist = {};
  for (const x of slipped) hist[x.least] = (hist[x.least] || 0) + 1;
  log.check(
    "First ring size that catches each of the 139 matches the repo's table",
    JSON.stringify(hist) === JSON.stringify(REPORTED_LEAST),
    Object.entries(hist)
      .map(([k, v]) => `${k}:${v}`)
      .join(" "),
  );
  const safe = chains.filter((x) => !x.bad);
  log.check("Each of the 200 safe chains has a table of numbers that passes the check", safe.length === 200 && safe.every((x) => x.gram === true), `${safe.filter((x) => x.gram).length} of ${safe.length}`);
  for (const tText of ["1/50", "1/1000", "1/1000000"]) {
    const pr = proofFor(tText);
    log.check(`Covering proof for lift ${tText === "1/1000000" ? "10⁻⁶" : tText}: found, then replayed from its bytes`, pr.found.complete && pr.replayed, `${pr.found.leaves.length} boxes · ${pr.found.tree.length} bytes`);
    await nextFrame();
  }
  log.attempt("For the buckling chain the search ends at a point where K is not positive", () => {
    const pr = proofFor("-1/50");
    const f = pr.found.failure;
    return [!pr.found.complete && f && f.value.sign <= 0 && f.cos.mul(f.cos).add(f.sin.mul(f.sin)).eq(1), `K = ${fracText(f.value)} at cos θ = ${fracText(f.cos)}`];
  });
  log.attempt("The table for lift 1/50 with margin 1/100 reproduces all three coefficients", () => {
    const p = chainParams(1, "3/5", "1/50");
    const v = verifyChainGram(p, q(1, 100), chainGram(p, q(1, 100)));
    const cf = chainCoefficients(p);
    return [v.ok && v.coefficientsMatch, `c₀ = ${fracText(cf.c0)} · c₁ = ${fracText(cf.c1)} · c₂ = ${fracText(cf.c2)}`];
  });
  log.done();
}
