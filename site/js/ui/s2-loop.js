// Station 2: the prove / refute / tighten loop, stepped and drawn.

import { q } from "../exact.js";
import { suiteAFamilies, runLakatosLoop, quadEval, pencilMat, verifySosExact } from "../lakatos.js";
import { $, stage, axes, segmented, fracHTML, fracText, vecText, pill, minEigen, ledger } from "./kit.js";

const STRATEGIES = [
  { value: "multimode_rref", label: "Use every counterexample" },
  { value: "sequential_novel", label: "One new direction per round" },
  { value: "naive_first_only", label: "Always the first one seen" },
];

export function init() {
  const fams = suiteAFamilies();
  const cache = new Map();
  const run = (f, s) => {
    const key = f + s;
    if (!cache.has(key)) cache.set(key, runLakatosLoop(fams[f].A, fams[f].C, 0, s, s === "naive_first_only" ? 8 : 12));
    return cache.get(key);
  };

  let fam = 2;
  let strategy = "naive_first_only";
  let out = run(fam, strategy);

  const curves = fams.map((f) => {
    const A = f.A.map((r) => r.map((x) => x.toNumber()));
    const C = f.C.map((r) => r.map((x) => x.toNumber()));
    const star = f.star.toNumber();
    const xmax = Math.ceil(star + 0.6);
    const pts = [];
    for (let i = 0; i <= 240; i++) {
      const a = (xmax * i) / 240;
      pts.push([a, minEigen(A.map((row, r) => row.map((x, cc) => a * x + C[r][cc])))]);
    }
    return { pts, xmax, star, eig: (a) => minEigen(A.map((row, r) => row.map((x, cc) => a * x + C[r][cc]))) };
  });

  const chart = stage($("#loop-chart"), (ctx, w, h, c) => {
    const cur = curves[fam];
    const ys = cur.pts.map((p) => p[1]);
    const ymin = Math.min(...ys);
    const ymax = Math.max(...ys, 0.2);
    const padY = (ymax - ymin) * 0.12;
    const xt = [];
    for (let x = 0; x <= cur.xmax; x++) xt.push(x);
    const ax = axes(ctx, w, h, c, {
      x0: 0,
      x1: cur.xmax,
      y0: ymin - padY,
      y1: ymax + padY,
      xTicks: xt,
      yTicks: [0],
      xLabel: "α",
      pad: [16, 16, 32, 30],
    });
    // the region where the claim is false
    ctx.beginPath();
    ctx.moveTo(ax.X(0), ax.Y(0));
    for (const [x, y] of cur.pts) ctx.lineTo(ax.X(x), ax.Y(Math.min(y, 0)));
    ctx.lineTo(ax.X(cur.xmax), ax.Y(0));
    ctx.closePath();
    ctx.fillStyle = c.refuteSoft;
    ctx.fill();
    // zero line and the threshold
    ctx.strokeStyle = c.ink;
    ctx.lineWidth = 1;
    ctx.beginPath();
    ctx.moveTo(ax.left, Math.round(ax.Y(0)) + 0.5);
    ctx.lineTo(ax.right, Math.round(ax.Y(0)) + 0.5);
    ctx.moveTo(Math.round(ax.X(cur.star)) + 0.5, ax.top);
    ctx.lineTo(Math.round(ax.X(cur.star)) + 0.5, ax.bottom);
    ctx.stroke();
    ctx.fillStyle = c.ink;
    ctx.font = `12px ${c.mono}`;
    ctx.textAlign = cur.star > cur.xmax * 0.8 ? "right" : "left";
    ctx.textBaseline = "top";
    ctx.fillText("α* = " + fams[fam].star, ax.X(cur.star) + (ctx.textAlign === "right" ? -6 : 6), ax.top + 2);
    // the curve
    ctx.beginPath();
    cur.pts.forEach(([x, y], i) => (i ? ctx.lineTo(ax.X(x), ax.Y(y)) : ctx.moveTo(ax.X(x), ax.Y(y))));
    ctx.strokeStyle = c.ink;
    ctx.lineWidth = 2;
    ctx.stroke();
    // the guesses
    ctx.font = `11px ${c.mono}`;
    ctx.textAlign = "center";
    out.trace.forEach((t, i) => {
      const a = t.alpha.toNumber();
      const x = ax.X(a);
      const y = ax.Y(cur.eig(a));
      const ok = t.verdict === "CERTIFIED";
      ctx.beginPath();
      ctx.arc(x, y, 5, 0, 2 * Math.PI);
      ctx.fillStyle = ok ? c.proof : c.refute;
      ctx.fill();
      ctx.strokeStyle = c.surface;
      ctx.lineWidth = 1.5;
      ctx.stroke();
      ctx.fillStyle = c.ink;
      ctx.textBaseline = "bottom";
      ctx.fillText(String(i), x, y - 8 - (i % 3) * 11);
    });
  });

  const bits = stage($("#loop-bits"), (ctx, w, h, c) => {
    const vals = out.trace.map((t) => t.alphaBits);
    const last = out.trace[out.trace.length - 1];
    if (last.nextAlphaBits) vals.push(last.nextAlphaBits);
    const top = Math.max(40, ...vals) * 1.12;
    const ticks = top > 500 ? [0, 500, 1000, 1500, 2000] : top > 100 ? [0, 50, 100, 150] : [0, 10, 20, 30, 40];
    const ax = axes(ctx, w, h, c, { x0: -0.6, x1: Math.max(vals.length, 3) - 0.4, y0: 0, y1: top, yTicks: ticks.filter((t) => t <= top), yLabel: "bits", pad: [18, 10, 32, 40] });
    const bw = Math.min(34, (ax.right - ax.left) / Math.max(vals.length, 3) - 6);
    ctx.font = `11px ${c.mono}`;
    vals.forEach((v, i) => {
      const x = ax.X(i);
      const over = v > 2000;
      ctx.fillStyle = over ? c.refute : c.ink;
      ctx.fillRect(x - bw / 2, ax.Y(v), bw, ax.bottom - ax.Y(v));
      ctx.fillStyle = c.ink;
      ctx.textAlign = "center";
      ctx.textBaseline = "bottom";
      ctx.fillText(String(v), x, ax.Y(v) - 3);
      ctx.fillStyle = c.ink2;
      ctx.textBaseline = "top";
      ctx.fillText(String(i), x, ax.bottom + 6);
    });
    if (top > 2000) {
      ctx.setLineDash([4, 4]);
      ctx.strokeStyle = c.refute;
      ctx.beginPath();
      ctx.moveTo(ax.left, ax.Y(2000));
      ctx.lineTo(ax.right, ax.Y(2000));
      ctx.stroke();
      ctx.setLineDash([]);
    }
    ctx.fillStyle = c.ink2;
    ctx.textAlign = "right";
    ctx.textBaseline = "bottom";
    ctx.fillText("round", ax.right, h - 2);
  });

  const HOW = (mode) => (mode.startsWith("SUBSPACE") ? `determinant root on their span (dimension ${mode.split("_").pop()})` : "zero crossing on this direction");
  // Long fractions are shown by value and size. The exact digits stay in the engine.
  const compact = (x) => {
    const s = x.toString();
    if (s.length <= 16) return fracText(x);
    return `≈ ${x.toNumber().toPrecision(7).replace("-", "−")} <span class="digits">${x.bits} bits</span>`;
  };
  const compactVec = (v) => {
    const s = vecText(v);
    if (v.map(String).join().length <= 26) return s;
    const longest = Math.max(...v.map((x) => x.toString().replace("-", "").length));
    return `(${fracText(v[0], 4)}, …) <span class="digits">${v.length} entries, up to ${longest} digits</span>`;
  };

  function render() {
    out = run(fam, strategy);
    $("#loop-blurb").textContent = fams[fam].blurb;
    const body = $("#loop-trace tbody");
    body.replaceChildren();
    for (const t of out.trace) {
      const tr = document.createElement("tr");
      if (t.verdict === "CERTIFIED") {
        tr.innerHTML = `<td>${t.step}</td><td>${compact(t.alpha)}</td><td>${pill("certified", "CERTIFIED")}</td><td colspan="4" class="wrap">sum of ${t.sosTerms} squares, multiplied back and compared</td>`;
      } else if (t.verdict === "REFUTED") {
        const more = t.witnessesUsed > 1 ? ` <span class="digits">+ ${t.witnessesUsed - 1} more</span>` : "";
        tr.innerHTML = `<td>${t.step}</td><td>${compact(t.alpha)}</td><td>${pill("refuted", "REFUTED")}</td><td>${compactVec(t.primaryWitness)}${more}</td><td>${compact(t.witnessValue)}</td><td>${compact(t.nextAlpha)}</td><td class="wrap">${HOW(t.mode)}</td>`;
      } else {
        tr.innerHTML = `<td>${t.step}</td><td>${compact(t.alpha)}</td><td>${pill("open", "STOPPED")}</td><td colspan="4" class="wrap">the next guess would need ${t.nextAlphaBits} bits to write down</td>`;
      }
      body.append(tr);
    }
    const star = fams[fam].star;
    const outcome = $("#loop-outcome");
    if (out.converged) {
      outcome.innerHTML = `Reached <var>α</var>* = ${fracHTML(out.alphaStar)} after ${out.tighteningSteps} round${out.tighteningSteps === 1 ? "" : "s"} of tightening. The largest fraction along the way took ${out.maxAlphaBits} bits.`;
    } else {
      const last = out.trace[out.trace.length - 1].alpha;
      outcome.innerHTML = `Stopped after ${out.tighteningSteps} rounds at <var>α</var> ≈ ${last.toNumber().toFixed(6)}, short of ${fracHTML(star)} ≈ ${star.toNumber().toFixed(6)}. The counterexamples never left a ${out.subspaceDimReached}-dimensional slice, so the fourth bad direction was never seen.`;
    }
    chart.paint();
    bits.paint();
  }

  segmented(
    $("#loop-family"),
    fams.map((f, i) => ({ value: i, label: `${f.label} · ${fracHTML(f.star)}` })),
    fam,
    (v) => {
      fam = v;
      render();
    },
  );
  segmented($("#loop-strategy"), STRATEGIES, strategy, (v) => {
    strategy = v;
    render();
  });
  render();

  // ---- checks
  const log = ledger.open("loop", "Prove, refute, tighten");
  let witnessCount = 0;
  let witnessOk = true;
  let certCount = 0;
  let certOk = true;
  fams.forEach((f, i) => {
    for (const s of STRATEGIES) {
      const r = run(i, s.value);
      for (const t of r.trace) {
        if (t.verdict !== "REFUTED") continue;
        const M = pencilMat(f.A, f.C, t.alpha);
        for (const wv of t.witnesses) {
          witnessCount++;
          if (quadEval(M, wv).sign >= 0) witnessOk = false;
        }
      }
      if (r.converged) {
        certCount++;
        if (!verifySosExact(pencilMat(f.A, f.C, r.alphaStar), r.sos)) certOk = false;
      }
    }
    const mm = run(i, "multimode_rref");
    log.check(
      `${f.label}: using every counterexample reaches ${fracHTML(f.star)} in one round`,
      mm.converged && mm.alphaStar.eq(f.star) && mm.tighteningSteps === 1,
      `α* = ${f.star} · ${mm.maxAlphaBits} bits`,
    );
    const sq = run(i, "sequential_novel");
    log.check(
      `${f.label}: one new direction per round also reaches it`,
      sq.converged && sq.alphaStar.eq(f.star),
      `${sq.tighteningSteps} round${sq.tighteningSteps === 1 ? "" : "s"} · up to ${sq.maxAlphaBits} bits`,
    );
  });
  const naive = run(2, "naive_first_only");
  log.check(
    "Multi-mode with the first-seen refuter stalls and is stopped past 2,000 bits",
    !naive.converged && naive.maxAlphaBits > 2000 && naive.subspaceDimReached === 3,
    `${naive.tighteningSteps} rounds · ${naive.maxAlphaBits} bits · dimension ${naive.subspaceDimReached} of 4`,
  );
  log.check("Every counterexample in all nine runs replays to a value below zero", witnessOk, `${witnessCount} vectors`);
  log.check("Every certificate in all nine runs multiplies back to its matrix", certOk, `${certCount} certificates`);
  log.done();
  void q;
}
