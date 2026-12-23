// Station 1: floating point versus fractions, and a halving search that never arrives.

import { q, bitLength } from "../exact.js";
import { suiteAFamilies, runDyadicBisection } from "../lakatos.js";
import { $, stage, segmented, readout, fracHTML, fracText, ledger } from "./kit.js";

export function init() {
  const fams = suiteAFamilies();
  const runs = fams.map((f) => runDyadicBisection(f.A, f.C, 0, 10, f.star, 24));

  // measured versus counted
  const floatSum = 0.1 + 0.2;
  $("#float-demo").textContent = `0.1 + 0.2 = ${floatSum}`;
  $("#float-demo-note").textContent = `Is that equal to 0.3? Your browser says ${floatSum === 0.3}.`;
  const exactSum = q(1, 10).add(q(2, 10));
  $("#exact-demo").innerHTML = `${fracHTML("1/10")} + ${fracHTML("2/10")} = ${fracHTML(exactSum)}`;
  $("#exact-demo-note").textContent = `Is that equal to 3/10? ${exactSum.eq(q(3, 10))}. Whole numbers do not round.`;

  let fam = 2;
  let done = 6;

  const view = stage($("#bisect-canvas"), (ctx, w, h, c) => {
    const run = runs[fam];
    const star = fams[fam].star.toNumber();
    const rows = 7;
    const first = Math.max(0, done - rows);
    const labelW = w > 560 ? 170 : 0;
    const left = 34;
    const barW = w - left - labelW - 6;
    const stripH = 26;
    const rowH = Math.min(24, (h - stripH - 26) / rows);
    ctx.font = `11px ${c.mono}`;
    ctx.textBaseline = "middle";

    for (let s = first; s < done; s++) {
      const y = 6 + (s - first) * rowH;
      const prevLo = s === 0 ? 0 : run.path[s - 1].lo.toNumber();
      const prevHi = s === 0 ? 10 : run.path[s - 1].hi.toNumber();
      const step = run.path[s];
      // the half we now know about takes the verdict's colour
      ctx.fillStyle = step.certified ? c.proof : c.refute;
      ctx.fillRect(step.certified ? left + barW / 2 : left, y, barW / 2, rowH - 5);
      ctx.strokeStyle = c.ink2;
      ctx.lineWidth = 1;
      ctx.strokeRect(left + 0.5, y + 0.5, barW - 1, rowH - 6);
      // where the true threshold sits in this bracket
      const t = (star - prevLo) / (prevHi - prevLo);
      ctx.fillStyle = c.ink;
      ctx.fillRect(left + t * barW - 1, y - 3, 2, rowH + 1);
      ctx.fillStyle = c.ink2;
      ctx.textAlign = "right";
      ctx.fillText(String(s + 1), left - 8, y + rowH / 2 - 3);
      if (labelW) {
        ctx.textAlign = "left";
        ctx.fillText("tested " + String(step.mid), left + barW + 10, y + rowH / 2 - 3);
      }
    }
    if (done === 0) {
      ctx.fillStyle = c.ink2;
      ctx.textAlign = "left";
      ctx.fillText("Bracket 0 to 10. Nothing tested yet.", left, 20);
    }

    // the 24 choices, read as binary digits
    const y0 = h - stripH - 4;
    const cell = Math.min(26, (w - left - 6) / 24);
    for (let s = 0; s < 24; s++) {
      const x = left + s * cell;
      if (s < done) {
        const step = run.path[s];
        ctx.fillStyle = step.certified ? c.proof : c.refute;
        ctx.fillRect(x, y0, cell - 3, stripH - 6);
        ctx.fillStyle = c.surface;
        ctx.textAlign = "center";
        ctx.fillText(step.certified ? "0" : "1", x + (cell - 3) / 2, y0 + (stripH - 6) / 2 + 1);
      } else {
        ctx.strokeStyle = c.line;
        ctx.strokeRect(x + 0.5, y0 + 0.5, cell - 4, stripH - 7);
      }
    }
  });

  function update() {
    const run = runs[fam];
    const lo = done ? run.path[done - 1].lo : q(0);
    const hi = done ? run.path[done - 1].hi : q(10);
    const gap = hi.sub(fams[fam].star);
    readout($("#bisect-readout"), [
      ["Halvings done", String(done)],
      ["Bracket", `${fracText(lo)} &nbsp;to&nbsp; ${fracText(hi)}`],
      ["Width of the bracket", fracText(hi.sub(lo))],
      ["Upper end minus the true threshold " + fams[fam].star, fracText(gap) + (gap.isZero ? "" : " &nbsp;(not zero)")],
    ]);
    view.paint();
  }

  const famCtl = segmented(
    $("#bisect-family"),
    fams.map((f, i) => ({ value: i, label: fracHTML(f.star) })),
    fam,
    (v) => {
      fam = v;
      update();
    },
  );
  void famCtl;
  $("#bisect-step").addEventListener("click", () => {
    done = Math.min(24, done + 1);
    update();
  });
  $("#bisect-all").addEventListener("click", () => {
    done = 24;
    update();
  });
  $("#bisect-reset").addEventListener("click", () => {
    done = 0;
    update();
  });
  update();

  // ---- checks
  const log = ledger.open("exact", "Count, don't measure");
  log.check(
    "Floating point says 0.1 + 0.2 ≠ 0.3. As fractions, 1/10 + 2/10 = 3/10",
    floatSum !== 0.3 && exactSum.eq(q(3, 10)),
    `${floatSum} · 3/10`,
  );
  fams.forEach((f, i) => {
    log.check(
      `24 halvings from the bracket 0 to 10 miss ${fracHTML(f.star)}`,
      !runs[i].exactHit && runs[i].upperGap.sign > 0,
      "gap = " + fracText(runs[i].upperGap),
    );
  });
  log.attempt("All 72 tested midpoints are 10·m/2ⁿ, and none of the three thresholds is", () => {
    const dyadic = (x) => {
      const d = x.div(10).d;
      return (d & (d - 1n)) === 0n;
    };
    const mids = runs.flatMap((r) => r.path.map((p) => p.mid));
    const ok = mids.every(dyadic) && fams.every((f) => !dyadic(f.star));
    const widest = Math.max(...mids.map((m) => bitLength(m.d)));
    return [ok, `${mids.length} midpoints, denominators up to 2^${widest - 1}`];
  });
  log.done();
}
