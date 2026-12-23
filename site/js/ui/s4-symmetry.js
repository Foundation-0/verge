// Station 4: six statements proved from scratch, then again with four shared
// definitions. One dot per arithmetic step, same scale on both sides.

import {
  compressionRow,
  randomNullDefinitions,
  asymmetricTargetControl,
  THEOREMS,
  IRREVERSIBLE,
  SUITE_B_SIZES,
} from "../compression.js";
import { pEq, pSwap } from "../poly.js";
import { $, el, stage, axes, segmented, fracHTML, ledger, nextFrame } from "./kit.js";

const GUTTER = 26;
const LABEL_H = 12;

// Rows needed to lay the segments out at dot pitch s in a field `width` wide.
function layout(segments, width, s) {
  const cols = Math.max(1, Math.floor((width - GUTTER) / s));
  let y = 0;
  const placed = [];
  for (const seg of segments) {
    const rows = Math.ceil(seg.n / cols);
    placed.push({ ...seg, y, rows });
    y += Math.max(rows * s, LABEL_H) + 3;
  }
  return { cols, height: y, placed };
}

function pitchFor(segments, width, height) {
  let lo = 1.2;
  let hi = 14;
  for (let i = 0; i < 30; i++) {
    const mid = (lo + hi) / 2;
    if (layout(segments, width, mid).height <= height - 4) lo = mid;
    else hi = mid;
  }
  return lo;
}

function segmentsOf(dag) {
  const out = [];
  for (let i = 0; i + 1 < dag.marks.length; i++) {
    const [label, from] = dag.marks[i];
    out.push({ label, from, n: dag.marks[i + 1][1] - from });
  }
  return out;
}

export async function init() {
  const rows = new Map();
  for (const N of SUITE_B_SIZES) {
    rows.set(N, compressionRow(N));
    await nextFrame();
  }
  let N = 6;
  const fregeCanvas = $("#sym-frege");

  const pitch = () => {
    const w = Math.max(120, fregeCanvas.clientWidth || 640);
    const h = Math.round((w * 360) / 640);
    return pitchFor(segmentsOf(rows.get(N).frege), w, h);
  };

  function dots(ctx, c, dag, seg, x0, y0, cols, s) {
    const size = Math.max(1, s - (s > 5 ? 1.5 : s > 2.5 ? 0.8 : 0.3));
    for (const dark of [false, true]) {
      ctx.fillStyle = dark ? c.ink : c.line;
      for (let k = 0; k < seg.n; k++) {
        if (IRREVERSIBLE.has(dag.ops[seg.from + k]) !== dark) continue;
        ctx.fillRect(x0 + (k % cols) * s, y0 + Math.floor(k / cols) * s, size, size);
      }
    }
  }

  const frege = stage(fregeCanvas, (ctx, w, h, c) => {
    const dag = rows.get(N).frege;
    const segs = segmentsOf(dag);
    const s = pitchFor(segs, w, h);
    const lay = layout(segs, w, s);
    ctx.font = `10px ${c.mono}`;
    ctx.textBaseline = "top";
    for (const seg of lay.placed) {
      ctx.fillStyle = c.ink2;
      ctx.fillText(seg.label, 0, seg.y);
      dots(ctx, c, dag, seg, GUTTER, seg.y, lay.cols, s);
    }
  });

  const ef = stage($("#sym-ef"), (ctx, w, h, c) => {
    const row = rows.get(N);
    const dag = row.ef;
    const s = pitch();
    const cols = Math.max(1, Math.floor(w / s));
    const groups = [
      { label: `4 definitions · ${row.efDefNodes} steps`, from: 0, n: row.efDefNodes },
      { label: `6 statements · ${row.efNodes - row.efDefNodes} steps`, from: row.efDefNodes, n: row.efNodes - row.efDefNodes },
    ];
    let y = 0;
    ctx.font = `10px ${c.mono}`;
    ctx.textBaseline = "top";
    for (const g of groups) {
      ctx.fillStyle = c.ink2;
      ctx.fillText(g.label, 0, y);
      y += 15;
      dots(ctx, c, dag, g, 0, y, cols, s);
      y += Math.ceil(g.n / cols) * s + 12;
    }
  });

  const chart = stage($("#sym-chart"), (ctx, w, h, c) => {
    const pts = SUITE_B_SIZES.map((n) => [n, rows.get(n).ratio.toNumber()]);
    const ax = axes(ctx, w, h, c, {
      x0: 2.4,
      x1: 12.8,
      y0: 0,
      y1: 270,
      xTicks: SUITE_B_SIZES,
      yTicks: [0, 50, 100, 150, 200, 250],
      xLabel: "N",
      yLabel: "× shorter",
    });
    ctx.beginPath();
    pts.forEach(([x, y], i) => (i ? ctx.lineTo(ax.X(x), ax.Y(y)) : ctx.moveTo(ax.X(x), ax.Y(y))));
    ctx.strokeStyle = c.ink;
    ctx.lineWidth = 2;
    ctx.stroke();
    ctx.font = `11px ${c.mono}`;
    ctx.textBaseline = "bottom";
    for (const [x, y] of pts) {
      const here = x === N;
      ctx.beginPath();
      ctx.arc(ax.X(x), ax.Y(y), here ? 6 : 4, 0, 2 * Math.PI);
      ctx.fillStyle = here ? c.proof : c.ink;
      ctx.fill();
      ctx.strokeStyle = c.surface;
      ctx.lineWidth = 1.5;
      ctx.stroke();
      ctx.fillStyle = here ? c.proof : c.ink2;
      ctx.textAlign = "right";
      ctx.fillText(y.toFixed(1), ax.X(x) - 5, ax.Y(y) - 7);
    }
  });

  function render() {
    const row = rows.get(N);
    $("#sym-frege-count").textContent = `${row.fregeNodes.toLocaleString("en")} steps`;
    $("#sym-ef-count").textContent = `${row.efNodes} steps`;
    const stat = (n, l) => el("div", { class: "stat" }, el("span", { class: "n", html: n }), el("span", { class: "l", html: l }));
    $("#sym-stats").replaceChildren(
      stat(row.fregeNodes.toLocaleString("en"), "steps from scratch"),
      stat(String(row.efNodes), `steps with definitions, ${row.efDefNodes} of them spent on the definitions`),
      stat("+" + row.deltaK.toLocaleString("en"), "steps saved: before − definitions − after"),
      stat(fracHTML(row.ratio), `times shorter, about ${row.ratio.toNumber().toFixed(1)}`),
    );
    const fs = segmentsOf(row.frege);
    const es = segmentsOf(row.ef).slice(1);
    $("#sym-theorems tbody").replaceChildren(
      ...THEOREMS.map((t, i) =>
        el(
          "tr",
          {},
          el("td", {}, t.id),
          el("td", { html: `${t.lhs.replace(/_\{([^}]*)\}/g, (m, g) => "<sub>" + g.replace(/</g, "&lt;") + "</sub>")} <span class="digits">${fs[i].n.toLocaleString("en")} steps</span>` }),
          el("td", { html: `${t.rhs} <span class="digits">${es[i].n} step${es[i].n === 1 ? "" : "s"}</span>` }),
        ),
      ),
    );
    frege.paint();
    ef.paint();
    chart.paint();
  }

  segmented(
    $("#sym-n"),
    SUITE_B_SIZES.map((n) => ({ value: n, label: String(n) })),
    N,
    (v) => {
      N = v;
      render();
    },
  );
  render();

  // ---- checks
  const log = ledger.open("symmetry", "Name what repeats");
  const all = SUITE_B_SIZES.map((n) => rows.get(n));
  log.check(
    "Six statements proved both ways, each compared with the expanded polynomial, at seven sizes",
    all.every((r) => r.deltaK > 0),
    "84 polynomial equalities",
  );
  log.attempt("The four definitions are unchanged by every swap of neighbouring variables", () => {
    let swaps = 0;
    for (const r of all)
      for (const [, id] of r.ef.defs)
        for (let i = 0; i + 1 < r.N; i++) {
          swaps++;
          if (!pEq(r.ef.vals[id], pSwap(r.ef.vals[id], i, i + 1))) return [false, "changed at N = " + r.N];
        }
    return [true, `${swaps} swaps, which generate every shuffle`];
  });
  log.check("At <var>N</var> = 10: 10,241 steps become 64", rows.get(10).ratio.toString() === "10241/64", "ratio 10241/64");
  log.check("At <var>N</var> = 12: 17,054 steps become 72", rows.get(12).ratio.toString() === "8527/36", "ratio 8527/36");
  log.check(
    "The saving grows with every size tested",
    all.every((r, i) => i === 0 || r.ratio.gt(all[i - 1].ratio)),
    all.map((r) => r.ratio.toNumber().toFixed(1)).join(" < "),
  );
  log.attempt("Twenty lopsided definition sets at <var>N</var> = 8 save nothing", () => {
    const nul = randomNullDefinitions(8, rows.get(8).fregeNodes);
    return [nul.allNegative && nul.trials.length === 20 && nul.trials.every((t) => t.deltaK === -59), "20 of 20 at −59 steps"];
  });
  log.attempt("Good definitions on lopsided statements at <var>N</var> = 8 save nothing", () => {
    const a = asymmetricTargetControl(8);
    return [a.broken && a.deltaK === -44, `−${-a.deltaK} steps`];
  });
  log.done();
}
