// Station 9: counter machines. Watching longer proves nothing, rounding can
// flip the answer, and a finite check on arithmetic progressions can prove
// that a machine runs forever.

import { step, horizonMachines, horizonExperiment, modularMachine, MODULAR_RAYS, checkRayCover, precisionProbes } from "../stacks.js";
import { $, el, stage, axes, segmented, readout, shortDigits, pill, ledger } from "./kit.js";

const HORIZONS = [16, 256, 4096, 65536];
const config = ([c, n]) => (c === 0 ? "halted" : `control ${c}, n = ${n.toLocaleString("en")}`);

export function init() {
  // ------------------------------------------------------------ horizons
  let h = 256;
  const experiments = new Map(HORIZONS.map((x) => [x, horizonExperiment(x)]));

  const timeline = stage($("#horizon-canvas"), (ctx, w, hh, c) => {
    const ax = axes(ctx, w, hh, c, {
      x0: 0,
      x1: 2.12 * h,
      y0: 0,
      y1: 2.15 * h,
      xTicks: [0, h, 2 * h],
      yTicks: [0, h, 2 * h],
      xFmt: (v) => v.toLocaleString("en"),
      yFmt: (v) => v.toLocaleString("en"),
      xLabel: "moves",
      yLabel: "n",
      pad: [14, 14, 30, 58],
    });
    const line = (pts, dash, width) => {
      ctx.setLineDash(dash);
      ctx.beginPath();
      pts.forEach(([x, y], i) => (i ? ctx.lineTo(ax.X(x), ax.Y(y)) : ctx.moveTo(ax.X(x), ax.Y(y))));
      ctx.strokeStyle = c.ink;
      ctx.lineWidth = width;
      ctx.stroke();
      ctx.setLineDash([]);
    };
    // where the observer stops watching
    ctx.globalAlpha = 0.4;
    ctx.fillStyle = c.line;
    ctx.fillRect(ax.left, ax.top, ax.X(h) - ax.left, ax.bottom - ax.top);
    ctx.globalAlpha = 1;
    ctx.strokeStyle = c.ink;
    ctx.lineWidth = 1;
    ctx.beginPath();
    ctx.moveTo(Math.round(ax.X(h)) + 0.5, ax.top);
    ctx.lineTo(Math.round(ax.X(h)) + 0.5, ax.bottom);
    ctx.stroke();
    // the shared run, then three fates
    line([[0, h], [h, 0]], [], 3);
    line([[h, 0], [h + 1, h], [2 * h + 1, 0]], [2, 3], 1.5); // refill and repeat
    line([[h, 0], [h + 1, 1], [2 * h, 2 * h - 1]], [7, 4], 1.5); // the odd loop climbs by 2
    ctx.fillStyle = c.ink;
    ctx.fillRect(ax.X(h) - 5, ax.Y(0) - 5, 10, 10); // the one that halts
    ctx.font = `12px ${c.body}`;
    ctx.fillStyle = c.ink;
    ctx.textBaseline = "middle";
    ctx.textAlign = "left";
    ctx.fillText("all three machines, identical", ax.X(h * 0.08) + 4, ax.Y(h * 0.92) - 14);
    ctx.textAlign = "right";
    ctx.fillText("one halts", ax.X(h) - 10, ax.Y(0) - 26);
    ctx.fillText("one refills and repeats", ax.X(2.05 * h), ax.Y(0.1 * h) - 30);
    ctx.fillText("one climbs forever", ax.X(1.7 * h) - 8, ax.Y(1.5 * h) - 12);
    ctx.fillStyle = c.ink2;
    ctx.textAlign = "right";
    ctx.textBaseline = "top";
    ctx.fillText("you stop watching here", ax.X(h) - 6, ax.top + 2);
  });

  function renderHorizon() {
    const ex = experiments.get(h);
    readout($("#horizon-readout"), [
      ["Moves on which the three machines are indistinguishable", ex.agreed.toLocaleString("en")],
      ["All three then stand at", config(ex.atBoundary)],
      ["Move " + (h + 1).toLocaleString("en"), ex.next.map((p, i) => `${["first", "second", "third"][i]}: ${config(p)}`).join(" · ")],
    ]);
    timeline.paint();
  }
  segmented(
    $("#horizon-h"),
    HORIZONS.map((x) => ({ value: x, label: x.toLocaleString("en") })),
    h,
    (v) => {
      h = v;
      renderHorizon();
    },
  );
  renderHorizon();

  // ------------------------------------------------------------ precision
  const probes = precisionProbes();
  const fate = (next) => (next[0] === 0 ? pill("refuted", "HALTS") : pill("certified", "KEEPS RUNNING"));
  $("#precision-cards").replaceChildren(
    ...probes.map((p) => {
      const row = (k, v) => el("div", { class: "row" }, el("span", {}, k), el("span", { class: "mono", html: v }));
      return el(
        "div",
        { class: "card" },
        el("h3", {}, p.title),
        row("Move 1", `n = ${p.expr}`),
        row("Move 2", `continue only if n leaves remainder ${p.r} on division by ${p.d}`),
        row("Exact", `${shortDigits(p.exact[1].toString(), 20)} · remainder ${p.exactResidue}<br>${fate(p.exactNext)}`),
        row("Rounded", `${shortDigits(p.lost[1].toString(), 20)} · remainder ${p.lostResidue}<br>${fate(p.lostNext)}`),
        el("p", { class: "fine" }, p.why),
      );
    }),
  );

  // ------------------------------------------------------ a proof of forever
  const program = modularMachine();
  const cover = checkRayCover(program, [1, 2n], MODULAR_RAYS);
  const orbitFrom = (n, count) => {
    const out = [];
    let cfg = [1, n];
    while (out.length < count && cfg[0] !== 0) {
      if (cfg[0] === 1) out.push(cfg[1]);
      cfg = step(program, cfg);
    }
    return { values: out, halted: cfg[0] === 0 };
  };
  const startN = () => 3n * BigInt($("#machine-start").value) + 2n;

  const orbitView = stage($("#machine-canvas"), (ctx, w, hh, c) => {
    const count = Math.max(6, Math.floor((w - 70) / 36));
    const { values } = orbitFrom(startN(), count);
    const nums = values.map(Number);
    const top = Math.max(...nums) * 1.15 + 1;
    const ax = axes(ctx, w, hh, c, { x0: -0.5, x1: count - 0.5, y0: 0, y1: top, yTicks: [0, Math.round(top / 2), Math.round(top)], yLabel: "n", pad: [16, 10, 46, 46] });
    ctx.beginPath();
    nums.forEach((v, i) => (i ? ctx.lineTo(ax.X(i), ax.Y(v)) : ctx.moveTo(ax.X(i), ax.Y(v))));
    ctx.strokeStyle = c.ink2;
    ctx.lineWidth = 1;
    ctx.stroke();
    ctx.font = `11px ${c.mono}`;
    ctx.textAlign = "center";
    nums.forEach((v, i) => {
      ctx.beginPath();
      ctx.arc(ax.X(i), ax.Y(v), 4.5, 0, 2 * Math.PI);
      ctx.fillStyle = c.proof;
      ctx.fill();
      ctx.fillStyle = c.ink;
      ctx.textBaseline = "top";
      ctx.fillText(String(v), ax.X(i), ax.bottom + 6);
      ctx.fillStyle = c.proof;
      ctx.fillText(String(v % 3), ax.X(i), ax.bottom + 22);
    });
    ctx.fillStyle = c.ink2;
    ctx.textAlign = "right";
    ctx.textBaseline = "top";
    ctx.fillText("n", ax.left - 8, ax.bottom + 6);
    ctx.fillText("n mod 3", ax.left - 8, ax.bottom + 22);
  });

  function renderMachine() {
    $("#machine-start-out").textContent = startN().toString();
    orbitView.paint();
  }
  $("#machine-start").addEventListener("input", renderMachine);
  renderMachine();

  const body = $("#machine-proof tbody");
  for (const ob of cover.obligations) {
    const src = MODULAR_RAYS[ob.ray];
    const d = BigInt(program[src.state - 1].rules.length);
    const r = program[src.state - 1].rules[Number(ob.residue)];
    const gap = src.stride * ob.dk;
    const seq = (a, s) => `${a}, ${a + s}, ${a + 2n * s}, …`;
    const ruleText = r.dst === 0 ? "halt" : `n → (${r.a === 1n ? "" : r.a}n${r.b ? " + " + r.b : ""})/${d}, to control ${r.dst}`;
    const yes = (ok) => el("td", { class: ok ? "ok" : "no" }, ok ? "yes" : "no");
    body.append(
      el(
        "tr",
        {},
        el("td", {}, `control ${src.state}`),
        el("td", {}, seq(ob.n0, gap)),
        el("td", {}, ruleText),
        el("td", {}, ob.dst === 0 ? "halted" : seq(ob.base, ob.stride)),
        yes(ob.dst !== 0 && ob.base % 3n === 2n),
        yes(ob.dst !== 0 && ob.stride % 3n === 0n),
      ),
    );
  }

  // ---- checks
  const log = ledger.open("machines", "Running longer is not a proof");
  log.check(
    "For each horizon the three machines agree for exactly <var>h</var> moves, then split three ways",
    HORIZONS.every((x) => {
      const ex = experiments.get(x);
      return ex.agreed === x && ex.next[0][0] === 0 && ex.next[1][0] === 1 && ex.next[1][1] === BigInt(x) && ex.next[2][0] === 2 && ex.next[2][1] === 1n;
    }),
    HORIZONS.map((x) => x.toLocaleString("en")).join(" · "),
  );
  log.attempt("The climbing loop is proved endless: odd numbers map to odd numbers", () => {
    const res = checkRayCover(horizonMachines(16).escape, [2, 1n], [{ state: 2, base: 1n, stride: 2n }]);
    return [res.ok, `${res.obligations.length} finite checks cover every odd n`];
  });
  log.attempt("The refilling machine is back where it started after <var>h</var> + 1 moves", () => {
    const m = horizonMachines(256).cycle;
    let cfg = [1, 256n];
    for (let i = 0; i < 257; i++) cfg = step(m, cfg);
    return [cfg[0] === 1 && cfg[1] === 256n, "h = 256"];
  });
  const [f64, u64] = probes;
  log.check("This browser's floating point rounds 2 × 2⁵² + 1 to an even number", f64.lost[1] === 2n ** 53n && f64.exact[1] === 2n ** 53n + 1n, "2⁵³ + 1 → 2⁵³");
  log.check("Exact arithmetic keeps that machine running, rounded arithmetic halts it", f64.exactNext[0] !== 0 && f64.lostNext[0] === 0, "remainders 1 and 0");
  log.check("Wrapping at 2⁶⁴ flips the second machine the same way", u64.exactNext[0] !== 0 && u64.lostNext[0] === 0 && u64.lost[1] === 1n, "remainders 2 and 1");
  log.check("Five finite checks prove the set 3<var>k</var> + 2 is never left", cover.ok && cover.obligations.length === 5 && cover.startCovered, `${cover.obligations.filter((o) => o.ok).length} of ${cover.obligations.length}`);
  log.attempt("Run from 41 starting points for 2,000 moves each: no halt, remainder always 2", () => {
    let visits = 0;
    for (let k = 0n; k <= 40n; k++) {
      let cfg = [1, 3n * k + 2n];
      for (let i = 0; i < 2000; i++) {
        if (cfg[0] === 0 || cfg[1] % 3n !== 2n) return [false, `left the set from n = ${3n * k + 2n}`];
        cfg = step(program, cfg);
        visits++;
      }
    }
    return [true, `${visits.toLocaleString("en")} moves`];
  });
  log.attempt("Outside the set the guard does fire: from <var>n</var> = 4 the machine halts", () => {
    const run = orbitFrom(4n, 50);
    return [run.halted, `after visiting n = ${run.values.join(", ")}`];
  });
  log.done();
}
