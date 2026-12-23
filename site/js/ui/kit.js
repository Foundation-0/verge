// Shared page helpers: DOM building, fraction typesetting, themed canvases
// and the ledger that counts every exact check.

import { Q } from "../exact.js";

export const $ = (sel, root = document) => root.querySelector(sel);
export const $$ = (sel, root = document) => [...root.querySelectorAll(sel)];

export function el(tag, attrs = {}, ...children) {
  const node = document.createElement(tag);
  for (const [k, v] of Object.entries(attrs)) {
    if (v === null || v === undefined || v === false) continue;
    if (k === "class") node.className = v;
    else if (k === "html") node.innerHTML = v;
    else if (k.startsWith("on")) node.addEventListener(k.slice(2), v);
    else node.setAttribute(k, v === true ? "" : v);
  }
  for (const c of children.flat()) {
    if (c === null || c === undefined || c === false) continue;
    node.append(c.nodeType ? c : document.createTextNode(String(c)));
  }
  return node;
}

const esc = (s) => String(s).replace(/&/g, "&amp;").replace(/</g, "&lt;");

// Long whole numbers are shown by their ends and their length.
export function shortDigits(s, keep = 9) {
  s = String(s);
  const neg = s.startsWith("-");
  const body = neg ? s.slice(1) : s;
  const sign = neg ? "−" : "";
  if (body.length <= 2 * keep + 3) return sign + body;
  return `${sign}${body.slice(0, keep)}…${body.slice(-keep)}<span class="digits"> (${body.length} digits)</span>`;
}

// A fraction as stacked numerator and denominator. Accepts Q, "p/q" or text.
export function fracHTML(x, keep = 9) {
  let n;
  let d;
  if (x instanceof Q) {
    n = x.n.toString();
    d = x.d === 1n ? null : x.d.toString();
  } else {
    const s = String(x);
    const i = s.indexOf("/");
    n = i < 0 ? s : s.slice(0, i);
    d = i < 0 ? null : s.slice(i + 1);
  }
  const neg = n.startsWith("-");
  if (neg) n = n.slice(1);
  const sign = neg ? "−" : "";
  if (d === null) return sign + (/^\d+$/.test(n) ? shortDigits(n, keep) : esc(n));
  const fmt = (t) => (/^\d+$/.test(t) ? shortDigits(t, keep) : esc(t));
  return `${sign}<span class="frac"><span class="num">${fmt(n)}</span><span class="den">${fmt(d)}</span></span>`;
}

// Plain one-line text for a fraction, used inside monospace readouts.
export function fracText(x, keep = 9) {
  const s = String(x).replace(/^-/, "−");
  const i = s.indexOf("/");
  if (i < 0) return shortDigits(s, keep);
  return shortDigits(s.slice(0, i), keep) + "/" + shortDigits(s.slice(i + 1), keep);
}

export function vecText(v, keep = 6) {
  return "(" + v.map((x) => fracText(x, keep)).join(", ") + ")";
}

export function decimal(x, digits = 4) {
  const n = x instanceof Q ? x.toNumber() : x;
  return n.toFixed(digits).replace("-", "−");
}

// Turn every <span class="q">9/2</span> written in the HTML into a stacked fraction.
export function upgradeFractions(root = document) {
  for (const node of $$(".q", root)) {
    if (node.dataset.done) continue;
    node.dataset.done = "1";
    node.innerHTML = fracHTML(node.textContent.trim());
  }
}

// ------------------------------------------------------------------ theme

let palette = null;
export function colors() {
  if (palette) return palette;
  const cs = getComputedStyle(document.documentElement);
  const get = (name) => cs.getPropertyValue(name).trim();
  palette = {
    bg: get("--bg"),
    surface: get("--surface"),
    ink: get("--ink"),
    ink2: get("--ink-2"),
    line: get("--line"),
    proof: get("--proof"),
    proofSoft: get("--proof-soft"),
    refute: get("--refute"),
    refuteSoft: get("--refute-soft"),
    mono: get("--mono"),
    body: get("--body"),
    display: get("--display"),
  };
  return palette;
}

export function rgb(hex) {
  const h = hex.replace("#", "");
  const full = h.length === 3 ? [...h].map((c) => c + c).join("") : h;
  return [0, 2, 4].map((i) => parseInt(full.slice(i, i + 2), 16));
}

const painters = new Set();
function repaintAll() {
  palette = null;
  for (const p of painters) p();
}
new MutationObserver(repaintAll).observe(document.documentElement, { attributes: true, attributeFilter: ["data-theme"] });
matchMedia("(prefers-color-scheme: dark)").addEventListener("change", repaintAll);
if (document.fonts && document.fonts.ready) document.fonts.ready.then(repaintAll);

// A canvas that keeps its own sharpness and redraws on resize or theme change.
// draw(ctx, width, height, palette) works in CSS pixels.
export function stage(canvas, draw) {
  const aspect = canvas.height / canvas.width;
  const ctx = canvas.getContext("2d");
  let w = 0;
  let h = 0;
  const paint = () => {
    const cssW = Math.max(120, Math.round(canvas.clientWidth || canvas.width));
    const cssH = Math.round(cssW * aspect);
    const dpr = Math.min(window.devicePixelRatio || 1, 2);
    if (canvas.width !== cssW * dpr || canvas.height !== cssH * dpr) {
      canvas.width = cssW * dpr;
      canvas.height = cssH * dpr;
    }
    w = cssW;
    h = cssH;
    ctx.setTransform(dpr, 0, 0, dpr, 0, 0);
    ctx.clearRect(0, 0, w, h);
    draw(ctx, w, h, colors(), dpr);
  };
  painters.add(paint);
  if (typeof ResizeObserver !== "undefined") {
    let last = 0;
    new ResizeObserver(() => {
      const now = canvas.clientWidth;
      if (now && now !== last) {
        last = now;
        paint();
      }
    }).observe(canvas);
  }
  paint();
  return { paint, ctx, get width() { return w; }, get height() { return h; } };
}

// Axes for simple charts. Returns functions mapping data to pixels.
export function axes(ctx, w, h, c, { x0, x1, y0, y1, pad = [14, 14, 30, 46], xTicks = [], yTicks = [], xLabel, yLabel, xFmt, yFmt }) {
  const [pt, pr, pb, pl] = pad;
  const X = (x) => pl + ((x - x0) / (x1 - x0)) * (w - pl - pr);
  const Y = (y) => h - pb - ((y - y0) / (y1 - y0)) * (h - pt - pb);
  ctx.font = `11px ${c.mono}`;
  ctx.lineWidth = 1;
  ctx.strokeStyle = c.line;
  ctx.fillStyle = c.ink2;
  ctx.textBaseline = "top";
  ctx.textAlign = "center";
  for (const t of xTicks) {
    ctx.beginPath();
    ctx.moveTo(Math.round(X(t)) + 0.5, pt);
    ctx.lineTo(Math.round(X(t)) + 0.5, h - pb);
    ctx.stroke();
    ctx.fillText(xFmt ? xFmt(t) : String(t), X(t), h - pb + 6);
  }
  ctx.textAlign = "right";
  ctx.textBaseline = "middle";
  for (const t of yTicks) {
    ctx.beginPath();
    ctx.moveTo(pl, Math.round(Y(t)) + 0.5);
    ctx.lineTo(w - pr, Math.round(Y(t)) + 0.5);
    ctx.stroke();
    ctx.fillText(yFmt ? yFmt(t) : String(t), pl - 6, Y(t));
  }
  ctx.fillStyle = c.ink2;
  if (xLabel) {
    ctx.textAlign = "right";
    ctx.textBaseline = "bottom";
    ctx.fillText(xLabel, w - pr, h - 2);
  }
  if (yLabel) {
    ctx.textAlign = "left";
    ctx.textBaseline = "top";
    ctx.fillText(yLabel, 2, 0);
  }
  return { X, Y, left: pl, right: w - pr, top: pt, bottom: h - pb };
}

// Segmented buttons. Returns { value, set }.
export function segmented(host, options, initial, onChange) {
  let value = initial;
  const buttons = options.map((o) => {
    const b = el("button", { type: "button", "aria-pressed": String(o.value === value), html: o.label });
    b.addEventListener("click", () => api.set(o.value));
    host.append(b);
    return [o.value, b];
  });
  const api = {
    get value() {
      return value;
    },
    set(v, quiet) {
      value = v;
      for (const [val, b] of buttons) b.setAttribute("aria-pressed", String(val === v));
      if (!quiet) onChange(v);
    },
  };
  return api;
}

export function readout(host, rows) {
  host.replaceChildren(...rows.filter(Boolean).map(([k, v]) => el("p", { html: `<span class="k">${k}</span> <span class="v">${v}</span>` })));
}

export function pill(state, text) {
  return `<span class="pill" data-state="${state}">${text}</span>`;
}

export const nextFrame = () => new Promise((r) => requestAnimationFrame(() => r()));
export const reducedMotion = () => matchMedia("(prefers-reduced-motion: reduce)").matches;

// Smallest eigenvalue of a small symmetric matrix of floats (Jacobi sweeps).
// For drawing curves only.
export function minEigen(M) {
  const n = M.length;
  const a = M.map((r) => r.slice());
  for (let sweep = 0; sweep < 30; sweep++) {
    let off = 0;
    for (let i = 0; i < n; i++) for (let j = i + 1; j < n; j++) off += a[i][j] * a[i][j];
    if (off < 1e-22) break;
    for (let p = 0; p < n; p++) {
      for (let r = p + 1; r < n; r++) {
        if (Math.abs(a[p][r]) < 1e-300) continue;
        const theta = (a[r][r] - a[p][p]) / (2 * a[p][r]);
        const t = Math.sign(theta || 1) / (Math.abs(theta) + Math.sqrt(theta * theta + 1));
        const cs = 1 / Math.sqrt(t * t + 1);
        const sn = t * cs;
        for (let k = 0; k < n; k++) {
          const akp = a[k][p];
          const akr = a[k][r];
          a[k][p] = cs * akp - sn * akr;
          a[k][r] = sn * akp + cs * akr;
        }
        for (let k = 0; k < n; k++) {
          const apk = a[p][k];
          const ark = a[r][k];
          a[p][k] = cs * apk - sn * ark;
          a[r][k] = sn * apk + cs * ark;
        }
      }
    }
  }
  let m = Infinity;
  for (let i = 0; i < n; i++) m = Math.min(m, a[i][i]);
  return m;
}

// ----------------------------------------------------------------- ledger

const stations = new Map();
const order = [];
let total = 0;
let failed = 0;
const listeners = new Set();

export const ledger = {
  // Start a station's list of checks. `title` appears on the receipt.
  open(id, title) {
    const host = $(`[data-checks="${id}"]`);
    const src = host?.dataset.src || "";
    const list = el("ul");
    if (host) {
      host.replaceChildren(
        el("div", { class: "checks-head" }, el("h3", {}, "Checked on this device"), src ? el("span", { class: "checks-src" }, src) : null),
        list,
      );
    }
    const rec = { id, title, src, n: 0, pass: 0, list };
    stations.set(id, rec);
    order.push(rec);
    const api = {
      // label: what was checked. ok: boolean. value: the exact result, as HTML.
      check(label, ok, value = "") {
        rec.n++;
        total++;
        if (ok) rec.pass++;
        else failed++;
        list.append(el("li", { "data-ok": String(!!ok) }, el("span", { html: label }), el("span", { class: "val", html: value })));
        return ok;
      },
      // Run a check that might throw, and record a failure if it does.
      attempt(label, fn) {
        try {
          const out = fn();
          const ok = Array.isArray(out) ? out[0] : out;
          return api.check(label, !!ok, Array.isArray(out) ? out[1] : "");
        } catch (err) {
          return api.check(label, false, esc(err.message));
        }
      },
      done() {
        for (const fn of listeners) fn();
      },
    };
    return api;
  },
  get stations() {
    return order;
  },
  get total() {
    return total;
  },
  get failed() {
    return failed;
  },
  onChange(fn) {
    listeners.add(fn);
  },
};
