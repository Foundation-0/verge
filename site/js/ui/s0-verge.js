// Station 0: the dial, the sphere of directions, and the two sides of the verge.

import { q } from "../exact.js";
import { suiteAFamilies, pencilMat, psdOrRefuteAll, quadEval, runLakatosLoop } from "../lakatos.js";
import { $, stage, rgb, fracHTML, vecText, ledger, reducedMotion } from "./kit.js";

const norm = (v) => {
  const l = Math.hypot(...v);
  return v.map((x) => x / l);
};
const cross = (a, b) => [a[1] * b[2] - a[2] * b[1], a[2] * b[0] - a[0] * b[2], a[0] * b[1] - a[1] * b[0]];
const mix = (a, b, t) => a + (b - a) * t;

export function init() {
  const fam = suiteAFamilies()[0];
  const A = fam.A.map((r) => r.map((x) => x.toNumber()));
  const C = fam.C.map((r) => r.map((x) => x.toNumber()));
  const slider = $("#hero-alpha");
  const canvas = $("#hero-sphere");
  const ray = [2, 5, 4];
  const rayDir = norm(ray);
  let alpha = q(slider.value, 20);
  let found = null; // the refuter's own counterexample at this α

  // View basis in world coordinates: right, up, forward (towards the viewer).
  let fwd = rayDir.slice();
  let right = norm(cross([0, 0, 1], fwd));
  let up = cross(fwd, right);
  const turn = (yaw, pitch) => {
    let f = right.map((x, i) => Math.sin(yaw) * x + Math.cos(yaw) * fwd[i]);
    const u = up.map((x, i) => Math.cos(pitch) * x - Math.sin(pitch) * f[i]);
    f = up.map((x, i) => Math.sin(pitch) * x + Math.cos(pitch) * f[i]);
    fwd = norm(f);
    right = norm(cross(u, fwd));
    up = cross(fwd, right);
  };
  turn(-0.42, 0.3);

  const view = stage(canvas, (ctx, w, h, c, dpr) => {
    const W = canvas.width;
    const H = canvas.height;
    const R = Math.min(w, h) * 0.455;
    const cx = w / 2;
    const cy = h / 2;
    const a = alpha.toNumber();
    const M = A.map((row, i) => row.map((x, j) => a * x + C[i][j]));
    const surf = rgb(c.surface);
    const ink = rgb(c.ink);
    const red = rgb(c.refute);
    const img = ctx.createImageData(W, H);
    const data = img.data;
    const px = 1.4 / (R * dpr);
    for (let j = 0; j < H; j++) {
      const Y = -(j / dpr - cy) / R;
      for (let i = 0; i < W; i++) {
        const X = (i / dpr - cx) / R;
        const r2 = X * X + Y * Y;
        if (r2 > 1.02) continue;
        const Z = Math.sqrt(Math.max(0, 1 - r2));
        const v0 = X * right[0] + Y * up[0] + Z * fwd[0];
        const v1 = X * right[1] + Y * up[1] + Z * fwd[1];
        const v2 = X * right[2] + Y * up[2] + Z * fwd[2];
        const m0 = M[0][0] * v0 + M[0][1] * v1 + M[0][2] * v2;
        const m1 = M[1][0] * v0 + M[1][1] * v1 + M[1][2] * v2;
        const m2 = M[2][0] * v0 + M[2][1] * v1 + M[2][2] * v2;
        const val = v0 * m0 + v1 * m1 + v2 * m2;
        const grad = 2 * Math.hypot(m0, m1, m2) + 1e-9;
        const neg = Math.min(1, Math.max(0, 0.5 - val / (grad * px)));
        const limb = 1 - Z;
        // the three coordinate planes, as great circles
        const plane = Math.min(Math.abs(v0), Math.abs(v1), Math.abs(v2));
        const grid = Math.max(0, 1 - plane / (1.6 * px)) * 0.3;
        const shade = 0.04 + 0.16 * limb + grid;
        const edge = Math.min(1, Math.max(0, (1 - Math.sqrt(r2)) * R * dpr + 0.5));
        const o = 4 * (j * W + i);
        for (let k = 0; k < 3; k++) {
          const base = mix(surf[k], ink[k], shade);
          const hot = mix(red[k], ink[k], 0.3 * limb);
          data[o + k] = mix(base, hot, neg);
        }
        data[o + 3] = 255 * edge;
      }
    }
    ctx.putImageData(img, 0, 0);

    const project = (v) => {
      const x = v[0] * right[0] + v[1] * right[1] + v[2] * right[2];
      const y = v[0] * up[0] + v[1] * up[1] + v[2] * up[2];
      const z = v[0] * fwd[0] + v[1] * fwd[1] + v[2] * fwd[2];
      return [cx + x * R, cy - y * R, z];
    };
    ctx.lineWidth = 1;
    ctx.strokeStyle = c.ink;
    ctx.beginPath();
    ctx.arc(cx, cy, R, 0, 2 * Math.PI);
    ctx.stroke();

    // axis labels where the positive axes pierce the sphere
    ctx.font = `italic 15px ${c.display}`;
    ctx.fillStyle = c.ink2;
    ctx.textAlign = "center";
    ctx.textBaseline = "middle";
    ["x", "y", "z"].forEach((name, k) => {
      const axis = [0, 0, 0];
      axis[k] = 1;
      const [sx, sy, sz] = project(axis);
      if (sz > 0.05) ctx.fillText(name, sx, sy);
    });

    // the canonical counterexample direction and its opposite
    for (const sgn of [1, -1]) {
      const [sx, sy, sz] = project(rayDir.map((x) => sgn * x));
      if (sz <= 0.02) continue;
      ctx.strokeStyle = c.ink;
      ctx.lineWidth = 1.5;
      ctx.beginPath();
      ctx.arc(sx, sy, 7, 0, 2 * Math.PI);
      ctx.stroke();
      ctx.beginPath();
      ctx.arc(sx, sy, 1.5, 0, 2 * Math.PI);
      ctx.fillStyle = c.ink;
      ctx.fill();
      ctx.font = `12px ${c.mono}`;
      ctx.textAlign = sx > cx + R * 0.45 ? "right" : "left";
      ctx.textBaseline = "bottom";
      const label = sgn > 0 ? "(2, 5, 4)" : "(−2, −5, −4)";
      ctx.fillText(label, sx + (ctx.textAlign === "right" ? -11 : 11), sy - 7);
    }
    // the direction the refuter itself found at this α
    if (found) {
      const dir = norm(found.map((x) => x.toNumber()));
      for (const sgn of [1, -1]) {
        const [sx, sy, sz] = project(dir.map((x) => sgn * x));
        if (sz <= 0.02) continue;
        ctx.fillStyle = c.surface;
        ctx.strokeStyle = c.ink;
        ctx.lineWidth = 1;
        ctx.beginPath();
        ctx.rect(sx - 3, sy - 3, 6, 6);
        ctx.fill();
        ctx.stroke();
      }
    }
  });

  // drag to rotate
  let drag = null;
  canvas.addEventListener("pointerdown", (e) => {
    drag = [e.clientX, e.clientY];
    canvas.setPointerCapture(e.pointerId);
  });
  canvas.addEventListener("pointermove", (e) => {
    if (!drag) return;
    turn(-(e.clientX - drag[0]) * 0.011, (e.clientY - drag[1]) * 0.011);
    drag = [e.clientX, e.clientY];
    view.paint();
  });
  const release = () => (drag = null);
  canvas.addEventListener("pointerup", release);
  canvas.addEventListener("pointercancel", release);

  const nine = q(9);
  function update() {
    alpha = q(slider.value, 20);
    const M = pencilMat(fam.A, fam.C, alpha);
    const res = psdOrRefuteAll(M);
    const atRay = quadEval(M, fam.ray);
    const c0 = alpha.mul(2).sub(nine);
    const certified = res.status === "CERTIFIED";
    found = certified ? null : res.witnesses[0];

    $("#hero-alpha-out").innerHTML = fracHTML(alpha);
    const verdict = $("#hero-verdict");
    verdict.dataset.state = certified ? "certified" : "refuted";
    verdict.textContent = certified ? "CERTIFIED" : "REFUTED";

    $("#hero-refute").dataset.live = String(!certified);
    $("#hero-proof").dataset.live = String(certified);
    $("#hero-refute-val").innerHTML = `4<var>α</var> − 18 = ${fracHTML(atRay)}`;
    $("#hero-refute-note").innerHTML = certified
      ? "Not below zero. This point no longer refutes, and the proof says no point can."
      : `Below zero, so the claim is false here. The refuter's own find at this <var>α</var> is ${vecText(found)}, value ${fracHTML(quadEval(M, found))}, drawn as a small square.`;
    $("#hero-proof-coef").innerHTML = c0.isInt ? `(${fracHTML(c0)})` : fracHTML(c0);
    $("#hero-proof-coef").hidden = false;
    $("#hero-proof-note").innerHTML = certified
      ? `2<var>α</var> − 9 = ${fracHTML(c0)}, which is not negative. Three squares with non-negative weights: proved.`
      : `Needs 2<var>α</var> − 9 ≥ 0. It is ${fracHTML(c0)}, so there is no proof yet.`;
    view.paint();
  }
  slider.addEventListener("input", update);

  $("#hero-snap").addEventListener("click", () => {
    slider.value = 90;
    update();
  });

  let running = false;
  $("#hero-run").addEventListener("click", () => {
    if (running) return;
    const out = runLakatosLoop(fam.A, fam.C, 0, "multimode_rref");
    const target = Number(out.alphaStar.mul(20).n);
    if (reducedMotion()) {
      slider.value = target;
      update();
      return;
    }
    running = true;
    slider.value = 0;
    update();
    const t0 = performance.now() + 500;
    const tick = (now) => {
      const t = Math.min(1, Math.max(0, (now - t0) / 1300));
      const eased = t * t * (3 - 2 * t);
      slider.value = Math.round(eased * target);
      update();
      if (t < 1) requestAnimationFrame(tick);
      else running = false;
    };
    requestAnimationFrame(tick);
  });

  update();

  // ---- checks
  const log = ledger.open("verge", "The verge");
  log.attempt("Started at <var>α</var> = 0, the loop lands on the threshold in one round", () => {
    const out = runLakatosLoop(fam.A, fam.C, 0, "multimode_rref");
    return [out.converged && out.alphaStar.eq(q(9, 2)) && out.tighteningSteps === 1, "α* = " + out.alphaStar];
  });
  log.attempt("The point (2, 5, 4) gives exactly 4<var>α</var> − 18 at every dial position", () => {
    let ok = true;
    for (let n = 0; n <= 120; n++) {
      const a = q(n, 20);
      if (!quadEval(pencilMat(fam.A, fam.C, a), fam.ray).eq(a.mul(4).sub(18))) ok = false;
    }
    return [ok, "121 of 121 positions"];
  });
  log.attempt("Refuted at every position below 9/2 and certified from 9/2 up", () => {
    let below = 0;
    let above = 0;
    let ok = true;
    for (let n = 0; n <= 120; n++) {
      const st = psdOrRefuteAll(pencilMat(fam.A, fam.C, q(n, 20))).status;
      if (n < 90) {
        below++;
        if (st !== "REFUTED") ok = false;
      } else {
        above++;
        if (st !== "CERTIFIED") ok = false;
      }
    }
    return [ok, `${below} refuted · ${above} certified`];
  });
  log.done();
}
