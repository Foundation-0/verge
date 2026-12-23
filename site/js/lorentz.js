// A charged particle in a constant field, stepped exactly.
// Follows verge_phys_v2/relativistic.md and lorentz.py.
//
// The state is a four-velocity u = (time, x, y, z) with −u₀² + u₁² + u₂² + u₃² = −1.
// The field is a 4×4 matrix F, and the motion is du/dτ = F·u.

import { Q, q, ZERO, ONE, matVec, matMul, matEq, solve, identity, matrix } from "./exact.js";

export const ETA = [-1, 1, 1, 1];

// uᵀ η v with η = diag(−1, 1, 1, 1)
export function metric(u, v) {
  let acc = ZERO;
  for (let i = 0; i < 4; i++) acc = acc.add(u[i].mul(v[i]).mul(ETA[i]));
  return acc;
}

// The benchmark field: E = (0, −3/4, 0), B = (0, 0, −5/4).
export function benchmarkField() {
  return matrix([
    [0, 0, "-3/4", 0],
    [0, 0, "-5/4", 0],
    ["-3/4", "5/4", 0, 0],
    [0, 0, 0, 0],
  ]);
}

export const START_U = ["3/2", "1/2", 0, 1].map((x) => q(x));

export function isMetricSkew(F) {
  for (let i = 0; i < 4; i++)
    for (let j = 0; j < 4; j++) if (!F[i][j].mul(ETA[i]).add(F[j][i].mul(ETA[j])).isZero) return false;
  return true;
}

const combine = (a, s, b) => a.map((row, i) => row.map((x, j) => x.add(s.mul(b[i][j]))));

// The Cayley step: C = (I − hF/2)⁻¹ (I + hF/2).
// It answers the midpoint rule  U − u = (h/2)·F·(U + u)  exactly.
export function cayley(F, h) {
  h = Q.of(h);
  const half = h.div(2);
  const I = identity(4);
  const C = solve(combine(I, half.neg(), F), combine(I, half, F));
  if (!C) throw new Error("singular step");
  return C;
}

// Cᵀ η C = η : the step maps the mass shell to itself.
export function preservesMetric(C) {
  for (let i = 0; i < 4; i++)
    for (let j = 0; j < 4; j++) {
      let acc = ZERO;
      for (let k = 0; k < 4; k++) acc = acc.add(C[k][i].mul(C[k][j]).mul(ETA[k]));
      if (!acc.eq(i === j ? ETA[i] : 0)) return false;
    }
  return true;
}

// A boost of speed 3/5 along x, and a quarter turn in the x–y plane.
export function boost(sign) {
  const a = q(5, 4);
  const b = q(3, 4).mul(sign);
  return matrix([
    [a, b, 0, 0],
    [b, a, 0, 0],
    [0, 0, 1, 0],
    [0, 0, 0, 1],
  ]);
}
export const QUARTER_TURN = matrix([
  [1, 0, 0, 0],
  [0, 0, -1, 0],
  [0, 1, 0, 0],
  [0, 0, 0, 1],
]);

export function boostedQuarterTurn() {
  return matMul(boost(1), matMul(QUARTER_TURN, boost(-1)));
}

// Exact trajectory: velocities, positions and the mass-shell value at each step.
export function cayleyOrbit(F, h, u0, steps) {
  const C = cayley(F, h);
  h = Q.of(h);
  let u = u0;
  let x = [ZERO, ZERO, ZERO, ZERO];
  const out = [{ u, x, shell: metric(u, u) }];
  for (let i = 0; i < steps; i++) {
    const v = matVec(C, u);
    x = x.map((xi, k) => xi.add(h.div(2).mul(u[k].add(v[k]))));
    u = v;
    out.push({ u, x, shell: metric(u, u) });
  }
  return { C, orbit: out };
}

// The same motion by the classical fourth-order Runge–Kutta rule, in floats.
export function rk4Orbit(F, h, u0, steps) {
  const f = F.map((row) => row.map((x) => x.toNumber()));
  const mul = (u) => f.map((row) => row.reduce((s, x, j) => s + x * u[j], 0));
  const axpy = (u, s, v) => u.map((x, i) => x + s * v[i]);
  const shell = (u) => -u[0] * u[0] + u[1] * u[1] + u[2] * u[2] + u[3] * u[3];
  let u = u0.map((x) => x.toNumber());
  const out = [{ u, shell: shell(u) }];
  for (let i = 0; i < steps; i++) {
    const k1 = mul(u);
    const k2 = mul(axpy(u, h / 2, k1));
    const k3 = mul(axpy(u, h / 2, k2));
    const k4 = mul(axpy(u, h, k3));
    u = u.map((x, j) => x + (h / 6) * (k1[j] + 2 * k2[j] + 2 * k3[j] + k4[j]));
    out.push({ u, shell: shell(u) });
  }
  return out;
}

export { matEq, matVec, ONE };
