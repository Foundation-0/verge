// Stability of prestressed periodic frames, in exact arithmetic.
//
// This file is written from the definitions in docs/STABILITY.md, docs/TORUS.md
// and docs/GRAM.md, without following the repo's code line by line. Agreement
// with the repo's numbers is therefore an independent check.

import { Q, q, ZERO, ONE, gcd, lcm, quadEval, primitiveIntVec } from "./exact.js";

// Count the positive, zero and negative directions of a symmetric matrix by
// completing squares. `basis` rows track the change of coordinates, so a
// negative pivot hands back an explicit vector with vᵀMv < 0.
export function inertia(M) {
  const n = M.length;
  const R = M.map((row) => row.slice());
  const B = Array.from({ length: n }, (_, i) => Array.from({ length: n }, (_, j) => (i === j ? ONE : ZERO)));
  const live = Array.from({ length: n }, (_, i) => i);
  let pos = 0;
  let neg = 0;
  let witness = null;

  const combine = (i, p, f) => {
    // row/column i += f · row/column p, and the same on the basis
    for (const j of live) R[i][j] = R[i][j].add(f.mul(R[p][j]));
    for (const j of live) R[j][i] = R[j][i].add(f.mul(R[j][p]));
    for (let j = 0; j < n; j++) if (!B[p][j].isZero) B[i][j] = B[i][j].add(f.mul(B[p][j]));
  };

  while (live.length) {
    let p = live.find((i) => !R[i][i].isZero);
    if (p === undefined) {
      // Every diagonal entry is zero. Mix two coordinates to make one nonzero.
      let pair = null;
      for (const i of live) {
        const j = live.find((c) => c !== i && !R[i][c].isZero);
        if (j !== undefined) {
          pair = [i, j];
          break;
        }
      }
      if (!pair) break; // what is left is identically zero
      combine(pair[0], pair[1], ONE);
      p = pair[0];
    }
    const d = R[p][p];
    if (d.sign > 0) pos++;
    else {
      neg++;
      if (!witness) witness = primitiveIntVec(B[p]);
    }
    live.splice(live.indexOf(p), 1);
    // Subtract the square just completed from everything that remains.
    for (const i of live) {
      if (R[i][p].isZero) continue;
      const f = R[i][p].div(d).neg();
      for (const j of live) if (!R[p][j].isZero) R[i][j] = R[i][j].add(f.mul(R[p][j]));
      for (let j = 0; j < n; j++) if (!B[p][j].isZero) B[i][j] = B[i][j].add(f.mul(B[p][j]));
    }
  }
  const zero = live.length;
  const energy = witness ? quadEval(M, witness) : null;
  if (witness && energy.sign >= 0) throw new Error("negative direction failed replay");
  return { pos, zero, neg, witness, energy, kernel: live.map((i) => B[i]) };
}

// The same count for larger matrices, without the negative direction.
// Each row is cleared to whole numbers and may be rescaled by any positive
// factor: that changes no sign on the diagonal, and whole numbers stay small
// once common factors are divided out.
export function inertiaCounts(M) {
  const n = M.length;
  const rows = new Map();
  M.forEach((row, i) => {
    let den = 1n;
    for (const x of row) den = lcm(den, x.d);
    const r = new Map();
    row.forEach((x, j) => {
      if (!x.isZero) r.set(j, (x.n * den) / x.d);
    });
    rows.set(i, r);
  });
  // row ← (positive multiple of) row − (row[j] / pivot[j]) · pivot
  const clear = (row, pivot, j) => {
    let a = pivot.get(j);
    let b = row.get(j);
    const g = gcd(a, b) * (a > 0n ? 1n : -1n);
    a /= g;
    b /= g;
    if (a !== 1n) for (const [k, x] of row) row.set(k, x * a);
    for (const [k, x] of pivot) {
      const v = (row.get(k) || 0n) - b * x;
      if (v === 0n) row.delete(k);
      else row.set(k, v);
    }
    let common = 0n;
    for (const x of row.values()) {
      common = gcd(common, x);
      if (common === 1n) break;
    }
    if (common > 1n) for (const [k, x] of row) row.set(k, x / common);
  };
  let pos = 0;
  let neg = 0;
  while (rows.size) {
    let p = -1;
    let best = Infinity;
    for (const [i, r] of rows)
      if (r.has(i) && r.size < best) {
        p = i;
        best = r.size;
      }
    if (p >= 0) {
      const pivot = rows.get(p);
      rows.delete(p);
      if (pivot.get(p) > 0n) pos++;
      else neg++;
      for (const k of pivot.keys()) if (k !== p) clear(rows.get(k), pivot, p);
      continue;
    }
    // No diagonal entry left. A pair [[0, b], [b, 0]] has one direction of each sign.
    let i = -1;
    for (const [k, r] of rows)
      if (r.size) {
        i = k;
        break;
      }
    if (i < 0) break;
    const left = rows.get(i);
    const j = left.keys().next().value;
    const right = rows.get(j);
    rows.delete(i);
    rows.delete(j);
    pos++;
    neg++;
    for (const k of new Set([...left.keys(), ...right.keys()])) {
      if (k === i || k === j) continue;
      const r = rows.get(k);
      if (r.has(j)) clear(r, left, j);
      if (r.has(i)) clear(r, right, i);
    }
  }
  return { pos, zero: rows.size, neg };
}

export function verdictOf(result) {
  return result.neg ? "UNSTABLE_BUCKLING" : result.zero ? "MARGINAL_MECHANISM" : "CERTIFIED_STABLE";
}

// ---------------------------------------------------------------------------
// Pin-jointed periodic frames
// ---------------------------------------------------------------------------

// A bar joins joint i in one cell to joint j in the cell `shift` periods away.
// It carries a prestress s (positive in tension) and an axial weight w.
// Moving its ends by a relative displacement v changes the energy by
//     k·w·(d·v)² + s·|v|²
// where d is the bar vector and k the material stiffness.
export function barDirections(cell) {
  const dim = cell.points[0].length;
  return cell.bars.map((b) =>
    Array.from({ length: dim }, (_, h) => {
      let x = cell.points[b.j][h].sub(cell.points[b.i][h]);
      b.shift.forEach((s, a) => {
        if (s) x = x.add(cell.periods[a][h].mul(s));
      });
      return x;
    }),
  );
}

// Net prestress force at every joint. All zeros means the frame is balanced.
export function residualForces(cell) {
  const dim = cell.points[0].length;
  const dirs = barDirections(cell);
  const res = Array(dim * cell.points.length).fill(ZERO);
  cell.bars.forEach((b, e) => {
    dirs[e].forEach((x, h) => {
      res[dim * b.i + h] = res[dim * b.i + h].sub(b.stress.mul(x));
      res[dim * b.j + h] = res[dim * b.j + h].add(b.stress.mul(x));
    });
  });
  return res;
}

// Glue n copies of the cell into a ring: a bar with shift (a, b, c) leaves
// copy m and lands in copy (m + a + b + c) mod n. Returns the two matrices of
// the stiffness k·M + G with the three uniform translations removed.
export function cyclicQuotient(cell, n) {
  const dim = cell.points[0].length;
  const width = dim * cell.points.length;
  const dirs = barDirections(cell);
  const total = width * n;
  const slot = (coord) => coord - dim; // drop the first joint's coordinates
  const size = total - dim;
  const mat = Array.from({ length: size }, () => Array(size).fill(ZERO));
  const geo = Array.from({ length: size }, () => Array(size).fill(ZERO));

  cell.bars.forEach((bar, e) => {
    const d = dirs[e];
    const hop = bar.shift.reduce((s, x) => s + x, 0);
    for (let c = 0; c < n; c++) {
      const target = (((c + hop) % n) + n) % n;
      const a = c * width + bar.i * dim;
      const b = target * width + bar.j * dim;
      // relative displacement v = u_b − u_a, as sparse coefficient lists
      const rel = [];
      for (let h = 0; h < dim; h++) {
        const row = new Map();
        if (slot(a + h) >= 0) row.set(slot(a + h), -1);
        if (slot(b + h) >= 0) row.set(slot(b + h), (row.get(slot(b + h)) || 0) + 1);
        rel.push(row);
      }
      // s·|v|²
      for (const row of rel)
        for (const [i, x] of row)
          for (const [j, y] of row) if (x * y) geo[i][j] = geo[i][j].add(bar.stress.mul(x * y));
      // w·(d·v)²
      const axial = new Map();
      rel.forEach((row, h) => {
        for (const [i, x] of row) if (x && !d[h].isZero) axial.set(i, (axial.get(i) || ZERO).add(d[h].mul(x)));
      });
      for (const [i, x] of axial) for (const [j, y] of axial) mat[i][j] = mat[i][j].add(bar.weight.mul(x).mul(y));
    }
  });
  return { material: mat, geometric: geo, size };
}

export function pencilAt(pencil, k) {
  k = Q.of(k);
  return pencil.material.map((row, i) => row.map((m, j) => (m.isZero ? pencil.geometric[i][j] : k.mul(m).add(pencil.geometric[i][j]))));
}

// The fully braced F3 cell of docs/STABILITY.md.
// Six joints at ±(3/5) along each axis, cell pitch 2.
export function f3Cell() {
  const joints = [];
  for (let i = 0; i < 3; i++) for (const s of [-1, 1]) joints.push([i, s]);
  const points = joints.map(([i, s]) => [0, 1, 2].map((h) => (h === i ? q(3 * s, 5) : ZERO)));
  const periods = [0, 1, 2].map((i) => [0, 1, 2].map((h) => (h === i ? q(2) : ZERO)));
  const bars = [];
  const bar = (i, j, shift, stress, kind) => bars.push({ i, j, shift, stress: q(stress), weight: ONE, kind });
  // compressed cross bars: (i,+) to (i,−) one period ahead along i
  for (let i = 0; i < 3; i++)
    bar(
      2 * i + 1,
      2 * i,
      [0, 1, 2].map((h) => (h === i ? 1 : 0)),
      -2,
      "cross",
    );
  for (let a = 0; a < 6; a++)
    for (let b = a + 1; b < 6; b++) {
      const [i, s] = joints[a];
      const [j, r] = joints[b];
      if (i === j) continue;
      bar(a, b, [0, 0, 0], "5/3", "intra");
      bar(
        a,
        b,
        [0, 1, 2].map((h) => (h === i ? s : 0) - (h === j ? r : 0)),
        1,
        "pore",
      );
    }
  return { points, periods, bars, joints };
}

// The alternating trial on two glued cells: x-joints move by a, the others by
// b, all along x, with the sign flipped in the second cell. The first joint's
// motion is subtracted everywhere so the fixed coordinates really are zero.
export function alternatingTrial(a, b) {
  a = Q.of(a);
  b = Q.of(b);
  const out = [];
  for (const sign of [1, -1])
    for (const value of [a, a, b, b, b, b]) for (let h = 0; h < 3; h++) out.push(h === 0 ? value.mul(sign).sub(a) : ZERO);
  return out.slice(3);
}

// docs/STABILITY.md: uᵀKu / 16 = −a² − 2b² + (8/3 + 58k/25)(a−b)² + (8k/25)a²
export function f3TrialEnergy(k, a, b) {
  k = Q.of(k);
  a = Q.of(a);
  b = Q.of(b);
  const diff = a.sub(b);
  return a
    .mul(a)
    .neg()
    .sub(b.mul(b).mul(2))
    .add(q(8, 3).add(k.mul(q(58, 25))).mul(diff).mul(diff))
    .add(k.mul(q(8, 25)).mul(a).mul(a))
    .mul(16);
}

// 696k² − 6325k − 5625: its positive root is the exact buckling threshold.
export const F3_POLY = [q(-5625), q(-6325), q(696)];
export const F3_BRACKET = [Q.make(10889225057077n, 1n << 40n), Q.make(10889225057078n, 1n << 40n)];

// ---------------------------------------------------------------------------
// The guided slider chain of docs/TORUS.md
// ---------------------------------------------------------------------------

// One slider per cell on a transverse tether, tied to its neighbour (stress
// s1) and its second neighbour (stress s2). With a = 1 the energy per wave
// is K(θ) = (cos θ − b)² + t.
export function chainParams(a, b, t) {
  a = Q.of(a);
  b = Q.of(b);
  t = Q.of(t);
  return {
    a,
    b,
    t,
    tether: a.mul(ONE.sub(b)).mul(ONE.sub(b)).add(t),
    s1: a.mul(b),
    s2: a.div(4).neg(),
  };
}

// Energy matrix of a ring of N sliders.
export function chainRing(p, N) {
  const M = Array.from({ length: N }, () => Array(N).fill(ZERO));
  const addBar = (i, j, s) => {
    // s·(u_j − u_i)²
    M[i][i] = M[i][i].add(s);
    M[j][j] = M[j][j].add(s);
    M[i][j] = M[i][j].sub(s);
    M[j][i] = M[j][i].sub(s);
  };
  for (let i = 0; i < N; i++) {
    M[i][i] = M[i][i].add(p.tether);
    addBar(i, (i + 1) % N, p.s1);
    addBar(i, (i + 2) % N, p.s2);
  }
  return M;
}

// Fourier coefficients: K(θ) = c0 + 2·c1·cos θ + 2·c2·cos 2θ.
export function chainCoefficients(p) {
  return {
    c0: p.tether.add(p.s1.mul(2)).add(p.s2.mul(2)),
    c1: p.s1.neg(),
    c2: p.s2.neg(),
  };
}

// K at a point of the unit circle given by exact (cos, sin).
export function chainSymbolAt(p, c) {
  const d = Q.of(c).sub(p.b);
  return p.a.mul(d).mul(d).add(p.t);
}

// The Gram certificate of docs/GRAM.md. With Φ = (1, e^{−iθ}, e^{−2iθ}) and
// v = (1/2, −b, 1/2):   K(θ) − ε = Φ* Q Φ,   Q = a·vvᵀ + (t − ε)/3 · I.
export function chainGram(p, eps) {
  eps = Q.of(eps);
  const v = [q(1, 2), p.b.neg(), q(1, 2)];
  const pad = p.t.sub(eps).div(3);
  return v.map((x, i) => v.map((y, j) => p.a.mul(x).mul(y).add(i === j ? pad : ZERO)));
}

// Verify a Gram certificate: every diagonal sum of Q must reproduce the
// matching Fourier coefficient (including the ones that should be zero), and
// Q must be positive definite.
export function verifyChainGram(p, eps, Qm) {
  eps = Q.of(eps);
  const { c0, c1, c2 } = chainCoefficients(p);
  const target = [c0.sub(eps), c1, c2];
  const sums = [0, 1, 2].map((r) => {
    let acc = ZERO;
    for (let i = r; i < 3; i++) acc = acc.add(Qm[i][i - r]);
    return acc;
  });
  const coefficientsMatch = sums.every((s, r) => s.eq(target[r]));
  const symmetric = Qm.every((row, i) => row.every((x, j) => x.eq(Qm[j][i])));
  // leading pivots of the LDLᵀ factorisation
  const R = Qm.map((row) => row.slice());
  const pivots = [];
  let positive = true;
  for (let k = 0; k < 3; k++) {
    const d = R[k][k];
    pivots.push(d);
    if (d.sign <= 0) {
      positive = false;
      break;
    }
    for (let i = k + 1; i < 3; i++) {
      const f = R[i][k].div(d);
      for (let j = k; j < 3; j++) R[i][j] = R[i][j].sub(f.mul(R[k][j]));
    }
  }
  return { ok: eps.sign > 0 && symmetric && coefficientsMatch && positive, sums, target, pivots, coefficientsMatch, positive };
}

// Interval proof, following the scalar case of verge/weyl.py.
// Half of the circle is drawn by one parameter u in [−1, 1]:
//     cos θ = −2u/(1+u²),   sin θ = (1−u²)/(1+u²)
// so a rational u gives a rational point. On a box of half-width h the value
// cannot fall below K(centre) − Δ, where Δ bounds slope and curvature.
// Positive there: the box is a leaf. Otherwise split it in two.
export class ChainInterval {
  constructor(p) {
    const { c0, c1, c2 } = chainCoefficients(p);
    this.c0 = c0;
    this.harmonics = [
      [1, c1.mul(2)],
      [2, c2.mul(2)],
    ].filter(([, a]) => !a.isZero);
    let scale = ONE.add(c0.abs());
    for (const [, a] of this.harmonics) scale = scale.add(a.abs());
    // head-room the repo adds so a floating search can propose the same tree
    this.slack = scale.mul(this.harmonics.length + 1 + 2).div(Q.make(1n << 38n, 1n));
  }
  point(u) {
    const den = ONE.add(u.mul(u));
    return [u.mul(-2).div(den), ONE.sub(u.mul(u)).div(den)];
  }
  bound(center, half) {
    const [x, y] = this.point(center);
    let value = this.c0;
    let derivative = ZERO;
    let curvature = ZERO;
    for (const [r, a] of this.harmonics) {
      const c = r === 1 ? x : x.mul(x).sub(y.mul(y));
      const s = r === 1 ? y : x.mul(y).mul(2);
      value = value.add(a.mul(c));
      derivative = derivative.sub(a.mul(s).mul(r));
      curvature = curvature.add(a.abs().mul(r * r));
    }
    const h = half.mul(2);
    const delta = h.mul(derivative.abs().add(h.mul(curvature).div(2)));
    return { value, delta, cos: x, sin: y };
  }
  // 1: proved positive on the box, 0: undecided, −1: negative at the centre
  check(center, half) {
    const b = this.bound(center, half);
    const status = b.value.sign <= 0 ? -1 : b.value.gt(b.delta.add(this.slack)) ? 1 : 0;
    return { status, ...b };
  }
  // Depth-first search. Returns the tree as a preorder list of 1 (split) and
  // 0 (leaf), the leaves themselves, or the point where positivity failed.
  search(maxDepth = 40, budget = 65536) {
    const tree = [];
    const leaves = [];
    let failure = null;
    const visit = (center, half, level) => {
      if (tree.length >= budget) return false;
      const res = this.check(center, half);
      if (res.status < 0) {
        failure = { center, ...res };
        return false;
      }
      if (res.status === 1) {
        tree.push(0);
        leaves.push({ center, half, level, ...res });
        return true;
      }
      tree.push(1);
      if (level >= maxDepth) return false;
      const h2 = half.div(2);
      return visit(center.sub(h2), h2, level + 1) && visit(center.add(h2), h2, level + 1);
    };
    const complete = visit(ZERO, ONE, 0);
    return { complete, tree, leaves, failure };
  }
  // Re-check a proposed tree from nothing but its bytes.
  replay(tree) {
    let pos = 0;
    const visit = (center, half, level) => {
      if (pos >= tree.length) return false;
      const split = tree[pos++];
      if (split === 0) return this.check(center, half).status === 1;
      if (split !== 1 || level >= 48) return false;
      const h2 = half.div(2);
      return visit(center.sub(h2), h2, level + 1) && visit(center.add(h2), h2, level + 1);
    };
    return visit(ZERO, ONE, 0) && pos === tree.length;
  }
}
