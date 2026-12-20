// Counter machines from cryptid_stack_certs/, on BigInt.
//
// A machine is a list of controls. A configuration is (control, n) with n a
// natural number. Control 0 means halted. Each control has
//   - a zero edge, used when n = 0, and
//   - D rules indexed by n mod D, each sending n to (a·n + b)/D.

export const HALT = [0, 0n];

const rule = (dst, a, b) => ({ dst, a: BigInt(a), b: BigInt(b) });
const state = (zero, rules) => ({ zero: [zero[0], BigInt(zero[1])], rules });

export function step(program, [qc, n]) {
  if (qc < 1 || qc > program.length || n < 0n) throw new RangeError("no step from here");
  const st = program[qc - 1];
  if (n === 0n) return st.zero;
  const d = BigInt(st.rules.length);
  const r = st.rules[Number(n % d)];
  const num = r.a * n + r.b;
  if (num % d !== 0n || num < 0n) throw new RangeError("inexact step");
  return [r.dst, num / d];
}

// Three machines that count a run of h down to zero and then differ.
// Control 1: n → n − 1. Control 2: odd n → n + 2, even n halts.
export function horizonMachines(h) {
  const odd = state([0, 0], [rule(0, 0, 0), rule(2, 2, 4)]);
  const make = (zero) => [state(zero, [rule(1, 1, -1)]), odd];
  return {
    stop: make([0, 0]), // at zero: halt
    cycle: make([1, h]), // at zero: refill the run and start again
    escape: make([2, 1]), // at zero: jump to the odd loop, which never halts
  };
}

// Run all three side by side for h moves, then one more.
export function horizonExperiment(h) {
  const machines = horizonMachines(h);
  const names = Object.keys(machines);
  let paths = names.map(() => [1, BigInt(h)]);
  let agreed = 0;
  for (let i = 0; i < h; i++) {
    paths = paths.map((p, m) => step(machines[names[m]], p));
    const same = paths.every((p) => p[0] === paths[0][0] && p[1] === paths[0][1]);
    if (!same || paths[0][0] === 0) break;
    agreed++;
  }
  const atBoundary = paths[0];
  const next = paths.map((p, m) => step(machines[names[m]], p));
  return { h, agreed, atBoundary, names, next };
}

// The modular example of the README: from control 1,
//   even n → (n + 2)/2,   odd n → (3n + 1)/2,   then control 2
// lets n through only when n ≡ 2 (mod 3), and halts otherwise.
export function modularMachine() {
  const stop = rule(0, 0, 0);
  return [state([0, 0], [rule(2, 1, 2), rule(2, 3, 1)]), state([0, 0], [stop, stop, rule(1, 3, 0)])];
}

export const MODULAR_RAYS = [
  { state: 1, base: 2n, stride: 3n },
  { state: 2, base: 2n, stride: 3n },
];

// A ray is the set { (state, base + stride·k) : k = 0, 1, 2, … }.
// To prove the machine never leaves a set of rays, cut each ray into D slices
// k = j + D·t. On one slice the same rule always fires, so the image is again
// an arithmetic progression. Two numbers pin it down: where it starts and how
// far apart its points are. It lies inside a target ray exactly when its start
// is on the target and its spacing is a multiple of the target's spacing.
export function checkRayCover(program, start, rays) {
  const obligations = [];
  let ok = true;
  const contains = (ray, st, base, stride) => {
    if (st !== ray.state || base < ray.base) return false;
    if (ray.stride === 0n) return base === ray.base && stride === 0n;
    return (base - ray.base) % ray.stride === 0n && stride % ray.stride === 0n;
  };
  rays.forEach((src, index) => {
    const d = BigInt(program[src.state - 1].rules.length);
    const slices = [];
    if (src.stride === 0n || src.base === 0n) slices.push([0n, 0n]);
    if (src.stride !== 0n) for (let j = 0n; j < d; j++) slices.push([(src.base === 0n ? 1n : 0n) + j, d]);
    for (const [k0, dk] of slices) {
      const n0 = src.base + src.stride * k0;
      const [dst, base] = step(program, [src.state, n0]);
      const [, following] = step(program, [src.state, n0 + src.stride * dk]);
      const stride = following - base;
      const target = dst === 0 ? -1 : rays.findIndex((r) => contains(r, dst, base, stride));
      const fine = target >= 0;
      ok = ok && fine;
      obligations.push({ ray: index, k0, dk, n0, residue: n0 % d, dst, base, stride, target, ok: fine });
    }
  });
  const startCovered = rays.some((r) => contains(r, start[0], start[1], 0n));
  return { ok: ok && startCovered, startCovered, obligations };
}

// Precision can change a machine's fate with only two moves to inspect.
// Move 1 computes scale·seed + 1. Move 2 lets the result through only if it
// has the right remainder mod d.
export function precisionProbes() {
  const gate = (d, r) => Array.from({ length: d }, (_, j) => (j === r ? rule(2, d, d * d) : rule(0, 0, 0)));
  const build = (scale, d, r) => [state([2, 1], [rule(2, scale, 1)]), state([0, 0], gate(d, r))];
  const probes = [];

  {
    // binary64 keeps 53 significant bits. 2·2^52 + 1 needs 54.
    const seed = 2n ** 52n;
    const program = build(2, 2, 1);
    const exact = step(program, [1, seed]);
    const rounded = BigInt(2 ** 52 * 2 + 1); // computed in floating point on purpose
    probes.push({
      label: "binary64",
      title: "64-bit floating point",
      expr: "2 × 2⁵² + 1",
      program,
      seed,
      exact,
      lost: [2, rounded],
      d: 2n,
      r: 1n,
      why: "2⁵³ + 1 is odd and needs 54 binary digits. A double keeps 53, so it rounds to 2⁵³, which is even.",
    });
  }
  {
    // Unsigned 64-bit arithmetic wraps at 2^64.
    const seed = 2n ** 62n;
    const program = build(4, 3, 2);
    const exact = step(program, [1, seed]);
    const wrapped = BigInt.asUintN(64, 4n * seed + 1n);
    probes.push({
      label: "uint64",
      title: "64-bit unsigned integers",
      expr: "4 × 2⁶² + 1",
      program,
      seed,
      exact,
      lost: [2, wrapped],
      d: 3n,
      r: 2n,
      why: "2⁶⁴ + 1 leaves remainder 2 when divided by 3. A 64-bit register wraps it to 1, which leaves remainder 1.",
    });
  }
  return probes.map((p) => ({
    ...p,
    exactNext: step(p.program, p.exact),
    lostNext: step(p.program, p.lost),
    exactResidue: p.exact[1] % p.d,
    lostResidue: p.lost[1] % p.d,
  }));
}
