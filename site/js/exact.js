// Exact rational numbers on BigInt.
// Every verdict on the site is computed with these. Floats are used only to
// place pixels on a canvas.

const abs = (a) => (a < 0n ? -a : a);

export function gcd(a, b) {
  a = abs(a);
  b = abs(b);
  while (b) [a, b] = [b, a % b];
  return a;
}

export function lcm(a, b) {
  if (a === 0n || b === 0n) return 0n;
  return abs(a * b) / gcd(a, b);
}

// Number of binary digits of |n| (0 for 0), like Python's int.bit_length.
export function bitLength(n) {
  n = abs(n);
  if (n < 4294967296n) return 32 - Math.clz32(Number(n));
  if (n < 9007199254740992n) {
    const hi = Math.floor(Number(n) / 4294967296);
    return 64 - Math.clz32(hi);
  }
  return n.toString(2).length;
}

export class Q {
  // n/d in lowest terms with d > 0. Use Q.of(...) or q(...) to build one.
  constructor(n, d) {
    this.n = n;
    this.d = d;
  }

  static make(n, d) {
    if (d === 1n) return new Q(n, 1n);
    if (d === 0n) throw new RangeError("division by zero");
    if (d < 0n) {
      n = -n;
      d = -d;
    }
    const g = gcd(n, d);
    return g === 1n ? new Q(n, d) : new Q(n / g, d / g);
  }

  static of(x, y) {
    if (y !== undefined) return Q.make(BigInt(x), BigInt(y));
    if (x instanceof Q) return x;
    if (typeof x === "bigint") return new Q(x, 1n);
    if (typeof x === "number") {
      if (!Number.isSafeInteger(x)) throw new TypeError("only whole numbers convert exactly: " + x);
      return new Q(BigInt(x), 1n);
    }
    if (typeof x === "string") {
      const s = x.trim();
      const slash = s.indexOf("/");
      if (slash >= 0) return Q.make(BigInt(s.slice(0, slash)), BigInt(s.slice(slash + 1)));
      const dot = s.indexOf(".");
      if (dot >= 0) {
        const frac = s.slice(dot + 1);
        return Q.make(BigInt(s.slice(0, dot) + frac), 10n ** BigInt(frac.length));
      }
      return new Q(BigInt(s), 1n);
    }
    throw new TypeError("cannot read a rational from " + typeof x);
  }

  add(o) {
    o = Q.of(o);
    if (this.d === 1n && o.d === 1n) return new Q(this.n + o.n, 1n);
    return Q.make(this.n * o.d + o.n * this.d, this.d * o.d);
  }
  sub(o) {
    o = Q.of(o);
    if (this.d === 1n && o.d === 1n) return new Q(this.n - o.n, 1n);
    return Q.make(this.n * o.d - o.n * this.d, this.d * o.d);
  }
  mul(o) {
    o = Q.of(o);
    if (this.d === 1n && o.d === 1n) return new Q(this.n * o.n, 1n);
    return Q.make(this.n * o.n, this.d * o.d);
  }
  div(o) {
    o = Q.of(o);
    if (o.n === 0n) throw new RangeError("division by zero");
    return Q.make(this.n * o.d, this.d * o.n);
  }
  neg() {
    return new Q(-this.n, this.d);
  }
  abs() {
    return this.n < 0n ? new Q(-this.n, this.d) : this;
  }
  inv() {
    return Q.make(this.d, this.n);
  }
  cmp(o) {
    o = Q.of(o);
    const l = this.n * o.d;
    const r = o.n * this.d;
    return l < r ? -1 : l > r ? 1 : 0;
  }
  eq(o) {
    o = Q.of(o);
    return this.n === o.n && this.d === o.d;
  }
  lt(o) {
    return this.cmp(o) < 0;
  }
  le(o) {
    return this.cmp(o) <= 0;
  }
  gt(o) {
    return this.cmp(o) > 0;
  }
  ge(o) {
    return this.cmp(o) >= 0;
  }
  get sign() {
    return this.n < 0n ? -1 : this.n > 0n ? 1 : 0;
  }
  get isZero() {
    return this.n === 0n;
  }
  get isInt() {
    return this.d === 1n;
  }
  // Numerator bits plus denominator bits: the repo's measure of coefficient swell.
  get bits() {
    return bitLength(this.n) + bitLength(this.d);
  }
  toString() {
    return this.d === 1n ? this.n.toString() : this.n.toString() + "/" + this.d.toString();
  }
  // For drawing only.
  toNumber() {
    const excess = Math.max(bitLength(this.n), bitLength(this.d)) - 1000;
    if (excess <= 0) return Number(this.n) / Number(this.d);
    const s = BigInt(excess);
    return Number(this.n >> s) / Number(this.d >> s);
  }
}

export const q = (x, y) => Q.of(x, y);
export const ZERO = new Q(0n, 1n);
export const ONE = new Q(1n, 1n);

export function qsum(list) {
  let acc = ZERO;
  for (const x of list) acc = acc.add(x);
  return acc;
}

export function qmax(list) {
  let best = list[0];
  for (const x of list) if (x.gt(best)) best = x;
  return best;
}

// A matrix from rows of anything Q.of accepts.
export function matrix(rows) {
  return rows.map((row) => row.map((x) => Q.of(x)));
}

export function matEq(a, b) {
  return a.length === b.length && a.every((row, i) => row.length === b[i].length && row.every((x, j) => x.eq(b[i][j])));
}

export function matVec(m, v) {
  return m.map((row) => {
    let acc = ZERO;
    for (let j = 0; j < row.length; j++) if (!row[j].isZero && !v[j].isZero) acc = acc.add(row[j].mul(v[j]));
    return acc;
  });
}

export function matMul(a, b) {
  const cols = b[0].length;
  return a.map((row) =>
    Array.from({ length: cols }, (_, j) => {
      let acc = ZERO;
      for (let k = 0; k < row.length; k++) if (!row[k].isZero && !b[k][j].isZero) acc = acc.add(row[k].mul(b[k][j]));
      return acc;
    }),
  );
}

export function transpose(m) {
  return m[0].map((_, j) => m.map((row) => row[j]));
}

export function identity(n) {
  return Array.from({ length: n }, (_, i) => Array.from({ length: n }, (_, j) => (i === j ? ONE : ZERO)));
}

// vᵀ M v
export function quadEval(M, v) {
  let total = ZERO;
  for (let i = 0; i < M.length; i++) {
    if (v[i].isZero) continue;
    const row = M[i];
    for (let j = 0; j < row.length; j++) {
      if (!v[j].isZero && !row[j].isZero) total = total.add(v[i].mul(row[j]).mul(v[j]));
    }
  }
  return total;
}

// Scale a rational vector to coprime whole numbers with a positive first entry.
export function primitiveIntVec(v) {
  let den = 1n;
  for (const x of v) den = lcm(den, x.d);
  let ints = v.map((x) => (x.n * den) / x.d);
  let g = 0n;
  for (const z of ints) if (z !== 0n) g = gcd(g, z);
  if (g > 1n) ints = ints.map((z) => z / g);
  const lead = ints.find((z) => z !== 0n);
  if (lead !== undefined && lead < 0n) ints = ints.map((z) => -z);
  return ints.map((z) => new Q(z, 1n));
}

// Solve A X = B exactly by row reduction. Returns null if A is singular.
export function solve(A, B) {
  const n = A.length;
  const rows = A.map((row, i) => [...row, ...B[i]]);
  for (let c = 0; c < n; c++) {
    let p = -1;
    for (let r = c; r < n; r++)
      if (!rows[r][c].isZero) {
        p = r;
        break;
      }
    if (p < 0) return null;
    [rows[c], rows[p]] = [rows[p], rows[c]];
    const inv = rows[c][c].inv();
    rows[c] = rows[c].map((x) => x.mul(inv));
    for (let r = 0; r < n; r++) {
      if (r === c || rows[r][c].isZero) continue;
      const f = rows[r][c];
      rows[r] = rows[r].map((x, j) => x.sub(f.mul(rows[c][j])));
    }
  }
  return rows.map((row) => row.slice(n));
}
