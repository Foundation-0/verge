// Polynomials in several variables with exact rational coefficients.
// A polynomial is a Map from a monomial key to its coefficient. The key lists
// the variable indices in ascending order, repeated by exponent: x0·x0·x3 is "0,0,3".
// Two polynomials are the same polynomial exactly when their Maps are equal,
// so multiplying both sides out and comparing Maps proves an identity.

import { Q, q, ZERO, ONE } from "./exact.js";

export const pZero = () => new Map();

export function pConst(c) {
  c = Q.of(c);
  const m = new Map();
  if (!c.isZero) m.set("", c);
  return m;
}

export function pVar(i) {
  return new Map([[String(i), ONE]]);
}

export function pAdd(a, b) {
  const res = new Map(a);
  for (const [k, c] of b) {
    const prev = res.get(k);
    const nv = prev ? prev.add(c) : c;
    if (nv.isZero) res.delete(k);
    else res.set(k, nv);
  }
  return res;
}

export function pSub(a, b) {
  const res = new Map(a);
  for (const [k, c] of b) {
    const prev = res.get(k);
    const nv = prev ? prev.sub(c) : c.neg();
    if (nv.isZero) res.delete(k);
    else res.set(k, nv);
  }
  return res;
}

export function pScale(s, a) {
  s = Q.of(s);
  const res = new Map();
  if (s.isZero) return res;
  for (const [k, c] of a) res.set(k, c.mul(s));
  return res;
}

const monCache = new Map();
function mulMon(a, b) {
  if (a === "") return b;
  if (b === "") return a;
  const key = a + "|" + b;
  let r = monCache.get(key);
  if (r === undefined) {
    r = a
      .split(",")
      .concat(b.split(","))
      .map(Number)
      .sort((x, y) => x - y)
      .join(",");
    if (monCache.size < 200000) monCache.set(key, r);
  }
  return r;
}

export function pMul(a, b) {
  const res = new Map();
  if (!a.size || !b.size) return res;
  for (const [k1, c1] of a) {
    for (const [k2, c2] of b) {
      const k = mulMon(k1, k2);
      const prev = res.get(k);
      const nv = prev ? prev.add(c1.mul(c2)) : c1.mul(c2);
      if (nv.isZero) res.delete(k);
      else res.set(k, nv);
    }
  }
  return res;
}

export function pPow(a, n) {
  let res = pConst(1);
  for (let i = 0; i < n; i++) res = pMul(res, a);
  return res;
}

export function pEq(a, b) {
  if (a.size !== b.size) return false;
  for (const [k, c] of a) {
    const d = b.get(k);
    if (!d || !d.eq(c)) return false;
  }
  return true;
}

// Exchange variables i and j.
export function pSwap(a, i, j) {
  const res = new Map();
  for (const [k, c] of a) {
    if (k === "") {
      res.set(k, c);
      continue;
    }
    const key = k
      .split(",")
      .map(Number)
      .map((v) => (v === i ? j : v === j ? i : v))
      .sort((x, y) => x - y)
      .join(",");
    res.set(key, c);
  }
  return res;
}

export function pBitCost(a) {
  let total = 0;
  for (const c of a.values()) total += c.bits;
  return total;
}

// Render with named variables, highest degree first.
export function pToString(a, names) {
  if (!a.size) return "0";
  const terms = [...a.entries()].map(([k, c]) => {
    const idx = k === "" ? [] : k.split(",").map(Number);
    const counts = new Map();
    for (const i of idx) counts.set(i, (counts.get(i) || 0) + 1);
    const mon = [...counts.entries()].map(([i, e]) => (names ? names[i] : "x" + i) + (e > 1 ? superscript(e) : "")).join("·");
    return { c, mon, deg: idx.length, k };
  });
  terms.sort((s, t) => t.deg - s.deg || (s.k < t.k ? -1 : 1));
  let out = "";
  terms.forEach(({ c, mon }, i) => {
    const neg = c.sign < 0;
    const mag = c.abs();
    const coef = mag.eq(1) && mon ? "" : mag.toString();
    const body = coef && mon ? coef + "·" + mon : coef || mon;
    out += i === 0 ? (neg ? "−" : "") + body : (neg ? " − " : " + ") + body;
  });
  return out;
}

function superscript(n) {
  const map = "⁰¹²³⁴⁵⁶⁷⁸⁹";
  return String(n)
    .split("")
    .map((d) => map[Number(d)])
    .join("");
}

// A small expression reader for strings such as "(x + -y) * (x + y)" or
// "2*(z - 2*x)^2". Handles + − * ^, unary minus, brackets, whole numbers and
// named variables. `funcs` supplies named functions such as Q_Schur.
export function parsePoly(text, vars, funcs = {}) {
  let pos = 0;
  const peek = () => {
    while (pos < text.length && text[pos] === " ") pos++;
    return text[pos];
  };
  const eat = (ch) => {
    if (peek() !== ch) throw new SyntaxError(`expected "${ch}" at ${pos} in ${text}`);
    pos++;
  };

  function expr() {
    let acc = term();
    for (;;) {
      const ch = peek();
      if (ch === "+") {
        pos++;
        acc = pAdd(acc, term());
      } else if (ch === "-") {
        pos++;
        acc = pSub(acc, term());
      } else return acc;
    }
  }
  function term() {
    let acc = unary();
    while (peek() === "*") {
      pos++;
      acc = pMul(acc, unary());
    }
    return acc;
  }
  function unary() {
    if (peek() === "-") {
      pos++;
      return pScale(q(-1), unary());
    }
    return power();
  }
  function power() {
    const base = atom();
    if (peek() === "^") {
      pos++;
      peek();
      const m = /^\d+/.exec(text.slice(pos));
      if (!m) throw new SyntaxError("expected an exponent in " + text);
      pos += m[0].length;
      return pPow(base, Number(m[0]));
    }
    return base;
  }
  function atom() {
    const ch = peek();
    if (ch === "(") {
      pos++;
      const inner = expr();
      eat(")");
      return inner;
    }
    const num = /^\d+/.exec(text.slice(pos));
    if (num) {
      pos += num[0].length;
      return pConst(q(num[0]));
    }
    const id = /^[A-Za-z_][A-Za-z_0-9]*/.exec(text.slice(pos));
    if (!id) throw new SyntaxError(`unexpected "${ch}" at ${pos} in ${text}`);
    pos += id[0].length;
    if (peek() === "(" && funcs[id[0]]) {
      pos++;
      const args = [expr()];
      while (peek() === ";" || peek() === ",") {
        pos++;
        args.push(expr());
      }
      eat(")");
      return funcs[id[0]](...args);
    }
    const i = vars.indexOf(id[0]);
    if (i < 0) throw new SyntaxError("unknown name " + id[0]);
    return pVar(i);
  }

  const result = expr();
  if (peek() !== undefined) throw new SyntaxError(`trailing input at ${pos} in ${text}`);
  return result;
}

export { ZERO };
