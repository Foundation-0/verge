// Proof compression by symmetry: a JavaScript port of verge/ef_compression.py (Suite B).
//
// Six statements about N numbers are each built twice as a graph of arithmetic
// steps. Once from scratch, one pair of variables at a time. Once after naming
// four quantities that do not change when the variables are shuffled.
// Every node carries the exact polynomial it computes, and both graphs are
// checked against the same independently built targets.

import { Q, q } from "./exact.js";
import { pZero, pConst, pVar, pAdd, pSub, pScale, pMul, pEq, pSwap, pBitCost } from "./poly.js";

export const IRREVERSIBLE = new Set(["ADD", "SUB", "MUL", "SQUARE"]);

export class ProofDAG {
  constructor(nVars) {
    this.nVars = nVars;
    this.ops = []; // op name per node
    this.vals = []; // polynomial per node
    this.defs = new Map();
    this.irreversible = 0;
    this.reversible = 0;
    this.coeffBits = 0;
    this.marks = []; // [label, first node index] for drawing
  }
  mark(label) {
    this.marks.push([label, this.ops.length]);
  }
  _node(op, val, irreversible) {
    this.ops.push(op);
    this.vals.push(val);
    if (irreversible) this.irreversible++;
    else this.reversible++;
    this.coeffBits += pBitCost(val);
    return this.ops.length - 1;
  }
  get size() {
    return this.ops.length;
  }
  var(i) {
    return this._node("VAR", pVar(i), false);
  }
  const(c) {
    return this._node("CONST", pConst(c), false);
  }
  add(a, b) {
    return this._node("ADD", pAdd(this.vals[a], this.vals[b]), true);
  }
  sub(a, b) {
    return this._node("SUB", pSub(this.vals[a], this.vals[b]), true);
  }
  mul(a, b) {
    return this._node("MUL", pMul(this.vals[a], this.vals[b]), true);
  }
  square(a) {
    return this._node("SQUARE", pMul(this.vals[a], this.vals[a]), true);
  }
  scale(s, a) {
    s = Q.of(s);
    return this._node("SCALE", pScale(s, this.vals[a]), s.isZero);
  }
  defIntro(name, a) {
    if (this.defs.has(name)) throw new Error("duplicate definition " + name);
    const id = this._node("DEF_INTRO", this.vals[a], false);
    this.defs.set(name, id);
    return id;
  }
  defRef(name) {
    if (!this.defs.has(name)) throw new Error("unknown definition " + name);
    return this._node("DEF_REF", this.vals[this.defs.get(name)], false);
  }
  verify(id, expected, label) {
    if (!pEq(this.vals[id], expected)) throw new Error("ring identity failed for " + label);
  }
  sumChain(ids) {
    let acc = ids[0];
    for (let i = 1; i < ids.length; i++) acc = this.add(acc, ids[i]);
    return acc;
  }
}

export const THEOREMS = [
  { id: "T1", name: "Pairwise squared differences", lhs: "Σ_{i<j} (xᵢ − xⱼ)²", rhs: "Δ₂" },
  { id: "T2", name: "Pairwise products, doubled", lhs: "2·Σ_{i<j} xᵢxⱼ", rhs: "2·e₂" },
  { id: "T3", name: "N times the spread about the mean", lhs: "N·Σᵢ (xᵢ − mean)²", rhs: "Δ₂" },
  { id: "T4", name: "All products of two squares", lhs: "Σᵢ Σⱼ xᵢ²xⱼ²", rhs: "p₂²" },
  { id: "T5", name: "Parallelogram sum", lhs: "Σᵢ Σⱼ [(xᵢ + xⱼ)² + (xᵢ − xⱼ)²]", rhs: "4N·p₂" },
  { id: "T6", name: "Triple symmetric sum", lhs: "Σᵢ Σⱼ Σₖ (xᵢ − xⱼ)²xₖ²", rhs: "2·p₂·Δ₂" },
];

// The six targets, built directly as polynomials with no graph at all.
export function groundTargets(N) {
  const xs = Array.from({ length: N }, (_, i) => pVar(i));
  const sq = xs.map((x) => pMul(x, x));
  let p1 = pZero();
  for (const x of xs) p1 = pAdd(p1, x);

  let t1 = pZero();
  let t2 = pZero();
  for (let i = 0; i < N; i++) {
    for (let j = i + 1; j < N; j++) {
      const d = pSub(xs[i], xs[j]);
      t1 = pAdd(t1, pMul(d, d));
      t2 = pAdd(t2, pMul(xs[i], xs[j]));
    }
  }
  t2 = pScale(2, t2);

  const mean = pScale(q(1, N), p1);
  let t3 = pZero();
  for (let i = 0; i < N; i++) {
    const d = pSub(xs[i], mean);
    t3 = pAdd(t3, pMul(d, d));
  }
  t3 = pScale(N, t3);

  let t4 = pZero();
  let t5 = pZero();
  for (let i = 0; i < N; i++) {
    for (let j = 0; j < N; j++) {
      t4 = pAdd(t4, pMul(sq[i], sq[j]));
      const s = pAdd(xs[i], xs[j]);
      const d = pSub(xs[i], xs[j]);
      t5 = pAdd(t5, pAdd(pMul(s, s), pMul(d, d)));
    }
  }

  let t6 = pZero();
  for (let i = 0; i < N; i++) {
    for (let j = 0; j < N; j++) {
      const d = pSub(xs[i], xs[j]);
      const d2 = pMul(d, d);
      if (!d2.size) continue;
      for (let k = 0; k < N; k++) t6 = pAdd(t6, pMul(d2, sq[k]));
    }
  }
  return { T1: t1, T2: t2, T3: t3, T4: t4, T5: t5, T6: t6 };
}

// From scratch: each statement proved on its own, nothing shared.
export function buildFregeDag(N, targets) {
  const dag = new ProofDAG(N);

  dag.mark("T1");
  const terms1 = [];
  for (let i = 0; i < N; i++)
    for (let j = i + 1; j < N; j++) {
      const xi = dag.var(i);
      const xj = dag.var(j);
      terms1.push(dag.square(dag.sub(xi, xj)));
    }
  dag.verify(dag.sumChain(terms1), targets.T1, "T1");

  dag.mark("T2");
  const terms2 = [];
  for (let i = 0; i < N; i++) for (let j = i + 1; j < N; j++) terms2.push(dag.mul(dag.var(i), dag.var(j)));
  dag.verify(dag.scale(2, dag.sumChain(terms2)), targets.T2, "T2");

  dag.mark("T3");
  const terms3 = [];
  for (let i = 0; i < N; i++) {
    const vars = [];
    for (let j = 0; j < N; j++) vars.push(dag.var(j));
    const sum = dag.sumChain(vars);
    const mean = dag.scale(q(1, N), sum);
    const diff = dag.sub(dag.var(i), mean);
    terms3.push(dag.square(diff));
  }
  dag.verify(dag.scale(N, dag.sumChain(terms3)), targets.T3, "T3");

  dag.mark("T4");
  const terms4 = [];
  for (let i = 0; i < N; i++)
    for (let j = 0; j < N; j++) {
      const a = dag.square(dag.var(i));
      const b = dag.square(dag.var(j));
      terms4.push(dag.mul(a, b));
    }
  dag.verify(dag.sumChain(terms4), targets.T4, "T4");

  dag.mark("T5");
  const terms5 = [];
  for (let i = 0; i < N; i++)
    for (let j = 0; j < N; j++) {
      const xi1 = dag.var(i);
      const xj1 = dag.var(j);
      const xi2 = dag.var(i);
      const xj2 = dag.var(j);
      const s = dag.square(dag.add(xi1, xj1));
      const d = dag.square(dag.sub(xi2, xj2));
      terms5.push(dag.add(s, d));
    }
  dag.verify(dag.sumChain(terms5), targets.T5, "T5");

  dag.mark("T6");
  const terms6 = [];
  for (let i = 0; i < N; i++)
    for (let j = 0; j < N; j++)
      for (let k = 0; k < N; k++) {
        const vi = dag.var(i);
        const vj = dag.var(j);
        const sqij = dag.square(dag.sub(vi, vj));
        const sqk = dag.square(dag.var(k));
        terms6.push(dag.mul(sqij, sqk));
      }
  dag.verify(dag.sumChain(terms6), targets.T6, "T6");
  dag.mark("end");
  return dag;
}

function introduceBank(dag, N) {
  const xs = [];
  for (let i = 0; i < N; i++) xs.push(dag.var(i));
  dag.defIntro("p1", dag.sumChain(xs));
  const x2 = xs.map((x) => dag.square(x));
  dag.defIntro("p2", dag.sumChain(x2));
  const p1sq = dag.square(dag.defRef("p1"));
  dag.defIntro("e2", dag.scale(q(1, 2), dag.sub(p1sq, dag.defRef("p2"))));
  const np2 = dag.scale(N, dag.defRef("p2"));
  dag.defIntro("Delta_2", dag.sub(np2, dag.square(dag.defRef("p1"))));
}

// With four shared definitions that survive any shuffle of the variables:
//   p1 = Σ xᵢ,  p2 = Σ xᵢ²,  e2 = (p1² − p2)/2,  Δ₂ = N·p2 − p1².
export function buildQuotientDag(N, targets) {
  const dag = new ProofDAG(N);
  dag.mark("definitions");
  introduceBank(dag, N);
  const defNodes = dag.size;
  const defIrreversible = dag.irreversible;
  for (const [name, id] of dag.defs) {
    if (!pEq(dag.vals[id], pSwap(dag.vals[id], 0, 1))) throw new Error(name + " changes under a swap");
  }
  dag.mark("T1");
  dag.verify(dag.defRef("Delta_2"), targets.T1, "T1");
  dag.mark("T2");
  dag.verify(dag.scale(2, dag.defRef("e2")), targets.T2, "T2");
  dag.mark("T3");
  dag.verify(dag.defRef("Delta_2"), targets.T3, "T3");
  dag.mark("T4");
  dag.verify(dag.square(dag.defRef("p2")), targets.T4, "T4");
  dag.mark("T5");
  dag.verify(dag.scale(4 * N, dag.defRef("p2")), targets.T5, "T5");
  dag.mark("T6");
  const p2 = dag.defRef("p2");
  const d2 = dag.defRef("Delta_2");
  dag.verify(dag.scale(2, dag.mul(p2, d2)), targets.T6, "T6");
  dag.mark("end");
  dag.defNodes = defNodes;
  dag.defIrreversible = defIrreversible;
  return dag;
}

export function compressionRow(N) {
  const targets = groundTargets(N);
  const frege = buildFregeDag(N, targets);
  const ef = buildQuotientDag(N, targets);
  return {
    N,
    frege,
    ef,
    fregeNodes: frege.size,
    efNodes: ef.size,
    efDefNodes: ef.defNodes,
    deltaK: frege.size - ef.size,
    ratio: q(frege.size, ef.size),
    irreversibleRatio: q(ef.irreversible, frege.irreversible),
    bitsRatio: q(frege.coeffBits, ef.coeffBits),
  };
}

// Control 1: definitions with random unequal weights are not symmetric, so no
// statement can use them. They cost nodes and save none.
export function randomNullDefinitions(N, fregeNodes, seeds = 20) {
  const trials = [];
  for (let seed = 1; seed <= seeds; seed++) {
    let state = Number((1103515245n * BigInt(seed) + 12345n) & 0x7fffffffn);
    const weights = [];
    for (let i = 0; i < N; i++) {
      state = Number((1103515245n * BigInt(state) + 12345n) & 0x7fffffffn);
      weights.push(1 + (state % 7));
    }
    if (weights[0] === weights[1]) weights[1] = (weights[1] % 7) + 1;
    const dag = new ProofDAG(N);
    const xs = [];
    for (let i = 0; i < N; i++) xs.push(dag.var(i));
    const wx = xs.map((x, i) => dag.scale(weights[i], x));
    const r1 = dag.defIntro("r1", dag.sumChain(wx));
    const wx2 = xs.map((x, i) => dag.scale(weights[i], dag.square(x)));
    const r2 = dag.defIntro("r2", dag.sumChain(wx2));
    const r1sq = dag.square(dag.defRef("r1"));
    dag.defIntro("r3", dag.sub(r1sq, dag.defRef("r2")));
    const nr2 = dag.scale(N, dag.defRef("r2"));
    dag.defIntro("r4", dag.sub(nr2, dag.square(dag.defRef("r1"))));
    const broken = !pEq(dag.vals[r1], pSwap(dag.vals[r1], 0, 1)) && !pEq(dag.vals[r2], pSwap(dag.vals[r2], 0, 1));
    if (!broken) throw new Error("null definition is unexpectedly symmetric");
    const kDef = dag.size;
    trials.push({ seed, weights, kDef, deltaK: fregeNodes - (fregeNodes + kDef), symmetryBroken: true });
  }
  return { N, trials, allNegative: trials.every((t) => t.deltaK < 0) };
}

// Control 2: lopsided statements. The symmetric definitions cannot express
// them, so introducing the definitions is pure overhead.
export function asymmetricTargetControl(N) {
  const xs = Array.from({ length: N }, (_, i) => pVar(i));
  let a1 = pZero();
  let a2 = pZero();
  for (let i = 0; i < N; i++)
    for (let j = i + 1; j < N; j++) {
      const d = pSub(xs[i], xs[j]);
      a1 = pAdd(a1, pScale(i + 2 * j + 1, pMul(d, d)));
      a2 = pAdd(a2, pScale(3 * i + j + 1, pMul(xs[i], xs[j])));
    }
  const broken = !pEq(a1, pSwap(a1, 0, 1)) && !pEq(a2, pSwap(a2, 0, 1));
  if (!broken) throw new Error("asymmetric control is unexpectedly symmetric");
  const dag = new ProofDAG(N);
  introduceBank(dag, N);
  return { N, kDef: dag.size, deltaK: -dag.size, broken };
}

export const SUITE_B_SIZES = [3, 4, 5, 6, 8, 10, 12];
