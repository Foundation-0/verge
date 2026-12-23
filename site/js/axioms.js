// Which rules does a proof really use? A JavaScript port of verge/reverse_math.py (Suite C).
//
// A proof here is a chain of rewriting steps. Each step names the one rule it
// leans on. The checker walks the chain and refuses a step whose rule is not
// on the allowed list.

import { q } from "./exact.js";
import { parsePoly, pEq, pAdd, pSub, pScale, pMul, pConst } from "./poly.js";

export const ALL_AXIOMS = [
  "ADD_COMM",
  "ADD_ASSOC",
  "MUL_COMM",
  "DISTRIB",
  "ZERO_ID",
  "ADD_INV",
  "MUL_INV",
  "CLASSICAL_CHOICE",
];

export const AXIOM_TEXT = {
  ADD_COMM: "a + b = b + a",
  ADD_ASSOC: "(a + b) + c = a + (b + c)",
  MUL_COMM: "a·b = b·a",
  DISTRIB: "a·(b + c) = a·b + a·c",
  ZERO_ID: "a + 0 = a",
  ADD_INV: "a + (−a) = 0",
  MUL_INV: "a·(1/a) = 1 for a ≠ 0",
  CLASSICAL_CHOICE: "pick an element without saying how",
};

export function checkProofTerm(available, term) {
  const steps = term.steps;
  if (!steps.length) return { ok: false, reason: "EMPTY_STEPS", at: -1 };
  if (steps[0].lhs !== term.goalLhs) return { ok: false, reason: "START_MISMATCH", at: 0 };
  let cur = steps[0].lhs;
  for (let i = 0; i < steps.length; i++) {
    const st = steps[i];
    if (st.lhs !== cur) return { ok: false, reason: "CHAIN_BREAK_AT_" + i, at: i };
    if (st.axiom !== "REFL" && !available.has(st.axiom)) return { ok: false, reason: "MISSING_AXIOM:" + st.axiom, at: i };
    cur = st.rhs;
  }
  if (cur !== term.goalRhs) return { ok: false, reason: "END_MISMATCH", at: steps.length - 1 };
  return { ok: true, reason: "OK", at: -1 };
}

export function extractMinimalFootprint(term) {
  const ambient = term.ambient;
  const amb = checkProofTerm(new Set(ambient), term);
  if (!amb.ok) throw new Error(term.name + " fails under its own rule list: " + amb.reason);
  const used = [...new Set(term.steps.map((s) => s.axiom).filter((a) => a !== "REFL"))].sort();
  const min = checkProofTerm(new Set(used), term);
  if (!min.ok) throw new Error(term.name + " fails under its minimal rule list");
  const dropOne = {};
  for (const ax of used) {
    const reduced = new Set(used.filter((a) => a !== ax));
    const res = checkProofTerm(reduced, term);
    if (res.ok) throw new Error(ax + " was not needed in " + term.name);
    dropOne[ax] = res.reason;
  }
  const pruned = ambient.filter((a) => !used.includes(a));
  return { name: term.name, used, pruned, dropOne };
}

const step = (lhs, rhs, axiom) => ({ lhs, rhs, axiom });

export const PROOF_TERMS = [
  {
    name: "P1_SquareBinomial",
    title: "Square of a sum",
    vars: ["x", "y"],
    goalLhs: "(x + y) * (x + y)",
    goalRhs: "x*x + (x*y + x*y) + y*y",
    ambient: ALL_AXIOMS,
    model: "N",
    steps: [
      step("(x + y) * (x + y)", "x*(x + y) + y*(x + y)", "DISTRIB"),
      step("x*(x + y) + y*(x + y)", "(x*x + x*y) + (y*x + y*y)", "DISTRIB"),
      step("(x*x + x*y) + (y*x + y*y)", "(x*x + x*y) + (x*y + y*y)", "MUL_COMM"),
      step("(x*x + x*y) + (x*y + y*y)", "x*x + (x*y + x*y) + y*y", "ADD_ASSOC"),
    ],
  },
  {
    name: "P2_DiffSquares",
    title: "Difference of squares",
    vars: ["x", "y"],
    goalLhs: "(x + -y) * (x + y)",
    goalRhs: "x*x + -(y*y)",
    ambient: ALL_AXIOMS,
    model: "Z",
    steps: [
      step("(x + -y) * (x + y)", "x*(x + y) + (-y)*(x + y)", "DISTRIB"),
      step("x*(x + y) + (-y)*(x + y)", "(x*x + x*y) + (-(y*x) + -(y*y))", "DISTRIB"),
      step("(x*x + x*y) + (-(y*x) + -(y*y))", "(x*x + x*y) + (-(x*y) + -(y*y))", "MUL_COMM"),
      step("(x*x + x*y) + (-(x*y) + -(y*y))", "x*x + ((x*y + -(x*y)) + -(y*y))", "ADD_ASSOC"),
      step("x*x + ((x*y + -(x*y)) + -(y*y))", "x*x + (0 + -(y*y))", "ADD_INV"),
      step("x*x + (0 + -(y*y))", "x*x + -(y*y)", "ZERO_ID"),
    ],
  },
  {
    name: "P3_SchurIdentity",
    title: "The sum-of-squares identity from station 3",
    vars: ["a", "x", "y", "z"],
    goalLhs: "2*Q_Schur(a; x,y,z)",
    goalRhs: "(2*a - 9)*x^2 + (2*y - 2*z - x)^2 + 2*(z - 2*x)^2",
    ambient: ALL_AXIOMS,
    model: "Z",
    steps: [
      step("2*Q_Schur(a; x,y,z)", "2*a*x^2 + 4*y^2 + 6*z^2 - 4*x*y - 8*y*z - 4*x*z", "DISTRIB"),
      step(
        "2*a*x^2 + 4*y^2 + 6*z^2 - 4*x*y - 8*y*z - 4*x*z",
        "(2*a - 1)*x^2 + (4*y^2 + 4*z^2 + x^2 - 8*y*z - 4*x*y + 4*x*z) + (2*z^2 - 8*x*z)",
        "ADD_INV",
      ),
      step(
        "(2*a - 1)*x^2 + (4*y^2 + 4*z^2 + x^2 - 8*y*z - 4*x*y + 4*x*z) + (2*z^2 - 8*x*z)",
        "(2*a - 9)*x^2 + (2*y - 2*z - x)^2 + (2*z^2 - 8*x*z + 8*x^2)",
        "ADD_COMM",
      ),
      step(
        "(2*a - 9)*x^2 + (2*y - 2*z - x)^2 + (2*z^2 - 8*x*z + 8*x^2)",
        "(2*a - 9)*x^2 + (2*y - 2*z - x)^2 + 2*(z^2 - 4*z*x + 4*x^2)",
        "MUL_COMM",
      ),
      step(
        "(2*a - 9)*x^2 + (2*y - 2*z - x)^2 + 2*(z^2 - 4*z*x + 4*x^2)",
        "(2*a - 9)*x^2 + (2*y - 2*z - x)^2 + 2*(z - 2*x)^2 + 0",
        "ADD_ASSOC",
      ),
      step("(2*a - 9)*x^2 + (2*y - 2*z - x)^2 + 2*(z - 2*x)^2 + 0", "(2*a - 9)*x^2 + (2*y - 2*z - x)^2 + 2*(z - 2*x)^2", "ZERO_ID"),
    ],
  },
  {
    name: "P4_TightControl_Null",
    title: "Control: nothing to prune",
    vars: ["a", "b"],
    goalLhs: "a + (b + 0)",
    goalRhs: "b + a",
    ambient: ["ZERO_ID", "ADD_COMM"],
    model: null,
    steps: [step("a + (b + 0)", "a + b", "ZERO_ID"), step("a + b", "b + a", "ADD_COMM")],
  },
];

// Q_Schur(a; x, y, z) = a·x² + 2y² + 3z² − 2xy − 4yz − 2xz
const FUNCS = {
  Q_Schur: (a, x, y, z) => {
    let acc = pMul(a, pMul(x, x));
    acc = pAdd(acc, pScale(2, pMul(y, y)));
    acc = pAdd(acc, pScale(3, pMul(z, z)));
    acc = pSub(acc, pScale(2, pMul(x, y)));
    acc = pSub(acc, pScale(4, pMul(y, z)));
    acc = pSub(acc, pScale(2, pMul(x, z)));
    return acc;
  },
};

// Beyond the repo's chain check: multiply out both sides of every step and
// confirm they are the same polynomial. Returns one boolean per step.
export function stepsPreserveValue(term) {
  return term.steps.map((s) => pEq(parsePoly(s.lhs, term.vars, FUNCS), parsePoly(s.rhs, term.vars, FUNCS)));
}

// Worlds in which a pruned rule is false while the theorem still holds.
// Like the repo, these are finite spot checks on a small grid.
export function natCountermodel() {
  let checked = 0;
  for (let x = 0n; x < 6n; x++)
    for (let y = 0n; y < 6n; y++) {
      if ((x + y) * (x + y) !== x * x + 2n * x * y + y * y) return { ok: false };
      checked++;
    }
  let noAddInv = true;
  let noMulInv = true;
  for (let y = 0n; y < 11n; y++) {
    if (1n + y === 0n) noAddInv = false;
    if (2n * y === 1n) noMulInv = false;
  }
  return { ok: noAddInv && noMulInv, checked, noAddInv, noMulInv };
}

export function intCountermodel() {
  let checked = 0;
  for (let x = -3n; x < 4n; x++)
    for (let y = -3n; y < 4n; y++) {
      if ((x - y) * (x + y) !== x * x - y * y) return { ok: false };
      checked++;
    }
  for (let a = -2n; a < 4n; a++)
    for (let x = -2n; x < 3n; x++)
      for (let y = -2n; y < 3n; y++)
        for (let z = -2n; z < 3n; z++) {
          const lhs = 2n * (a * x * x + 2n * y * y + 3n * z * z - 2n * x * y - 4n * y * z - 2n * x * z);
          const rhs = (2n * a - 9n) * x * x + (2n * y - 2n * z - x) ** 2n + 2n * (z - 2n * x) ** 2n;
          if (lhs !== rhs) return { ok: false };
          checked++;
        }
  let noMulInv = true;
  for (let y = -10n; y < 11n; y++) if (2n * y === 1n) noMulInv = false;
  return { ok: noMulInv, checked, noMulInv };
}

// The gate between compression and rule-pruning: a shorter proof is admitted
// only if it saves steps and uses no rule the original did not.
export const DI1_BASE = ["DISTRIB", "ADD_ASSOC", "MUL_COMM"];
export const DI1_CASES = [
  { name: "planted_classical_inflation", baseSize: 20, efSize: 8, deltaK: 12, axioms: ["DISTRIB", "CLASSICAL_CHOICE"], expected: false },
  { name: "planted_mul_inv_inflation", baseSize: 24, efSize: 9, deltaK: 15, axioms: ["DISTRIB", "ADD_ASSOC", "MUL_INV"], expected: false },
  { name: "clean_constructive_ef_compression", baseSize: 20, efSize: 8, deltaK: 12, axioms: ["DISTRIB", "MUL_COMM"], expected: true },
];

export function di1Gate(base, candidate, deltaK) {
  const inflated = candidate.filter((a) => !base.includes(a)).sort();
  return { inflated, admitted: deltaK > 0 && inflated.length === 0 };
}

export { q, pConst };
