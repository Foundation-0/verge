// Parity check: the site's JavaScript against the repo's Python.
//
// The site re-derives the repo's results in the visitor's browser. This script
// asks the repo's own Python modules for the same numbers and compares them
// one by one, as exact strings. Run from the repository root:
//
//     node site/tests/parity.mjs
//
// Needs Node 18+ and Python 3.10+. No packages.

import { spawnSync } from "node:child_process";
import { dirname, resolve } from "node:path";
import { fileURLToPath } from "node:url";

import { q } from "../js/exact.js";
import * as L from "../js/lakatos.js";
import * as C from "../js/compression.js";
import * as A from "../js/axioms.js";
import * as S from "../js/lattice.js";
import * as M from "../js/stacks.js";
import * as R from "../js/lorentz.js";

const root = resolve(dirname(fileURLToPath(import.meta.url)), "..", "..");

const PYTHON = String.raw`
import json, sys
sys.path.insert(0, ${JSON.stringify(root)})
from fractions import Fraction as Q
from verge.cli import build_stage1_certificate
from verge.f3 import f3, alternating
from verge.lakatos import quad_eval
from verge.periodic import quotient, supercell
from verge.symbol import chain, symbol
from verge.stability import certify
from verge.weyl import Weyl
from verge.gram import Gram, verify_gram
sys.path.insert(0, ${JSON.stringify(resolve(root, "cryptid_stack_certs"))})
from stacks import Rule, State
from certificates import Ray, compile_cover, verify, step
sys.path.insert(0, ${JSON.stringify(resolve(root, "verge_phys_v2"))})
import lorentz

out = {"stage1": build_stage1_certificate()}

cell = f3()
k = Q(39, 4)
pencils = {"1": supercell(cell, (1, 1, 1))}
for n in (2, 3, 4):
    pencils[str(n)] = quotient(cell, (n,), ((1, 1, 1),))
out["f3_inertia"] = {label: list(p.certify(k).inertia) for label, p in pencils.items()}
out["f3_energy"] = str(quad_eval(pencils["2"].at(k), alternating(12, 13)))
out["f3_uniform"] = str(quad_eval(pencils["2"].at(k), alternating(1, 1)))
lo, hi = Q(10889225057077, 2**40), Q(10889225057078, 2**40)
out["f3_bracket"] = [list(pencils["2"].certify(lo).inertia), list(pencils["2"].certify(hi).inertia)]

def ring(coeffs, n):
    # real ring of n sliders assembled from the Fourier blocks
    m = [[Q(0)] * n for _ in range(n)]
    for (r,), block in coeffs.items():
        for i in range(n):
            m[i][(i + r) % n] += block[0][0]
    return m

bad = symbol(chain(1, Q(3, 5), Q(-1, 50)), 1)
good = symbol(chain(1, Q(3, 5), Q(1, 50)), 1)
out["chain_bad_coeffs"] = {str(r[0]): str(b[0][0]) for r, b in bad.items()}
out["chain_inertia"] = [list(certify(ring(bad, n)).inertia) for n in range(1, 13)]
tree = Weyl(good).search(engine="python")
out["chain_tree"] = list(tree)
out["chain_tree_replays"] = Weyl(good).replay(tree)
eps = Q(1, 100)
v = (Q(1, 2), Q(-3, 5), Q(1, 2))
gram = tuple(tuple(x * y + (Q(1, 50) - eps) / 3 * (i == j) for j, y in enumerate(v)) for i, x in enumerate(v))
out["chain_gram"] = verify_gram(good, Gram(2, eps, gram))
out["chain_gram_matrix"] = [[str(x) for x in row] for row in gram]

stop = Rule(0, 0, 0)
table = (State((0, 0), (Rule(2, 1, 2), Rule(2, 3, 1))), State((0, 0), (stop, stop, Rule(1, 3, 0))))
proof = compile_cover(table, (1, 5), (Ray(1, 2, 3), Ray(2, 2, 3)))
out["modular_verified"] = verify(table, (1, 5), proof)
out["modular_edges"] = [[e.target, e.base, e.stride] for e in proof.edges]
path, p = [], (1, 5)
for _ in range(40):
    p = step(table, p)
    path.append([p[0], str(p[1])])
out["modular_path"] = path

F = ((0, 0, Q(-3, 4), 0), (0, 0, Q(-5, 4), 0), (Q(-3, 4), Q(5, 4), 0, 0), (0, 0, 0, 0))
out["cayley_2"] = [[str(x) for x in row] for row in lorentz.cayley(F, Q(2))]
out["cayley_eighth"] = [[str(x) for x in row] for row in lorentz.cayley(F, Q(1, 8))]

print(json.dumps(out, default=str))
`;

const py = spawnSync("python3", ["-I", "-B", "-c", PYTHON], { encoding: "utf8", maxBuffer: 1 << 28 });
if (py.status !== 0) {
  console.error(py.stderr);
  process.exit(2);
}
// Parse whole numbers as BigInt-safe strings so nothing passes through a float.
const ref = JSON.parse(py.stdout.replace(/([:\[,]\s*)(-?\d{16,})(?=\s*[,\]}])/g, '$1"$2"'));

let checks = 0;
const failures = [];
function same(label, got, want) {
  checks++;
  const g = typeof got === "string" ? got : JSON.stringify(got, (_, v) => (typeof v === "bigint" ? v.toString() : v));
  const w = typeof want === "string" ? want : JSON.stringify(want);
  if (g !== w) failures.push(`${label}\n    site: ${g.slice(0, 200)}\n    repo: ${w.slice(0, 200)}`);
}
const strs = (list) => list.map(String);

// ---- Suite A ---------------------------------------------------------------
for (const fam of L.suiteAFamilies()) {
  const want = ref.stage1.suite_a_m13_lakatos.families[fam.name];
  const runs = [
    ["multimode_rref", "multimode_rref", 12],
    ["sequential_novel", "sequential_novel", 12],
    ["naive_first_only", "naive_first_only_ablation", 8],
  ];
  for (const [strategy, key, max] of runs) {
    const got = L.runLakatosLoop(fam.A, fam.C, 0, strategy, max);
    const w = want[key];
    const tag = `${fam.name}/${strategy}`;
    same(`${tag} converged`, got.converged, w.converged);
    same(`${tag} steps`, got.tighteningSteps, w.tightening_steps);
    same(`${tag} max bits`, got.maxAlphaBits, w.max_alpha_bits);
    if (w.converged) same(`${tag} alpha*`, String(got.alphaStar), w.alpha_star);
    else same(`${tag} stall`, got.stalledReason, w.stalled_reason);
    same(`${tag} trace length`, got.trace.length, w.trace.length);
    got.trace.forEach((t, i) => {
      const r = w.trace[i];
      same(`${tag}[${i}] verdict`, t.verdict, r.verdict);
      same(`${tag}[${i}] bits`, t.alphaBits, r.alpha_bits);
      if (r.alpha !== undefined) same(`${tag}[${i}] alpha`, String(t.alpha), r.alpha);
      if (r.next_alpha !== undefined) {
        same(`${tag}[${i}] next`, String(t.nextAlpha), r.next_alpha);
        same(`${tag}[${i}] cut`, String(t.rayleighCut), r.rayleigh_cut);
        same(`${tag}[${i}] mode`, t.mode, r.tighten_mode);
        same(`${tag}[${i}] witness`, strs(t.primaryWitness), strs(r.primary_witness));
        same(`${tag}[${i}] value`, String(t.witnessValue), r.witness_value);
        same(`${tag}[${i}] dim`, t.subspaceDim, r.subspace_dim);
      }
    });
    if (w.sos_certificate) {
      same(
        `${tag} certificate`,
        got.sos.map((s) => ({ weight: String(s.d), linear_form: strs(s.ell) })),
        w.sos_certificate,
      );
    }
  }
  const dy = L.runDyadicBisection(fam.A, fam.C, 0, 10, fam.star, 24);
  same(`${fam.name} bisection lo`, String(dy.lo), want.dyadic_bisection_24_steps.bracket_lo);
  same(`${fam.name} bisection hi`, String(dy.hi), want.dyadic_bisection_24_steps.bracket_hi);
  same(`${fam.name} bisection gap`, String(dy.upperGap), want.dyadic_bisection_24_steps.upper_gap_exact);
  same(`${fam.name} bisection hit`, dy.exactHit, want.dyadic_bisection_24_steps.exact_hit);

  L.SHARPNESS_EPSILONS.forEach((eps, i) => {
    const below = L.psdOrRefuteAll(L.pencilMat(fam.A, fam.C, fam.star.sub(eps)));
    const wb = want.sharpness_below_alpha_star[i];
    same(`${fam.name} below ${eps}`, below.status, "REFUTED");
    same(`${fam.name} below ${eps} witness`, strs(below.witnesses[0]), strs(wb.synthesized_witness));
    same(`${fam.name} below ${eps} ray`, String(L.quadEval(L.pencilMat(fam.A, fam.C, fam.star.sub(eps)), fam.ray)), wb.canonical_ray_value);
    const above = L.psdOrRefuteAll(L.pencilMat(fam.A, fam.C, fam.star.add(eps)));
    same(`${fam.name} above ${eps}`, above.status, "CERTIFIED");
    same(`${fam.name} above ${eps} terms`, above.sos.length, want.sharpness_above_alpha_star[i].sos_terms);
  });
}

// ---- Suite B ---------------------------------------------------------------
const sb = ref.stage1.suite_b_m3_ef_compression;
for (const want of sb.scaling) {
  const got = C.compressionRow(want.N);
  const tag = `N=${want.N}`;
  same(`${tag} frege nodes`, got.fregeNodes, want.frege_nodes);
  same(`${tag} ef nodes`, got.efNodes, want.ef_total_nodes);
  same(`${tag} ef def nodes`, got.efDefNodes, want.ef_def_nodes);
  same(`${tag} delta K`, got.deltaK, want.delta_k);
  same(`${tag} ratio`, String(got.ratio), want.compression_ratio_exact);
  same(`${tag} frege irreversible`, got.frege.irreversible, want.frege_irreversible_steps);
  same(`${tag} ef irreversible`, got.ef.irreversible, want.ef_irreversible_steps);
  same(`${tag} irreversible ratio`, String(got.irreversibleRatio), want.m16_irrev_ratio_ef_over_frege);
  same(`${tag} frege bits`, got.frege.coeffBits, want.frege_total_coeff_bits);
  same(`${tag} ef bits`, got.ef.coeffBits, want.ef_total_coeff_bits);
  same(`${tag} bits ratio`, String(got.bitsRatio), want.di3_bit_compression_exact);
}
{
  const want = sb.matched_null_random_defs;
  const got = C.randomNullDefinitions(want.N, C.compressionRow(want.N).fregeNodes, want.B);
  same("null definitions all negative", got.allNegative, want.all_strictly_negative);
  want.sample_trials.forEach((t, i) => {
    same(`null trial ${i} weights`, got.trials[i].weights, t.weights);
    same(`null trial ${i} delta K`, got.trials[i].deltaK, t.delta_k);
  });
  const asym = C.asymmetricTargetControl(sb.matched_null_asymmetric_targets.N);
  same("asymmetric control delta K", asym.deltaK, sb.matched_null_asymmetric_targets.delta_k);
}

// ---- Suite C ---------------------------------------------------------------
const sc = ref.stage1.suite_c_m9_reverse_math;
A.PROOF_TERMS.forEach((term, i) => {
  const got = A.extractMinimalFootprint(term);
  const want = sc.proof_terms[i];
  same(`${term.name} name`, got.name, want.name);
  same(`${term.name} statement`, `${term.goalLhs} = ${term.goalRhs}`, want.statement);
  same(`${term.name} footprint`, got.used, want.minimal_footprint);
  same(`${term.name} pruned`, got.pruned, want.pruned_axioms);
  same(`${term.name} drop-one`, got.dropOne, want.drop_one_reasons);
  same(`${term.name} every step preserves value`, A.stepsPreserveValue(term).every(Boolean), true);
});
A.DI1_CASES.forEach((c, i) => {
  const got = A.di1Gate(A.DI1_BASE, c.axioms, c.deltaK);
  const want = sc.di1_axiom_inflation_guard.cases[i];
  same(`${c.name} inflated`, got.inflated, want.inflated_axioms);
  same(`${c.name} verdict`, got.admitted ? "ADMITTED" : "AXIOM_INFLATION_DETECTED_REJECTED", want.verdict);
});
same("N countermodel", A.natCountermodel().ok, true);
same("Z countermodel", A.intCountermodel().ok, true);

// ---- F3 lattice ------------------------------------------------------------
{
  const cell = S.f3Cell();
  same("F3 balanced", S.residualForces(cell).every((x) => x.isZero), true);
  const k = q(39, 4);
  const pencils = {};
  for (const n of [1, 2, 3, 4]) {
    pencils[n] = S.cyclicQuotient(cell, n);
    const res = S.inertia(S.pencilAt(pencils[n], k));
    same(`F3 inertia n=${n}`, [res.pos, res.zero, res.neg], ref.f3_inertia[String(n)]);
  }
  const K2 = S.pencilAt(pencils[2], k);
  same("F3 trial (12,13)", String(L.quadEval(K2, S.alternatingTrial(12, 13))), ref.f3_energy);
  same("F3 trial (1,1)", String(L.quadEval(K2, S.alternatingTrial(1, 1))), ref.f3_uniform);
  same("F3 closed form (12,13)", String(S.f3TrialEnergy(k, 12, 13)), ref.f3_energy);
  same("F3 closed form (1,1)", String(S.f3TrialEnergy(k, 1, 1)), ref.f3_uniform);
  S.F3_BRACKET.forEach((kk, i) => {
    const res = S.inertia(S.pencilAt(pencils[2], kk));
    same(`F3 bracket ${i}`, [res.pos, res.zero, res.neg], ref.f3_bracket[i]);
  });
}

// ---- Slider chain ----------------------------------------------------------
{
  const bad = S.chainParams(1, q(3, 5), q(-1, 50));
  const good = S.chainParams(1, q(3, 5), q(1, 50));
  const co = S.chainCoefficients(bad);
  same("chain coefficients", { 0: String(co.c0), 1: String(co.c1), 2: String(co.c2) }, { 0: ref.chain_bad_coeffs["0"], 1: ref.chain_bad_coeffs["1"], 2: ref.chain_bad_coeffs["2"] });
  for (let n = 1; n <= 12; n++) {
    const res = S.inertia(S.chainRing(bad, n));
    same(`chain inertia N=${n}`, [res.pos, res.zero, res.neg], ref.chain_inertia[n - 1]);
  }
  const proof = new S.ChainInterval(good).search();
  same("interval tree", proof.tree, ref.chain_tree);
  same("interval tree replays", new S.ChainInterval(good).replay(proof.tree), ref.chain_tree_replays);
  const eps = q(1, 100);
  const gram = S.chainGram(good, eps);
  same("gram matrix", gram.map(strs), ref.chain_gram_matrix);
  same("gram verifies", S.verifyChainGram(good, eps, gram).ok, ref.chain_gram);
}

// ---- Counter machines ------------------------------------------------------
{
  const program = M.modularMachine();
  const cover = M.checkRayCover(program, [1, 5n], M.MODULAR_RAYS);
  same("ray cover verifies", cover.ok, ref.modular_verified);
  same(
    "ray cover edges",
    cover.obligations.map((o) => [o.target, Number(o.base), Number(o.stride)]),
    ref.modular_edges,
  );
  let p = [1, 5n];
  const path = [];
  for (let i = 0; i < 40; i++) {
    p = M.step(program, p);
    path.push([p[0], String(p[1])]);
  }
  same("modular path", path, ref.modular_path);
}

// ---- Relativistic step -----------------------------------------------------
{
  const F = R.benchmarkField();
  same("Cayley h=2", R.cayley(F, 2).map(strs), ref.cayley_2);
  same("Cayley h=1/8", R.cayley(F, q(1, 8)).map(strs), ref.cayley_eighth);
}

if (failures.length) {
  console.error(`PARITY FAILED: ${failures.length} of ${checks} comparisons differ\n`);
  for (const f of failures) console.error("  " + f);
  process.exit(1);
}
console.log(`PARITY OK: ${checks} exact comparisons between site/js and the repo's Python agree`);
