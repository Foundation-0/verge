// Station 5: which rules does each proof lean on? Switch rules off and the
// checker shows the first step that no longer goes through.

import {
  ALL_AXIOMS,
  AXIOM_TEXT,
  PROOF_TERMS,
  checkProofTerm,
  extractMinimalFootprint,
  stepsPreserveValue,
  natCountermodel,
  intCountermodel,
  DI1_BASE,
  DI1_CASES,
  di1Gate,
} from "../axioms.js";
import { $, el, pill, ledger } from "./kit.js";

const PLAIN = {
  ADD_COMM: "swap a sum",
  ADD_ASSOC: "regroup a sum",
  MUL_COMM: "swap a product",
  DISTRIB: "multiply out",
  ZERO_ID: "drop a zero",
  ADD_INV: "cancel x − x",
  MUL_INV: "divide",
  CLASSICAL_CHOICE: "choose without a recipe",
};

const GATE_TITLE = {
  planted_classical_inflation: "Shorter, but picks an element without a recipe",
  planted_mul_inv_inflation: "Shorter, but divides",
  clean_constructive_ef_compression: "Shorter, with no new rule",
};

const pretty = (s, greek) =>
  (greek ? s.replace("Q_Schur(a; x,y,z)", "Q(α; x, y, z)").replace(/\ba\b/g, "α") : s)
    .replace(/\^2/g, "²")
    .replace(/\*/g, "·")
    .replace(/-/g, "−");

export function init() {
  const allowed = new Set(ALL_AXIOMS);
  const footprints = PROOF_TERMS.map((t) => extractMinimalFootprint(t));
  const usedAnywhere = new Set(footprints.flatMap((f) => f.used));

  const chipHost = $("#rules-chips");
  const chips = new Map();
  for (const ax of ALL_AXIOMS) {
    const b = el("button", { type: "button", class: "chip", "aria-pressed": "true", title: AXIOM_TEXT[ax] }, `${PLAIN[ax]} · ${AXIOM_TEXT[ax]}`);
    b.addEventListener("click", () => {
      if (allowed.has(ax)) allowed.delete(ax);
      else allowed.add(ax);
      render();
    });
    chips.set(ax, b);
    chipHost.append(b);
  }

  function render() {
    for (const [ax, b] of chips) b.setAttribute("aria-pressed", String(allowed.has(ax)));
    $("#rules-proofs").replaceChildren(
      ...PROOF_TERMS.map((term, i) => {
        const res = checkProofTerm(allowed, term);
        const fp = footprints[i];
        const greek = term.vars.includes("z");
        const list = el("ol");
        list.append(el("li", { "data-step": "start" }, el("span", {}, pretty(term.goalLhs, greek)), el("span", { class: "ax" }, "start")));
        term.steps.forEach((s, k) => {
          const state = res.ok || k < res.at ? "ok" : k === res.at ? "broken" : "unreached";
          list.append(
            el(
              "li",
              { "data-step": state },
              el("span", {}, "= " + pretty(s.rhs, greek)),
              el("span", { class: "ax" }, state === "broken" ? `needs: ${PLAIN[s.axiom]}` : PLAIN[s.axiom]),
            ),
          );
        });
        const never = fp.pruned.length ? `Never used: ${fp.pruned.map((a) => PLAIN[a]).join(", ")}.` : "Every rule it was given is used.";
        return el(
          "article",
          { class: "proof-card" },
          el("header", {}, el("h4", {}, term.title), el("span", { html: res.ok ? pill("certified", "GOES THROUGH") : pill("refuted", "BREAKS") })),
          list,
          el("p", { class: "foot" }, `Footprint: ${fp.used.length} of ${term.ambient.length} rules. ${never}`),
        );
      }),
    );
  }

  $("#rules-all").addEventListener("click", () => {
    for (const ax of ALL_AXIOMS) allowed.add(ax);
    render();
  });
  $("#rules-min").addEventListener("click", () => {
    allowed.clear();
    for (const ax of usedAnywhere) allowed.add(ax);
    render();
  });
  render();

  // the gate
  const gates = DI1_CASES.map((c) => ({ c, res: di1Gate(DI1_BASE, c.axioms, c.deltaK) }));
  const rulesList = (axioms, extra = []) => el("div", { class: "gate-rules" }, ...axioms.map((a) => el("span", { class: extra.includes(a) ? "extra" : "" }, PLAIN[a])));
  $("#rules-gate").replaceChildren(
    el("div", { class: "gate-row" }, el("div", {}, el("strong", {}, "The original proof")), rulesList(DI1_BASE), el("span", {})),
    ...gates.map(({ c, res }) =>
      el(
        "div",
        { class: "gate-row" },
        el("div", {}, GATE_TITLE[c.name] || c.name, el("div", { class: "mono fine" }, `${c.baseSize} steps → ${c.efSize}, saves ${c.deltaK}`)),
        rulesList(c.axioms, res.inflated),
        el("span", { html: res.admitted ? pill("certified", "ADMITTED") : pill("refuted", "REJECTED") }),
      ),
    ),
  );

  // ---- checks
  const log = ledger.open("rules", "Which rules were used");
  const want = [3, 5, 6, 2];
  log.check(
    "Each proof's footprint is the set of rules its steps cite",
    footprints.every((f, i) => f.used.length === want[i]),
    footprints.map((f, i) => `${f.used.length} of ${PROOF_TERMS[i].ambient.length}`).join(" · "),
  );
  log.check(
    "Rules pruned from the four proofs",
    footprints.map((f) => f.pruned.length).join() === "5,3,2,0",
    footprints.map((f) => f.pruned.length).join(" · "),
  );
  const drops = footprints.flatMap((f) => Object.values(f.dropOne));
  log.check("Removing any one rule from a footprint breaks its proof", drops.length === 16 && drops.every((r) => r.startsWith("MISSING_AXIOM")), `${drops.length} removals, ${drops.length} breaks`);
  log.attempt("Both sides of every step expand to the same polynomial", () => {
    const flags = PROOF_TERMS.flatMap((t) => stepsPreserveValue(t));
    return [flags.length === 18 && flags.every(Boolean), `${flags.filter(Boolean).length} of ${flags.length} steps`];
  });
  log.attempt("Counting numbers: the square of a sum holds, yet 1 has no negative and 2 no reciprocal", () => {
    const m = natCountermodel();
    return [m.ok, `${m.checked} cases on a grid`];
  });
  log.attempt("Whole numbers: two more identities hold, yet 2 has no reciprocal", () => {
    const m = intCountermodel();
    return [m.ok, `${m.checked} cases on a grid`];
  });
  log.check(
    "The gate rejects both planted cheats and admits the clean compression",
    gates.every(({ c, res }) => res.admitted === c.expected),
    gates.map(({ res }) => (res.admitted ? "admitted" : "rejected")).join(" · "),
  );
  log.done();
}
