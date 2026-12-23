// Boot: run each station in order, keep the running tally and the receipt.

import { $, $$, el, upgradeFractions, ledger, nextFrame } from "./ui/kit.js";
import { init as verge } from "./ui/s0-verge.js";
import { init as exact } from "./ui/s1-exact.js";
import { init as loop } from "./ui/s2-loop.js";
import { init as certificate } from "./ui/s3-certificate.js";
import { init as symmetry } from "./ui/s4-symmetry.js";
import { init as rules } from "./ui/s5-rules.js";
import { init as kernel } from "./ui/s6-kernel.js";
import { init as wavelengths } from "./ui/s7-wavelengths.js";
import { init as lattice } from "./ui/s8-lattice.js";
import { init as machines } from "./ui/s9-machines.js";
import { init as motion } from "./ui/s10-motion.js";

const STATIONS = [
  ["verge", "The verge", verge],
  ["exact", "Count, don't measure", exact],
  ["loop", "Prove, refute, tighten", loop],
  ["certificate", "Check by multiplying", certificate],
  ["symmetry", "Name what repeats", symmetry],
  ["rules", "Which rules were used", rules],
  ["kernel", "Down to counting", kernel],
  ["wavelengths", "Every wavelength", wavelengths],
  ["lattice", "One cell, two cells", lattice],
  ["machines", "Running longer", machines],
  ["motion", "Staying on the surface", motion],
];

let finished = false;

function updateTally() {
  $("#tally-n").textContent = ledger.total.toLocaleString("en");
  const fail = $("#tally-fail");
  fail.textContent = `${ledger.failed} failed`;
  fail.dataset.state = ledger.failed ? "fail" : "pass";
  for (const rec of ledger.stations) {
    const slot = $(`[data-rail="${rec.id}"] .rail-count`);
    if (!slot) continue;
    slot.textContent = rec.pass === rec.n ? String(rec.n) : `${rec.pass}/${rec.n}`;
    slot.dataset.state = rec.pass === rec.n ? "pass" : "fail";
  }
  // the receipt
  $("#receipt-n").textContent = ledger.total.toLocaleString("en");
  let sub = "running…";
  if (finished) {
    sub = ledger.failed
      ? `${ledger.failed} did not pass. They are marked with a triangle in the station where they ran.`
      : "all passed, in whole-number and fraction arithmetic, on this device";
  }
  $("#receipt-sub").textContent = sub;
  const body = $("#receipt-table tbody");
  body.replaceChildren(
    ...ledger.stations.map((rec) => {
      const known = STATIONS.find((s) => s[0] === rec.id);
      return el(
        "tr",
        {},
        el("td", {}, known ? el("a", { href: "#" + rec.id }, known[1]) : rec.title),
        el("td", {}, String(rec.n)),
        el("td", { class: rec.pass === rec.n ? "ok" : "no" }, String(rec.pass)),
        el("td", {}, rec.src),
      );
    }),
  );
  let foot = $("#receipt-table tfoot");
  if (!foot) {
    foot = el("tfoot");
    $("#receipt-table").append(foot);
  }
  const passed = ledger.total - ledger.failed;
  foot.replaceChildren(el("tr", {}, el("td", {}, "Total"), el("td", {}, String(ledger.total)), el("td", { class: ledger.failed ? "no" : "ok" }, String(passed)), el("td", {}, "")));
}

function scrollSpy() {
  const links = new Map($$("#rail-list a").map((a) => [a.dataset.rail, a]));
  const seen = new Map();
  const observer = new IntersectionObserver(
    (entries) => {
      for (const e of entries) seen.set(e.target.id, e.isIntersecting);
      let current = null;
      for (const [id] of links) if (seen.get(id)) current = id; // the last visible one wins while two overlap the band
      if (!current) return;
      for (const [id, a] of links) {
        if (id === current) a.setAttribute("aria-current", "true");
        else a.removeAttribute("aria-current");
      }
    },
    { rootMargin: "-35% 0px -55% 0px" },
  );
  for (const [id] of links) {
    const section = document.getElementById(id);
    if (section) observer.observe(section);
  }
}

function copyButton() {
  const btn = $("#copy-cmds");
  btn.addEventListener("click", async () => {
    try {
      await navigator.clipboard.writeText($("#cmds").textContent);
      btn.textContent = "Copied";
    } catch {
      btn.textContent = "Select the text to copy";
    }
    setTimeout(() => (btn.textContent = "Copy"), 2200);
  });
}

async function boot() {
  upgradeFractions();
  scrollSpy();
  copyButton();
  ledger.onChange(updateTally);
  for (const [id, title, init] of STATIONS) {
    try {
      await init();
    } catch (err) {
      // A station that cannot run is recorded as a failed check, never hidden.
      console.error(id, err);
      const log = ledger.open(id + "-error", title);
      log.check(`Station “${title}” stopped with an error`, false, String(err && err.message ? err.message : err).replace(/</g, "&lt;"));
      log.done();
    }
    upgradeFractions();
    await nextFrame();
  }
  finished = true;
  updateTally();
  document.documentElement.dataset.ready = "true";
}

boot();
