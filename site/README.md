# Verge: a journey of verification

A static site that walks through the ideas in this repository in twelve
stations. Each station has a figure you can move and a list of checks that
your browser recomputes in exact arithmetic (whole numbers of unlimited
length and fractions built from them). Floating point is used only to place
pixels.

There is no build step and no dependency. The pages are plain HTML, CSS and
ES modules.

## Run it

ES modules need to be served over HTTP, so open it through any static server:

```sh
python3 -m http.server 8000 --directory site
# then visit http://localhost:8000
```

## Layout

| Path | What it is |
| --- | --- |
| `index.html`, `css/site.css` | The page and its styles |
| `js/exact.js` | Exact fractions on BigInt, small matrix helpers |
| `js/lakatos.js` | Port of `verge/lakatos.py`: prove, refute, tighten |
| `js/poly.js`, `js/compression.js` | Port of `verge/ef_compression.py` |
| `js/axioms.js` | Port of `verge/reverse_math.py` |
| `js/lattice.js` | Exact sign counts, the F3 frame, the slider chain, Gram and interval proofs |
| `js/stacks.js` | Counter machines and ray-cover proofs from `cryptid_stack_certs/` |
| `js/lorentz.js` | The Cayley step from `verge_phys_v2/` |
| `js/ui/` | One script per station, plus shared drawing helpers |
| `tests/parity.mjs` | Compares the JavaScript engine with the repository's Python, value by value |

## Check the engine against the Python

```sh
node site/tests/parity.mjs
```

The test imports the repository's own Python modules, runs the same cases in
both languages, and compares the results as exact strings. It needs `node`
(18 or newer) and `python3` and nothing else.

## What the page does not check

A browser cannot run the Lean kernel or a C compiler. The page says so where
it matters and lists the commands that do those checks. See station 11.
