#!/bin/sh
# r4.sh - Bidirectional manifest check (pre-Python), 3-mode isolated Python determinism,
# CS33_NO_INPUT exit-2 check, & 40-case kind-pinned fault-injection verifier.
set -eu

ROOT="$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)"
cd "$ROOT"

TMPDIR_R4="$(mktemp -d "${TMPDIR:-/tmp}/f0b_r4.XXXXXX")"
trap 'rm -rf "$TMPDIR_R4"' EXIT

# 1. Bidirectional manifest completeness & SHA-256 verification BEFORE any Python runs
# (-type l rejects symlinks even for listed files; ! -path './SHA256SUMS' catches nested
#  data/SHA256SUMS; ! -path './lean/.lake/*' tolerates local Lean builds; grep blocks # lines.)
if [ -n "$(find . -type l ! -path './lean/.lake/*')" ]; then
    echo "r4.sh: symlink forbidden" >&2
    exit 1
fi
if grep -nvE '^[0-9a-f]{64}  [^[:space:]]+$' SHA256SUMS; then
    echo "r4.sh: malformed SHA256SUMS line" >&2
    exit 1
fi
find . ! -type d ! -path './SHA256SUMS' ! -path './lean/.lake/*' | sed 's|^\./||' | LC_ALL=C sort > "$TMPDIR_R4/actual.txt"
awk '{print $2}' SHA256SUMS | sed 's|^\*||' | LC_ALL=C sort > "$TMPDIR_R4/manifest.txt"
if ! cmp -s "$TMPDIR_R4/actual.txt" "$TMPDIR_R4/manifest.txt"; then
    echo "r4.sh: bidirectional manifest mismatch" >&2
    diff -u "$TMPDIR_R4/manifest.txt" "$TMPDIR_R4/actual.txt" >&2 || true
    exit 1
fi
if command -v shasum >/dev/null 2>&1; then
    shasum -a 256 --strict -c SHA256SUMS
else
    sha256sum --strict -c SHA256SUMS
fi

# 2. Three-mode isolated Python determinism parity
run_mode() {
    out="$1"
    shift
    if ! python3 "$@" src/verify_f0b_choi_lam.py --out-json "$out"; then
        if [ -f "$out" ]; then
            cat "$out" >&2
        fi
        exit 1
    fi
}

run_mode "$TMPDIR_R4/m1.json" -I -B
run_mode "$TMPDIR_R4/m2.json" -I -O -B
run_mode "$TMPDIR_R4/m3.json" -I -B -W error

cmp -s "$TMPDIR_R4/m1.json" "$TMPDIR_R4/m2.json"
cmp -s "$TMPDIR_R4/m1.json" "$TMPDIR_R4/m3.json"

# 3. Law 2b CS33_NO_INPUT exit-2 check on empty directory
mkdir -p "$TMPDIR_R4/empty_dir"
set +e
python3 -I -B src/verify_f0b_choi_lam.py --root "$TMPDIR_R4/empty_dir" > "$TMPDIR_R4/empty_out.json"
EMPTY_RC=$?
set -e
if [ "$EMPTY_RC" -ne 2 ]; then
    echo "r4.sh: expected CS33_NO_INPUT exit 2, got $EMPTY_RC" >&2
    exit 1
fi

# 4. 40-case kind-pinned fault-injection suite (assert exact 40/40 count!)
python3 -I -B src/verify_f0b_choi_lam.py --fault-test > "$TMPDIR_R4/faults.json"
python3 -I -B -c '
import json, sys
d = json.load(open(sys.argv[1], encoding="utf-8"))
c, t = d.get("caught"), d.get("total")
if not (d.get("fault_test_all_caught") is True and c == 40 and t == 40):
    raise SystemExit(f"fault-test mismatch: {c}/{t}")
' "$TMPDIR_R4/faults.json"

echo "r4.sh: bidirectional SHA256SUMS + 3-mode -I byte-identical parity + CS33_NO_INPUT(2) + 40/40 kind-pinned fault-injection PASS"
