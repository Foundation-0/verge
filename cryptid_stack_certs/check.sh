#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "$0")"
export CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1
export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 LEAN_NUM_THREADS=1
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT

# Linux reports ru_maxrss in KiB. Use a fresh parent for each measurement.
measure() {
    python3 -I -B -c '
import resource, subprocess, sys
limit, command = int(sys.argv[1]), sys.argv[2:]
subprocess.run(command, check=True)
rss = resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss
print(f"{command[0]} peak {rss} KiB", file=sys.stderr)
if rss >= limit * 1024:
    raise SystemExit(f"exceeded {limit} MiB budget")
' "$@"
}

measure 350 python3 -I -B benchmarks.py "$tmp/cases" > "$tmp/plain"
measure 350 python3 -I -O -B benchmarks.py "$tmp/cases.opt" > "$tmp/opt"
measure 350 python3 -I -B -W error benchmarks.py "$tmp/cases.strict" > "$tmp/strict"
for mode in opt strict; do
    cmp "$tmp/cases" "$tmp/cases.$mode"
    cmp "$tmp/plain" "$tmp/$mode"
done

flags=(-Wall -Wextra -Werror -std=c11)
measure 350 "${CC:-cc}" "${flags[@]}" -O3 verify.c -o "$tmp/fast"
measure 350 "${CC:-cc}" "${flags[@]}" -O1 -fsanitize=address,undefined \
    -fno-sanitize-recover=all -fno-omit-frame-pointer verify.c -o "$tmp/san"
export ASAN_OPTIONS=halt_on_error=1 UBSAN_OPTIONS=halt_on_error=1
measure 350 "$tmp/fast" --bench < "$tmp/cases" > "$tmp/release" 2> "$tmp/rates" ||
    { cat "$tmp/rates" >&2; exit 1; }
cat "$tmp/rates" >&2
measure 350 "$tmp/san" < "$tmp/cases" > "$tmp/sanitised"
cmp "$tmp/plain" "$tmp/release"
cmp "$tmp/plain" "$tmp/sanitised"
cat "$tmp/plain"
sha256sum < "$tmp/plain"

for build in fast san; do
    for bad in '1 2 0' '0 1' '1 1 12a' '1 1 170141183460469231731687303715884105728' \
               '1 1 -170141183460469231731687303715884105729'; do
        rc=0
        "$tmp/$build" <<< "$bad" > "$tmp/out" 2> "$tmp/error" || rc=$?
        test "$rc" = 1 && test ! -s "$tmp/out" &&
            grep -qx 'invalid case framing or integer out of range' "$tmp/error" &&
            test "$(wc -l < "$tmp/error")" = 1 || { cat "$tmp/error" >&2; exit 1; }
    done
done

cp StackCert.lean "$tmp/"
cd "$tmp"
export LEAN_PATH="$PWD"
measure 250 lean -o StackCert.olean StackCert.lean > axioms
awk '/^theorem / {print "\047StackCert." $2 "\047 does not depend on any axioms"}' \
    StackCert.lean > expected
test -s expected
diff -u expected axioms
printf '%s theorems with empty axiom sets\n' "$(wc -l < axioms)"
measure 250 leanchecker --fresh StackCert

# Check performance after the correctness tests to keep those results visible.
awk -F ' ns, ' 'NF == 2 {count++; if ($2 + 0 < 20000000) slow++}
END {if (count != 3 || slow) {print "Expected three rates >= 20M/s"; exit 1}}' "$tmp/rates"
