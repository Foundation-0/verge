#!/usr/bin/env bash
# Run at the checkout root. Keep generated libraries and logs outside the tree.
set -euo pipefail
export CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1 OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=2
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
flags=(-std=c11 -Wall -Wextra -Werror -pedantic -O3)
cc "${flags[@]}" tests/test_weyl.c -lm -o "$out/check"
"$out/check"
cc "${flags[@]}" -fsanitize=address,undefined -fno-sanitize-recover=all \
    -fno-omit-frame-pointer tests/test_weyl.c -lm -o "$out/sanitized"
"$out/sanitized"

for suite in tests/test_{symbol,periods,weyl,gram,zone}.py studies/check_torus.py; do
    python3 -I -B "$suite" > "$out/plain"
    python3 -I -O -B "$suite" > "$out/optimized"
    python3 -I -B -W error "$suite" > "$out/strict"
    cmp "$out/plain" "$out/optimized"
    cmp "$out/plain" "$out/strict"
    cat "$out/plain"
done
python3 -I -B -W error studies/gram_gap.py
python3 -I -B -W error studies/weyl_gap.py
