#!/usr/bin/env bash
# Run at the checkout root. Keep generated libraries and logs outside the tree.
set -euo pipefail
export CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1 OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=2 WEIGHTS=0
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
flags=(-std=c11 -Wall -Wextra -Werror -O3)
for kernel in weyl gram_verify prices; do
    extra=()
    if [[ $kernel == weyl ]]; then extra+=(-pedantic); fi
    cc "${flags[@]}" "${extra[@]}" "tests/test_$kernel.c" -lm -o "$out/check"
    "$out/check"
    cc "${flags[@]}" "${extra[@]}" -fsanitize=address,undefined -fno-sanitize-recover=all \
        -fno-omit-frame-pointer -no-pie "tests/test_$kernel.c" -lm -o "$out/sanitized"
    "$out/sanitized"
done

for suite in tests/test_{symbol,periods,weyl,gram,masked_gram,zone,extremal_prices}.py studies/*.py; do
    python3 -I -B "$suite" > "$out/plain"
    python3 -I -O -B "$suite" > "$out/optimized"
    python3 -I -B -W error "$suite" > "$out/strict"
    cmp "$out/plain" "$out/optimized"
    cmp "$out/plain" "$out/strict"
    cat "$out/plain"
done
