"""Adversarial mask, harmonic, pivot and integer range tests for both verifiers."""

from dataclasses import replace
from fractions import Fraction as Q
from itertools import product
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

from studies.gram_gap import example
from verge.exact import require
from verge.gram import Gram, _native_gram, gram, verify_gram, verify_gram_c


def check(symbol, proof, expected, *, fallback=False):
    require(verify_gram(symbol, proof) is expected, "unexpected Python result")
    require(verify_gram_c(symbol, proof) is expected, "unexpected C result")
    if fallback:
        require(_native_gram(symbol, proof) == -1, "expected a wide intermediate")


def checkerboard():
    coeffs = example(Q(5, 4))
    proof = gram(coeffs, 2, epsilon=Q(1, 40))
    check(coeffs, proof, True)
    require(tuple(map(len, proof.blocks)) == (5,), "expected centre and four corners")
    full = gram(coeffs, 2, epsilon=Q(1, 40), prune=False)
    check(coeffs, full, True)
    require(tuple(map(len, full.blocks)) == (5, 4), "checkerboard cosets")
    # Discarding one coset changes the reconstructed mean and harmonics.
    check(coeffs, replace(full, blocks=full.blocks[:1], matrix=full.matrix[:1]), False)
    for i, j in product(range(10), repeat=2):
        a = [list(row) for row in proof.matrix[0]]
        a[i][j] += Q(1, 1024)
        if i != j:
            a[j][i] += Q(1, 1024)
        check(coeffs, replace(proof, matrix=(tuple(map(tuple, a)),)), False)


def axial():
    coeffs = {(0, 0, 0): ((10,),)}
    for axis in range(3):
        for j in (-2, -1, 1, 2):
            coeffs[tuple(j if i == axis else 0 for i in range(3))] = ((Q(1, 4),),)
    proof = gram(coeffs, 2)
    require(len(proof.blocks[0]) == 7, "dead corners in separable lift")
    check(coeffs, proof, True)
    check(coeffs, gram(coeffs, 2, prune=False), True)


def hostile():
    masks = (((0,), (2,)), ((1,),))
    valid = Gram(2, Q(1), (((2, 0), (0, 2)), ((1,),)), masks)
    constant = {(0,): ((6,),)}
    check(constant, valid, True)
    for mutation in (
        replace(valid, blocks=(((0,), (2,)), ((0,),))),
        replace(valid, blocks=(((0,), (2,)), ((3,),))),
        replace(valid, blocks=(((0,), (2,)), ((True,),))),
        replace(valid, blocks=(((0,), (2,)), ((0, 1),))),
        replace(valid, blocks=((), masks[1])),
        replace(valid, blocks=()),
        replace(valid, bits=True),
        replace(valid, epsilon=False),
        replace(valid, epsilon=float(1)),
        replace(valid, matrix=(((2, 1), (1, 2)), ((1,),))),  # implicit ±2
        replace(valid, matrix=(((2, 1), (0, 2)), ((1,),))),
        replace(valid, matrix=(((2, 0), (0, 3)), ((0,),))),  # singular
        replace(valid, matrix=(((2, 0), (0, 4)), ((-1,),))),
        replace(valid, matrix=(((2, 0), (0, 1)), ((float(2),),))),
    ):
        check(constant, mutation, False)
    check({**constant, (1,): ((1,),), (-1,): ((1,),)}, valid, False)
    # Opposite contributions to an implicit harmonic can cancel across masks.
    split = Gram(3, 1, (((2, 1), (1, 2)), ((2, -1), (-1, 2))),
                 (((0,), (2,)), ((1,), (3,))))
    check({(0,): ((9,),)}, split, True)
    # An imaginary Hermitian coupling distinguishes the sign convention.
    symbol = {(0,): ((3, 0), (0, 3)), (1,): ((0, 1), (0, 0)), (-1,): ((0, 0), (1, 0))}
    proof = gram(symbol, 1)
    check(symbol, proof, True)
    check({(-r,): a for (r,), a in symbol.items()}, proof, False)


def boundaries():
    # A legacy, unmasked certificate. Move one eigenvalue across zero
    # while keeping every coefficient equation exact.
    for t in (Q(1, 10**80), Q(1, 8), Q(0), Q(-1, 8), -Q(1, 10**80)):
        proof = Gram(1, 1, ((1+t, 1), (1, 1)))
        check({(0,): ((3+t,),), (1,): ((1,),), (-1,): ((1,),)}, proof, t > 0,
              fallback=t.denominator > 2**63)
    # Every input fits int64. Cleared products in the Schur update do not.
    big = 1 << 60
    for sign in (1, -1):
        off = Q(1, big)
        proof = Gram(1, 1, ((big, off), (off, sign*big)))
        symbol = {(0,): ((1+(1+sign)*big,),), (1,): ((off,),), (-1,): ((off,),)}
        check(symbol, proof, sign > 0, fallback=True)


if __name__ == "__main__":
    checkerboard()
    axial()
    hostile()
    boundaries()
    print("Exact Python and C masked replay, implicit zeros and wide fallback passed.")
