"""Exact rational lifts, coefficient mutations and least negative phases."""

from dataclasses import replace
from fractions import Fraction as Q
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

from studies.gram_gap import example
from verge.exact import require
from verge.gram import Gram, first_bad_phase, first_negative_turn, gram, verify_gram


def scalar(*coeffs):
    return {(r,): ((coeffs[abs(r)],),) for r in range(1-len(coeffs), len(coeffs))}


def scalar_checks():
    tiny = Q(1, 10**80)
    # A strictly positive polynomial can be arbitrarily close to a double zero.
    for b in (Q(1, 3), Q(-2, 5), Q(1), Q(0)):
        blocks = scalar(tiny + Q(1, 2) + b*b, -b, Q(1, 4))
        require(gram(blocks, 1) is None, "second harmonic outside lift")
        proof = gram(blocks)
        require(verify_gram(blocks, proof) and proof.epsilon == tiny/2, "interior minimum")
        require(gram(blocks, epsilon=tiny) is None, "singular Gram at threshold")
    for coeffs, minimum in (((7,), 7), ((4, -1), 2), ((9, 4, 1), 3), ((9, -2, -1), 3)):
        blocks = scalar(*coeffs)
        proof = gram(blocks, len(coeffs)-1)
        require(verify_gram(blocks, proof) and 2*proof.epsilon == minimum, "endpoint minimum")
    two_axes = {(0, 0): ((3,),)}
    for r in (-2, 2):
        two_axes[0, r] = two_axes[r, 0] = ((Q(1, 2),),)
    proof = gram(two_axes)
    require(verify_gram(two_axes, proof) and proof.epsilon == Q(1, 2), "two axes")


def matrix_checks():
    # A nonsymmetric C[1] gives an imaginary off-diagonal at a quarter turn.
    # Uniformly splitting the constant coefficient gives an indefinite seed.
    blocks = {(0,): ((1, 0), (0, 1)), (1,): ((0, Q(3, 4)), (0, 0)),
              (-1,): ((0, 0), (Q(3, 4), 0))}
    proof = gram(blocks, degree=1, epsilon=Q(1, 8))
    require(verify_gram(blocks, proof), "matrix projection")
    require(first_bad_phase(blocks, 8) is None, "positive projected symbol")
    transposed = {(-r,): a for (r,), a in blocks.items()}
    require(not verify_gram(transposed, proof), "phase sign")
    for m, feasible in ((Q(3, 2), True), (Q(5, 4), False), (Q(65, 64), False)):
        blocks = example(m)
        eps = (m-1)/10
        require(verify_gram(blocks, gram(blocks, 1, epsilon=eps)) == feasible,
                "sharp degree-one obstruction")
        require(verify_gram(blocks, gram(blocks, 2, epsilon=eps)), "degree-two lift")
    blocks = {(0, 0, 0): ((3,),), (1, -1, 1): ((1,),), (-1, 1, -1): ((1,),)}
    require(verify_gram(blocks, gram(blocks, 1)), "three-variable projection")


def mutation_checks():
    blocks = scalar(3)
    valid = Gram(1, Q(1), ((1, 0), (0, 1)))
    require(verify_gram(blocks, valid), "identity")
    require(type(gram(blocks, 1, epsilon=1).epsilon) is Q, "integer margin")
    for operation in (lambda: gram(blocks, 512), lambda: gram(blocks, epsilon=True),
                      lambda: first_bad_phase(blocks, 257)):
        try:
            operation()
        except ValueError:
            continue
        raise RuntimeError("accepted out-of-bounds request")
    for mutation in (replace(valid, degree=2), replace(valid, degree=True),
                     replace(valid, epsilon=Q(2)), replace(valid, epsilon=float(1)),
                     Gram(1, Q(0), ((1, 0), (0, 2))),
                     Gram(1, Q(1), ((2, 0), (0, 0))),
                     Gram(1, Q(1), ((3, 0), (0, -1))),
                     Gram(1, Q(1), ((1, Q(1, 10)), (Q(1, 10), 1))),
                     Gram(1, Q(1), ((1, 1), (0, 1))),
                     Gram(1, Q(1), ((1, 0), (0, float(1)))),
                     Gram(1, Q(1), ((1,), (0, 1)))):
        require(not verify_gram(blocks, mutation), "accepted altered Gram proof")
    for malformed in ({}, scalar(3, 0, 1), scalar(float(3)), {(0,): ((3,),), (1,): ((1,),)},
                      {(0,): ((3,),), (1, 0): ((1,),)}, {(False,): ((3,),)}):
        require(not verify_gram(malformed, valid), "accepted malformed or unmatched symbol")


def period_checks():
    # (1 + 2 cos k + 2 cos 2k)^2 vanishes at nontrivial fifth roots.
    tiny = Q(1, 10**80)
    square = scalar(5, 4, 3, 2, 1)
    require(first_negative_turn(square, 12) is None, "mistook zero for a negative phase")
    require(first_negative_turn(square, 12, include_zero=True) == Q(1, 5), "missed zero")
    for sign in (-1, 1):
        shifted = scalar(5 + sign*tiny, 4, 3, 2, 1)
        turn = first_negative_turn(shifted, 8)
        require(turn == (Q(1, 5) if sign == -1 else None), "algebraic sign near zero")
    require(first_negative_turn(scalar(-1), 1) == 0, "primitive failure")
    require(first_negative_turn(scalar(1, 1), 2) == Q(1, 2), "parity failure")
    chain = scalar(Q(1, 2) + Q(4, 25) - Q(1, 200), Q(2, 5), Q(1, 4))
    require(first_negative_turn(chain, 12) is None, "premature failure")
    require(first_negative_turn(chain, 13) == Q(4, 13), "minimal period beyond ten")
    require(first_bad_phase(chain, 13) == (Q(4, 13),), "scalar phase")
    # A 3D complex symbol with unit-modulus off-diagonal. Its determinant
    # equals the square above, evaluated on the sum of the first two phases.
    matrix = {(r, r, 0): ((0, 0), (0, c[0][0])) for (r,), c in square.items() if r}
    matrix[0, 0, 1] = ((0, 1), (0, 0))
    matrix[0, 0, -1] = ((0, 0), (1, 0))
    matrix[0, 0, 0] = ((1, 0), (0, 6))
    require(first_bad_phase(matrix, 4) is None, "leading minors")
    require(first_bad_phase(matrix, 5) == (0, Q(1, 5), 0), "singular complex symbol")
    matrix[0, 0, 0] = ((1, 0), (0, 6 + tiny))
    require(first_bad_phase(matrix, 5) is None, "positive near singularity")
    matrix[0, 0, 0] = ((1, 0), (0, 6 - tiny))
    require(first_bad_phase(matrix, 5) == (0, Q(1, 5), 0), "negative near singularity")


if __name__ == "__main__":
    scalar_checks()
    matrix_checks()
    mutation_checks()
    period_checks()
    print("Exact Gram lifts, hostile mutations and minimum-period phases passed.")
