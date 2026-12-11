"""Verge: exact-Q proof-refutation sharpening, Extended-Frege compression, and Lean 4 reverse-math auditing."""

from verge.exact import frac_bits, frac_str, require
from verge.lakatos import build_suite_a, exact_psd_or_refute_all, run_lakatos_loop, verify_sos_exact
from verge.ef_compression import build_ef_quotient_dag, build_frege_dag, build_suite_b
from verge.reverse_math import build_suite_c, check_proof_term, extract_minimal_footprint

__all__ = [
    "build_ef_quotient_dag",
    "build_frege_dag",
    "build_suite_a",
    "build_suite_b",
    "build_suite_c",
    "check_proof_term",
    "exact_psd_or_refute_all",
    "extract_minimal_footprint",
    "frac_bits",
    "frac_str",
    "require",
    "run_lakatos_loop",
    "verify_sos_exact",
]
