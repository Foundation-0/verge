/-
  VerifyAxioms.lean - Prints exact kernel axiom dependencies for all 87 public
  theorems in VergeCore. Every line must read `does not depend on any axioms`.
-/

import VergeCore

-- VergeCore.SignedArith (50 theorems)
#print axioms VergeCore.Z.eq_refl
#print axioms VergeCore.Z.eq_symm
#print axioms VergeCore.Z.eq_trans
#print axioms VergeCore.Z.eq_add
#print axioms VergeCore.Z.eq_neg
#print axioms VergeCore.Z.eq_sub
#print axioms VergeCore.Z.le_refl
#print axioms VergeCore.Z.le_trans
#print axioms VergeCore.Z.le_of_eq_left
#print axioms VergeCore.Z.le_of_eq_right
#print axioms VergeCore.Z.lt_of_eq_left
#print axioms VergeCore.Z.not_le_of_lt
#print axioms VergeCore.Z.le_or_lt
#print axioms VergeCore.Z.le_add_nonneg
#print axioms VergeCore.Z.le_mul_nonneg
#print axioms VergeCore.Z.sq_nonneg
#print axioms VergeCore.Z.sub_nonneg_of_le
#print axioms VergeCore.Z.sub_lt_zero_of_lt
#print axioms VergeCore.Z.mul_pos_nat_lt_zero
#print axioms VergeCore.Z.add_comm
#print axioms VergeCore.Z.add_assoc
#print axioms VergeCore.Z.add_zero
#print axioms VergeCore.Z.zero_add
#print axioms VergeCore.Z.add_neg_cancel
#print axioms VergeCore.Z.mul_comm
#print axioms VergeCore.Z.mul_zero
#print axioms VergeCore.Z.zero_mul
#print axioms VergeCore.Z.mul_one
#print axioms VergeCore.Z.one_mul
#print axioms VergeCore.Z.mul_add
#print axioms VergeCore.Z.add_mul
#print axioms VergeCore.Z.eq_mul_right
#print axioms VergeCore.Z.eq_mul_left
#print axioms VergeCore.Z.eq_mul
#print axioms VergeCore.Z.eq_sq
#print axioms VergeCore.Z.mul_assoc
#print axioms VergeCore.Z.add4_swap
#print axioms VergeCore.Z.mul_neg_right
#print axioms VergeCore.Z.mul_neg_left
#print axioms VergeCore.Z.add_self_eq_two_mul
#print axioms VergeCore.Z.mul_four_swap
#print axioms VergeCore.Z.mul_left_comm
#print axioms VergeCore.Z.lt_of_eq_right
#print axioms VergeCore.Z.lt_of_lt_of_le
#print axioms VergeCore.Z.le_of_lt
#print axioms VergeCore.Z.sub_mul
#print axioms VergeCore.Z.mul_pos
#print axioms VergeCore.Z.lt_mul_pos_right
#print axioms VergeCore.Z.le_mul_nonneg_right
#print axioms VergeCore.Z.lt_of_mul_pos_right

-- VergeCore.Lakatos (12 theorems)
#print axioms VergeCore.qForm3_congr
#print axioms VergeCore.qForm3_add
#print axioms VergeCore.qForm3_scale
#print axioms VergeCore.qForm3_lin_sq
#print axioms VergeCore.lakatos_schur_sos_identity
#print axioms VergeCore.lakatos_schur_psd_of_ge
#print axioms VergeCore.lakatos_schur_refute_witness_eval
#print axioms VergeCore.lakatos_schur_refute_of_lt
#print axioms VergeCore.lakatos_schur_sharp_dichotomy
#print axioms VergeCore.lakatos_rayleigh_tighten_no_overshoot
#print axioms VergeCore.lakatos_rayleigh_below_cut_iff
#print axioms VergeCore.lakatos_rayleigh_rational_cut_strict_progress

-- VergeCore.EFCompression (5 theorems)
#print axioms VergeCore.ef_delta_k_pos_iff
#print axioms VergeCore.ef_quadratic_family_crossover
#print axioms VergeCore.ef_cubic_superlinear_dominance
#print axioms VergeCore.ef_null_definition_penalty
#print axioms VergeCore.ef_amortization_monotone

-- VergeCore.ReverseMath (7 theorems)
#print axioms VergeCore.m9_weakest_theory_sound
#print axioms VergeCore.m9_drop_required_breaks
#print axioms VergeCore.m9_prune_dead_hypothesis
#print axioms VergeCore.m3_m9_di1_axiom_inflation_rejected
#print axioms VergeCore.eq_derivable_weaken
#print axioms VergeCore.eq_derivable_sound
#print axioms VergeCore.eq_countermodel_refutes_derivability

-- VergeCore.ZeroDistortion (4 theorems)
#print axioms VergeCore.m14_zero_distortion_iff_sound
#print axioms VergeCore.m14_monotone_refinement_preserves_zero
#print axioms VergeCore.m14_nonzero_distortion_breaks_soundness
#print axioms VergeCore.m14_pareto_dominance_at_zero_distortion

-- VergeCore.MetaSearch (9 theorems)
#print axioms VergeCore.meta_firewall_soundness_invariance
#print axioms VergeCore.orbit_quotient_sound_exclusion
#print axioms VergeCore.two_stage_unsound_key_completeness
#print axioms VergeCore.verified_negative_only_no_spurious_pos
#print axioms VergeCore.verified_centering_inversion_witness
#print axioms VergeCore.port_leverage_repulsion_inversion_guard
#print axioms VergeCore.separable_closed_pinning_monotone
#print axioms VergeCore.di1_per_goal_axiom_guard
#print axioms VergeCore.di1_per_goal_rejects_cross_goal_smuggling
