/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Authors: Tyler B. Hughes
-/
module

public import SweepAcycloid

/-!
# Axiom Verification for `SweepAcycloid`

Prints the axiom dependencies of every public theorem across the `SweepAcycloid` library.
Only standard Lean 4 axioms (`propext`, `Classical.choice`, `Quot.sound`) are permitted.
-/

-- PermBase
#print axioms SweepAcycloid.Perm.toFun_inj
#print axioms SweepAcycloid.Perm.inv_inj
#print axioms SweepAcycloid.Perm.ext
#print axioms SweepAcycloid.Perm.ext_inv
#print axioms SweepAcycloid.swapFin_invol
#print axioms SweepAcycloid.revPerm_isReverse
#print axioms SweepAcycloid.isReverse_eq_revPerm
#print axioms SweepAcycloid.revPerm_invFun_val
#print axioms SweepAcycloid.revPerm_invol
#print axioms SweepAcycloid.revPerm_inWindow
#print axioms SweepAcycloid.swapAdjPerm_isAdjSwap
#print axioms SweepAcycloid.isAdjSwap_eq_swapAdjPerm
#print axioms SweepAcycloid.sumFin_congr
#print axioms SweepAcycloid.sumFin_zero
#print axioms SweepAcycloid.sumFin_add
#print axioms SweepAcycloid.sumFin_le
#print axioms SweepAcycloid.sumFin_eq_zero_iff
#print axioms SweepAcycloid.sumFin_single
#print axioms SweepAcycloid.sumFin_update
#print axioms SweepAcycloid.sumFin_const
#print axioms SweepAcycloid.sumFin_le_of_indicator
#print axioms SweepAcycloid.sumFin_lt_of_false
#print axioms SweepAcycloid.pigeonhole_fin
#print axioms SweepAcycloid.strictMono_fin_eq_id
#print axioms SweepAcycloid.Perm.eq_of_inv_lt_iff
#print axioms SweepAcycloid.perm_of_inj_rank
#print axioms SweepAcycloid.sumFin_eq_succ
#print axioms SweepAcycloid.signVec_ne_zero

-- PermWalks (Claims 1 & 2)
#print axioms SweepAcycloid.claim1_reversal_and_bijection_impl
#print axioms SweepAcycloid.signVec_neg_iff
#print axioms SweepAcycloid.signVec_swapAdjPerm_other
#print axioms SweepAcycloid.signVec_swapAdjPerm_swapped
#print axioms SweepAcycloid.invDist_self
#print axioms SweepAcycloid.invDist_le_of_adjSwap
#print axioms SweepAcycloid.walk_length_ge_invDist
#print axioms SweepAcycloid.claim2_isometric_simple_sweep_acycloid_impl

-- VCDim (Claim 3)
#print axioms SweepAcycloid.claim3_vc_dimension_eq_impl

-- OrientedMatroid (Claims 4 & 5)
#print axioms SweepAcycloid.sign_negate_invol
#print axioms SweepAcycloid.sign_comp_full
#print axioms SweepAcycloid.isTope_of_fullSupport
#print axioms SweepAcycloid.restrictOM_isOM
#print axioms SweepAcycloid.restrictOM_topes
#print axioms SweepAcycloid.contractOM_isOM
#print axioms SweepAcycloid.contractOM_topes
#print axioms SweepAcycloid.claim4_restriction_and_repaired_contraction_impl
#print axioms SweepAcycloid.star_restriction_eq_band
#print axioms SweepAcycloid.claim5_not_oriented_matroid_impl

-- DaSilva (Claim 6)
#print axioms SweepAcycloid.claim6_dasilva_potential_not_sweep_impl

-- TamuraC0 (Claim 7)
#print axioms SweepAcycloid.claim7_tamura_c0_band63_impl

-- Realizability (Claim 8)
#print axioms SweepAcycloid.claim8_realizable_m1_m2_impl

-- Main (Claim 9)
#print axioms SweepAcycloid.claim9_padrol_philippe_q721_all_ranks_ge_4_impl

-- Examples (Box 1 Sanity Examples)
#print axioms SweepAcycloid.example_signVec_id3
#print axioms SweepAcycloid.example_invDist_id3
#print axioms SweepAcycloid.example_invDist_rev3
#print axioms SweepAcycloid.example_tamuraC0Circuit_0_2
#print axioms SweepAcycloid.example_reorientAt2_pos
#print axioms SweepAcycloid.example_daSilvaBlock_1
#print axioms SweepAcycloid.example_tamura_allpos_not_tope
