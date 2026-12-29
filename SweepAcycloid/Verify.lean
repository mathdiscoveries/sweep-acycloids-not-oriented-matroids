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
#print axioms SweepAcycloid.claim1_reversal_and_bijection
#print axioms SweepAcycloid.signVec_neg_iff
#print axioms SweepAcycloid.signVec_swapAdjPerm_other
#print axioms SweepAcycloid.signVec_swapAdjPerm_swapped
#print axioms SweepAcycloid.invDist_self
#print axioms SweepAcycloid.invDist_le_of_adjSwap
#print axioms SweepAcycloid.walk_length_ge_invDist
#print axioms SweepAcycloid.claim2_isometric_simple_sweep_acycloid

-- VCDim (Claim 3)
#print axioms SweepAcycloid.claim3_vc_dimension_eq

-- OrientedMatroid (Claims 4 & 5)
#print axioms SweepAcycloid.sign_negate_invol
#print axioms SweepAcycloid.sign_comp_full
#print axioms SweepAcycloid.isTope_of_fullSupport
#print axioms SweepAcycloid.restrictOM_isOM
#print axioms SweepAcycloid.restrictOM_topes
#print axioms SweepAcycloid.contractOM_isOM
#print axioms SweepAcycloid.contractOM_topes
#print axioms SweepAcycloid.claim4_restriction_and_repaired_contraction
#print axioms SweepAcycloid.star_restriction_eq_band
#print axioms SweepAcycloid.claim5_not_oriented_matroid

-- DaSilva (Claim 6)
#print axioms SweepAcycloid.claim6_dasilva_potential_not_sweep

-- TamuraC0 (Claim 7)
#print axioms SweepAcycloid.claim7_tamura_c0_band63

-- Realizability (Claim 8)
#print axioms SweepAcycloid.claim8_realizable_m1_m2

-- Main (Claim 9)
#print axioms SweepAcycloid.claim9_padrol_philippe_q721_all_ranks_ge_4

-- Draft2Upgrades (Draft 2 Pure-Kernel Extensions)
#print axioms SweepAcycloid.bijection_perm_fact
#print axioms SweepAcycloid.bijection_fin_eq
#print axioms SweepAcycloid.claim_window_cardinality
#print axioms SweepAcycloid.claim_simple_allowable_graph_and_sweep_acycloid
#print axioms SweepAcycloid.claim_q721_direct_all_ranks_ge_4
#print axioms SweepAcycloid.claim_shattered_characterization
#print axioms SweepAcycloid.claim_vc_m1
#print axioms SweepAcycloid.claim_shattered_not_matroid
#print axioms SweepAcycloid.claim_knauer_marc_minor
#print axioms SweepAcycloid.claim_exists_tope_fin

-- Examples (Section 2 Sanity Examples)
#print axioms SweepAcycloid.example_signVec_id3
#print axioms SweepAcycloid.example_invDist_id3
#print axioms SweepAcycloid.example_invDist_rev3
#print axioms SweepAcycloid.example_tamuraC0Circuit_0_2
#print axioms SweepAcycloid.example_reorientAt2_pos
#print axioms SweepAcycloid.example_daSilvaBlock_1
#print axioms SweepAcycloid.example_tamura_allpos_not_tope
#print axioms SweepAcycloid.example_fact_5
#print axioms SweepAcycloid.example_orthTriplePPM_bad
#print axioms SweepAcycloid.example_isKnauerMarcQmm_allpos_false
#print axioms SweepAcycloid.example_isKnauerMarcQmm_balanced_true
