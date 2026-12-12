/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Authors: Tyler B. Hughes
-/
module

public import Solution

/-!
# Hypothesis-Satisfiability Witnesses and Definition Sanity Tests for `SweepAcycloid`

1. Kernel-checked hypothesis-satisfiability witnesses matching the exact hypothesis-satisfiability proposition of every
   quantified theorem in `Challenge` (with an outer-binder placeholder for the zero-leading-binder conjunction Lemma 15).
2. Concrete affirmative and negative definition tests covering every definition, structure,
   and inductive on the Trusted Definition Surface of `Challenge`.
-/

@[expose] public section

namespace SweepAcycloid

/-! ### Helper: `LinearOrderedCommRing Int` -/

def intRing : LinearOrderedCommRing Int where
  zero := 0
  one := 1
  add := (· + ·)
  mul := (· * ·)
  neg := (- ·)
  lt := (· < ·)
  add_assoc := Int.add_assoc
  zero_add := Int.zero_add
  add_comm := Int.add_comm
  add_left_neg := Int.add_left_neg
  mul_assoc := Int.mul_assoc
  one_mul := Int.one_mul
  mul_comm := Int.mul_comm
  left_distrib := Int.mul_add
  lt_irrefl := Int.lt_irrefl
  lt_trans := @Int.lt_trans
  lt_trichotomy := Int.lt_trichotomy
  zero_lt_one := by decide
  add_lt_add_left := fun _ _ c h => Int.add_lt_add_left h c
  mul_pos := fun _ _ ha hb => Int.mul_pos ha hb

/-! ### Part 1: Hypothesis-Satisfiability Witnesses for Quantified Spec Theorems -/

theorem claim1_reversal_and_bijection_nonvacuous :
    ∃ (n : Nat), ∃ (m : Nat), ∃ (w : Nat), ∃ (k : Nat),
      ∃ (_hm : 1 ≤ m), ∃ (_h2m : 2 * m ≤ n), ∃ (_hw : w + 2 * m = n + 2), ∃ (_hk : k + 1 = n), True :=
  ⟨6, 3, 2, 5, by omega, by omega, by omega, by omega, trivial⟩

theorem claim2_isometric_simple_sweep_acycloid_nonvacuous :
    ∃ (n : Nat), ∃ (m : Nat), ∃ (_hn : 4 ≤ n), ∃ (_hm : 1 ≤ m), ∃ (_h2m : 2 * m ≤ n), True :=
  ⟨6, 3, by omega, by omega, by omega, trivial⟩

theorem claim3_vc_dimension_eq_nonvacuous :
    ∃ (n : Nat), ∃ (m : Nat), ∃ (d : Nat),
      ∃ (_hn : 4 ≤ n), ∃ (_hm : 2 ≤ m), ∃ (_h2m : 2 * m ≤ n), ∃ (_hd : d + 2 = n), True :=
  ⟨6, 3, 4, by omega, by omega, by omega, by omega, trivial⟩

-- Outer-binder placeholder only: `claim4_restriction_and_repaired_contraction` has zero leading
-- outer binders, so this `True` check does not witness the inner universally quantified hypotheses
-- (full-support topes, tope existence, or common two-extension vector) inside the conjunction.
theorem claim4_restriction_and_repaired_contraction_nonvacuous :
    (fun _ : Sign => True) Sign.pos :=
  trivial

theorem claim5_not_oriented_matroid_nonvacuous :
    ∃ (n : Nat), ∃ (m : Nat), ∃ (_hm : 3 ≤ m), ∃ (_h2m : 2 * m ≤ n), True :=
  ⟨6, 3, by omega, by omega, trivial⟩

theorem claim6_dasilva_potential_not_sweep_nonvacuous :
    ∃ (n : Nat), ∃ (m : Nat), ∃ (_hm : 3 ≤ m), ∃ (_h2m : 2 * m ≤ n), True :=
  ⟨6, 3, by omega, by omega, trivial⟩

theorem claim7_tamura_c0_band63_nonvacuous :
    ∃ (_v : Fin 5 → Sign), True :=
  ⟨fun _ => Sign.pos, trivial⟩

theorem claim8_realizable_m1_m2_nonvacuous :
    ∃ (n : Nat), ∃ (d1 : Nat), ∃ (d2 : Nat),
      ∃ (_hn : 4 ≤ n), ∃ (_hd1 : d1 + 1 = n), ∃ (_hd2 : d2 + 2 = n),
      ∃ (R : Type), ∃ (_ord : LinearOrderedCommRing R), True :=
  ⟨4, 3, 2, by omega, by omega, by omega, Int, intRing, trivial⟩

theorem claim9_padrol_philippe_q721_all_ranks_ge_4_nonvacuous :
    ∃ (r : Nat), ∃ (_hr : 4 ≤ r), True :=
  ⟨4, by omega, trivial⟩

/-! ### Part 2: Affirmative and Negative Definition Sanity Tests -/

-- 1. Bijection
theorem sanity_bijection_pos : Nonempty (Bijection (Fin 2) (Fin 2)) :=
  ⟨⟨id, id, fun _ => rfl, fun _ => rfl⟩⟩

theorem sanity_bijection_neg : ¬ Nonempty (Bijection (Fin 2) (Fin 1)) := by
  rintro ⟨⟨f, g, hfg, _⟩⟩
  have hinj : Function.Injective f := fun a b h => by
    have := congrArg g h; rw [hfg, hfg] at this; exact this
  have hle := pigeonhole_fin f hinj
  omega

-- 2. IsReverse
theorem sanity_isReverse_pos : IsReverse (Perm.id 2) (revPerm (Perm.id 2)) :=
  revPerm_isReverse (Perm.id 2)

theorem sanity_isReverse_neg : ¬ IsReverse (Perm.id 2) (Perm.id 2) := by
  intro h
  have h01 := h ⟨0, by decide⟩ ⟨1, by decide⟩ rfl
  have hv := congrArg Fin.val h01
  dsimp [Perm.id] at hv
  omega

-- 3. Perm
theorem sanity_perm_pos : ∃ σ : Perm 2, σ.toFun ⟨0, by decide⟩ = ⟨0, by decide⟩ :=
  ⟨Perm.id 2, rfl⟩

theorem sanity_perm_neg : (Perm.id 2 : Perm 2) ≠ revPerm (Perm.id 2) := by
  intro h
  have h0 := congrArg (fun σ : Perm 2 => (σ.toFun ⟨0, by decide⟩).val) h
  dsimp [Perm.id, revPerm] at h0
  omega

-- 4. InWindow
theorem sanity_inWindow_pos : InWindow 6 3 (Perm.swap ⟨2, by decide⟩ ⟨5, by decide⟩) := by
  intro x hx
  have hx5 : x = ⟨5, by decide⟩ := Fin.ext (by dsimp; omega)
  subst hx5
  dsimp [Perm.swap, swapFin]
  omega

theorem sanity_inWindow_neg : ¬ InWindow 6 3 (Perm.id 6) := by
  intro h
  have h5 := h ⟨5, by decide⟩ rfl
  dsimp [Perm.id] at h5
  omega

-- 5. Pair
theorem sanity_pair_pos : ∃ e : Pair 3, e.fst.val = 0 ∧ e.snd.val = 2 :=
  ⟨⟨⟨0, by decide⟩, ⟨2, by decide⟩, by decide⟩, rfl, rfl⟩

theorem sanity_pair_neg :
    (⟨⟨0, by decide⟩, ⟨1, by decide⟩, by decide⟩ : Pair 3) ≠
    ⟨⟨0, by decide⟩, ⟨2, by decide⟩, by decide⟩ := by
  intro h
  have := congrArg (fun e : Pair 3 => e.snd.val) h
  dsimp at this
  omega

-- 6. signVec
theorem sanity_signVec_pos :
    signVec (Perm.id 3) ⟨⟨0, by decide⟩, ⟨1, by decide⟩, by decide⟩ = Sign.pos := rfl

theorem sanity_signVec_neg :
    signVec (revPerm (Perm.id 3)) ⟨⟨0, by decide⟩, ⟨1, by decide⟩, by decide⟩ ≠ Sign.pos := by
  dsimp [signVec, revPerm, Perm.id]; decide

-- 7. IsAdjSwap
theorem sanity_isAdjSwap_pos :
    IsAdjSwap (Perm.id 3) (swapAdjPerm (Perm.id 3) 0 (by decide)) :=
  swapAdjPerm_isAdjSwap (Perm.id 3) 0 (by decide)

theorem sanity_isAdjSwap_neg : ¬ IsAdjSwap (Perm.id 3) (Perm.id 3) := by
  rintro ⟨k, hk, h1, _, _⟩
  have hv := congrArg Fin.val h1
  dsimp [Perm.id] at hv
  omega

-- 8. invDist
theorem sanity_invDist_pos : invDist (Perm.id 3) (Perm.id 3) = 0 :=
  invDist_self (Perm.id 3)

theorem sanity_invDist_neg :
    invDist (Perm.id 3) (revPerm (Perm.id 3)) ≠ 0 := by
  decide

-- 9. Sign.ctorIdx
theorem sanity_sign_ctorIdx_pos : Sign.pos.ctorIdx = 2 := rfl

theorem sanity_sign_ctorIdx_neg : Sign.neg.ctorIdx ≠ 2 := by decide

-- 10. sumFin
theorem sanity_sumFin_pos : sumFin 3 (fun _ => 2) = 6 := rfl

theorem sanity_sumFin_neg : sumFin 3 (fun _ => 2) ≠ 5 := by decide

-- 11. WalkIn
theorem sanity_walkIn_pos : WalkIn (InWindow 4 1) 0 (Perm.id 4) (Perm.id 4) := by
  apply WalkIn.nil
  intro x hx
  have hx3 : x = ⟨3, by decide⟩ := Fin.ext (by dsimp; omega)
  subst hx3; dsimp [Perm.id]; omega

theorem sanity_walkIn_neg : ¬ WalkIn (InWindow 4 2) 0 (Perm.id 4) (Perm.id 4) := by
  intro hw
  cases hw with
  | nil h =>
    have h3 := h ⟨3, by decide⟩ rfl
    dsimp [Perm.id] at h3
    omega

-- 12. IsShattered
theorem sanity_isShattered_pos :
    IsShattered (InWindow 4 1)
      (fun _ : Fin 1 => ⟨⟨0, by decide⟩, ⟨1, by decide⟩, by decide⟩) := by
  intro pat
  by_cases h : pat ⟨0, by decide⟩ = true
  · refine ⟨Perm.id 4, ?_, ?_⟩
    · intro x hx; have hx3 : x = ⟨3, by decide⟩ := Fin.ext (by dsimp; omega)
      subst hx3; dsimp [Perm.id]; omega
    · intro r; have hr : r = ⟨0, by decide⟩ := Fin.ext (by have := r.isLt; dsimp; omega)
      subst hr; constructor <;> intro _
      · exact h
      · rfl
  · refine ⟨revPerm (Perm.id 4), ?_, ?_⟩
    · intro x hx; have hx3 : x = ⟨3, by decide⟩ := Fin.ext (by dsimp; omega)
      subst hx3; dsimp [revPerm, Perm.id]; omega
    · intro r; have hr : r = ⟨0, by decide⟩ := Fin.ext (by have := r.isLt; dsimp; omega)
      subst hr
      have hneg : signVec (revPerm (Perm.id 4)) ⟨⟨0, by decide⟩, ⟨1, by decide⟩, by decide⟩ ≠ Sign.pos := by decide
      constructor <;> intro hp
      · exact absurd hp hneg
      · exact absurd hp h

theorem sanity_isShattered_neg :
    ¬ IsShattered (fun σ : Perm 3 => σ = Perm.id 3)
      (fun _ : Fin 1 => ⟨⟨0, by decide⟩, ⟨1, by decide⟩, by decide⟩) := by
  intro hsh
  rcases hsh (fun _ => false) with ⟨σ, hσ, hpat⟩
  subst hσ
  have h0 := (hpat ⟨0, by decide⟩).mp rfl
  cases h0

-- 13. parallelOM2
theorem sanity_parallelOM2_pos : parallelOM2 (fun _ => Sign.pos) :=
  Or.inr (Or.inl ⟨rfl, rfl⟩)

theorem sanity_parallelOM2_neg :
    ¬ parallelOM2 (fun i : Fin 2 => if i.val = 0 then Sign.pos else Sign.neg) := by
  rintro (⟨h, _⟩ | ⟨_, h⟩ | ⟨h, _⟩) <;> cases h

-- 14. extendAt
theorem sanity_extendAt_pos :
    extendAt (⟨0, by decide⟩ : Fin 2) Sign.pos (fun _ => Sign.neg) ⟨0, by decide⟩ = Sign.pos := rfl

theorem sanity_extendAt_neg :
    extendAt (⟨0, by decide⟩ : Fin 2) Sign.pos (fun _ => Sign.neg) ⟨1, by decide⟩ ≠ Sign.pos := by
  decide

-- 15. ContractOM
theorem sanity_contractOM_pos :
    ContractOM parallelOM2 ⟨1, by decide⟩ (fun _ => Sign.zero) :=
  ⟨fun _ => Sign.zero, Or.inl ⟨rfl, rfl⟩, rfl, fun _ => rfl⟩

theorem sanity_contractOM_neg :
    ¬ ContractOM parallelOM2 ⟨1, by decide⟩ (fun _ => Sign.pos) := by
  rintro ⟨X, hX, hX1, hY⟩
  have h0 : Sign.pos = X ⟨0, by decide⟩ := hY ⟨⟨0, by decide⟩, by decide⟩
  rcases hX with ⟨h0', _⟩ | ⟨_, h1'⟩ | ⟨h0', _⟩
  · rw [h0'] at h0; cases h0
  · rw [h1'] at hX1; cases hX1
  · rw [h0'] at h0; cases h0

-- 16. IsFullSupport
theorem sanity_isFullSupport_pos : IsFullSupport (fun _ : Fin 2 => Sign.pos) :=
  fun _ h => by cases h

theorem sanity_isFullSupport_neg : ¬ IsFullSupport (fun _ : Fin 2 => Sign.zero) :=
  fun h => h ⟨0, by decide⟩ rfl

-- 17. IsTope
theorem sanity_isTope_pos : IsTope parallelOM2 (fun _ => Sign.pos) :=
  isTope_of_fullSupport (Or.inr (Or.inl ⟨rfl, rfl⟩)) (fun _ h => by cases h)

theorem sanity_isTope_neg : ¬ IsTope parallelOM2 (fun _ => Sign.zero) := by
  rintro ⟨_, hmax⟩
  have heq := hmax (fun _ => Sign.pos) (Or.inr (Or.inl ⟨rfl, rfl⟩)) (fun _ => Or.inl rfl)
  have h0 := congrFun heq ⟨0, by decide⟩
  cases h0

-- 18. Conforms
theorem sanity_conforms_pos :
    Conforms (fun _ : Fin 2 => Sign.zero) (fun _ => Sign.pos) :=
  fun _ => Or.inl rfl

theorem sanity_conforms_neg :
    ¬ Conforms (fun _ : Fin 2 => Sign.pos) (fun _ => Sign.neg) := by
  intro h
  rcases h ⟨0, by decide⟩ with h1 | h2
  · cases h1
  · cases h2

-- 19. RestrictOM
theorem sanity_restrictOM_pos :
    RestrictOM parallelOM2 (fun _ : Fin 1 => (⟨0, by decide⟩ : Fin 2)) (fun _ => Sign.pos) :=
  ⟨fun _ => Sign.pos, Or.inr (Or.inl ⟨rfl, rfl⟩), fun _ => rfl⟩

theorem sanity_restrictOM_neg :
    ¬ RestrictOM (fun X : Fin 2 → Sign => X = fun _ => Sign.zero)
      (fun _ : Fin 1 => (⟨0, by decide⟩ : Fin 2)) (fun _ => Sign.pos) := by
  rintro ⟨X, hX, hY⟩
  subst hX
  have := hY ⟨0, by decide⟩
  cases this

-- 20. IsOrientedMatroid
theorem sanity_isOrientedMatroid_pos : IsOrientedMatroid parallelOM2 :=
  claim4_restriction_and_repaired_contraction.2.2.1

theorem sanity_isOrientedMatroid_neg : ¬ IsOrientedMatroid (fun _ : Fin 1 → Sign => False) :=
  fun h => h.1

-- 21. Sign.comp
theorem sanity_sign_comp_pos : Sign.zero.comp Sign.pos = Sign.pos := rfl

theorem sanity_sign_comp_neg : Sign.pos.comp Sign.neg ≠ Sign.neg := by decide

-- 22. Sign.negate
theorem sanity_sign_negate_pos : Sign.pos.negate = Sign.neg := rfl

theorem sanity_sign_negate_neg : Sign.pos.negate ≠ Sign.pos := by decide

-- 23. TopeSet
theorem sanity_topeSet_pos : TopeSet (InWindow 4 1) (signVec (Perm.id 4)) := by
  refine ⟨Perm.id 4, ?_, rfl⟩
  intro x hx; have hx3 : x = ⟨3, by decide⟩ := Fin.ext (by dsimp; omega)
  subst hx3; dsimp [Perm.id]; omega

theorem sanity_topeSet_neg : ¬ TopeSet (InWindow 4 1) (fun _ => Sign.zero) := by
  rintro ⟨σ, _, hT⟩
  have h0 := congrFun hT ⟨⟨0, by decide⟩, ⟨1, by decide⟩, by decide⟩
  exact signVec_ne_zero σ ⟨⟨0, by decide⟩, ⟨1, by decide⟩, by decide⟩ h0.symm

-- 24. IsSweep
theorem sanity_isSweep_pos : IsSweep (InWindow 4 1) (fun _ : Fin 4 => 0) := by
  intro σ hσ
  refine ⟨σ, fun i j => ?_, hσ⟩
  simp

theorem sanity_isSweep_neg : ¬ IsSweep (InWindow 6 3) daSilvaBlock :=
  (claim6_dasilva_potential_not_sweep 6 3 (by omega) (by omega)).2

-- 25. IsPartitionComp
theorem sanity_isPartitionComp_pos :
    IsPartitionComp (fun _ : Fin 3 => 0) (Perm.id 3) (Perm.id 3) := by
  intro i j; simp

theorem sanity_isPartitionComp_neg :
    ¬ IsPartitionComp (fun _ : Fin 3 => 0) (Perm.id 3) (revPerm (Perm.id 3)) := by
  intro h
  have h01 := (h ⟨0, by decide⟩ ⟨1, by decide⟩).mpr (Or.inr ⟨rfl, by dsimp [Perm.id]; decide⟩)
  dsimp [revPerm, Perm.id] at h01
  omega

-- 26. daSilvaBlock
theorem sanity_daSilvaBlock_pos : daSilvaBlock (⟨1, by decide⟩ : Fin 4) = 2 := rfl

theorem sanity_daSilvaBlock_neg : daSilvaBlock (⟨0, by decide⟩ : Fin 4) ≠ 2 := by decide

-- 27. IsPotentialSweep
theorem sanity_isPotentialSweep_pos : IsPotentialSweep (InWindow 6 3) daSilvaBlock :=
  (claim6_dasilva_potential_not_sweep 6 3 (by omega) (by omega)).1

theorem sanity_isPotentialSweep_neg :
    ¬ IsPotentialSweep (fun _ : Perm 3 => False) daSilvaBlock :=
  fun ⟨⟨_, h, _⟩, _⟩ => h

-- 28. RefinesPartition
theorem sanity_refinesPartition_pos :
    RefinesPartition (Perm.id 3) (fun i : Fin 3 => i.val) :=
  fun _ _ h => h

theorem sanity_refinesPartition_neg :
    ¬ RefinesPartition (revPerm (Perm.id 3)) (fun i : Fin 3 => i.val) := by
  intro h
  have h01 := h ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide)
  dsimp [revPerm, Perm.id] at h01
  omega

-- 29. reorientAt2
theorem sanity_reorientAt2_pos :
    reorientAt2 (fun _ => Sign.pos) ⟨2, by decide⟩ = Sign.neg := rfl

theorem sanity_reorientAt2_neg :
    reorientAt2 (fun _ => Sign.pos) ⟨2, by decide⟩ ≠ Sign.pos := by decide

-- 30. IsTamuraC0Tope
theorem sanity_isTamuraC0Tope_pos :
    IsTamuraC0Tope (reorientAt2 (fun i : Fin 5 => if i.val < 2 then Sign.pos else Sign.neg)) := by
  have h := claim7_tamura_c0_band63 (fun i : Fin 5 => if i.val < 2 then Sign.pos else Sign.neg)
  have hband : IsFullSupport (fun i : Fin 5 => if i.val < 2 then Sign.pos else Sign.neg) ∧
      ((sumFin 5 fun i : Fin 5 =>
          if (if i.val < 2 then Sign.pos else Sign.neg) = Sign.pos then 1 else 0) = 2 ∨
       (sumFin 5 fun i : Fin 5 =>
          if (if i.val < 2 then Sign.pos else Sign.neg) = Sign.pos then 1 else 0) = 3) := by
    refine ⟨fun i => by by_cases hi : i.val < 2 <;> simp [hi], Or.inl rfl⟩
  exact h.2.mp (h.1.mpr hband)

theorem sanity_isTamuraC0Tope_neg : ¬ IsTamuraC0Tope (fun _ => Sign.zero) :=
  fun ⟨hfull, _⟩ => hfull ⟨0, by decide⟩ rfl

-- 31. tamuraC0Circuit
theorem sanity_tamuraC0Circuit_pos :
    tamuraC0Circuit ⟨0, by decide⟩ ⟨2, by decide⟩ = Sign.neg := rfl

theorem sanity_tamuraC0Circuit_neg :
    tamuraC0Circuit ⟨0, by decide⟩ ⟨0, by decide⟩ ≠ Sign.pos := by decide

-- 32. starPair6
theorem sanity_starPair6_pos : (starPair6 ⟨0, by decide⟩).snd = ⟨5, by decide⟩ := rfl

theorem sanity_starPair6_neg : (starPair6 ⟨0, by decide⟩).fst ≠ ⟨5, by decide⟩ := by decide

-- 33. IsSweepOrder
theorem sanity_isSweepOrder_pos :
    IsSweepOrder intRing (fun (i : Fin 2) (_ : Fin 1) => (i.val : Int)) (fun _ => 1) (Perm.id 2) := by
  intro i j
  change i.val < j.val ↔ (1 : Int) * (i.val : Int) + 0 < (1 : Int) * (j.val : Int) + 0
  omega

theorem sanity_isSweepOrder_neg :
    ¬ IsSweepOrder intRing (fun (i : Fin 2) (_ : Fin 1) => (i.val : Int)) (fun _ => 1)
      (revPerm (Perm.id 2)) := by
  intro h
  have h01 := (h ⟨0, by decide⟩ ⟨1, by decide⟩).mpr (by dsimp [dotProd, sumFinR, intRing]; decide)
  dsimp [revPerm, Perm.id] at h01
  omega

-- 34. dotProd
theorem sanity_dotProd_pos :
    dotProd intRing (fun _ : Fin 2 => (1 : Int)) (fun _ => (2 : Int)) = 4 := rfl

theorem sanity_dotProd_neg :
    dotProd intRing (fun _ : Fin 2 => (1 : Int)) (fun _ => (2 : Int)) ≠ 3 := by decide

-- 35. LinearOrderedCommRing
theorem sanity_linearOrderedCommRing_pos :
    ∃ ord : LinearOrderedCommRing Int, ord.zero = 0 ∧ ord.one = 1 :=
  ⟨intRing, rfl, rfl⟩

theorem sanity_linearOrderedCommRing_neg :
    ¬ ∃ ord : LinearOrderedCommRing Int, ord.zero = ord.one := by
  rintro ⟨ord, h⟩
  have hlt := ord.zero_lt_one
  rw [h] at hlt
  exact ord.lt_irrefl ord.one hlt

-- 36. sumFinR
theorem sanity_sumFinR_pos : sumFinR intRing 2 (fun _ => (3 : Int)) = 6 := rfl

theorem sanity_sumFinR_neg : sumFinR intRing 2 (fun _ => (3 : Int)) ≠ 5 := by decide

/-! ### Part 3: Draft 2 Upgrade Hypothesis-Satisfiability Witnesses and Definition Sanity Tests -/

theorem claim_window_cardinality_nonvacuous :
    ∃ (n m w k : Nat), ∃ (_hm : 1 ≤ m), ∃ (_h2m : 2 * m ≤ n),
      ∃ (_hw : w + 2 * m = n + 2), ∃ (_hk : k + 1 = n), True :=
  ⟨6, 3, 2, 5, by omega, by omega, by omega, by omega, trivial⟩

theorem claim_simple_allowable_graph_and_sweep_acycloid_nonvacuous :
    ∃ (n m : Nat), ∃ (_hn : 4 ≤ n), ∃ (_hm : 1 ≤ m), ∃ (_h2m : 2 * m ≤ n), True :=
  ⟨6, 3, by omega, by omega, by omega, trivial⟩

theorem claim_q721_direct_all_ranks_ge_4_nonvacuous :
    ∃ (r : Nat), ∃ (_hr : 4 ≤ r), True :=
  ⟨4, by omega, trivial⟩

theorem claim_shattered_characterization_nonvacuous :
    ∃ (n m k : Nat), ∃ (_hm : 1 ≤ m), ∃ (_h2m : 2 * m ≤ n),
      ∃ (x : Fin n), ∃ (_hx : x.val + 1 = n),
      ∃ (_P : Fin k → Pair n), True :=
  ⟨6, 3, 0, by omega, by omega, ⟨5, by decide⟩, rfl, fun r => Fin.elim0 r, trivial⟩

theorem claim_vc_m1_nonvacuous :
    ∃ (n d : Nat), ∃ (_hn : 2 ≤ n), ∃ (_hd : d + 1 = n), True :=
  ⟨4, 3, by omega, by omega, trivial⟩

theorem claim_shattered_not_matroid_nonvacuous :
    ∃ (n m a b : Nat), ∃ (_hm : 3 ≤ m), ∃ (_h2m : 2 * m ≤ n),
      ∃ (_ha : a + m = n), ∃ (_hb : b = a + 1), True :=
  ⟨6, 3, 3, 4, by omega, by omega, by omega, by omega, trivial⟩

theorem claim_knauer_marc_minor_nonvacuous :
    ∃ (n m N kp kn : Nat), ∃ (_hm : 3 ≤ m), ∃ (_h2m : 2 * m ≤ n),
      ∃ (_hkp : kp + 3 = m), ∃ (_hkn : kn + 2 = m), ∃ (_hN : kp + kn + N + 1 = n), True :=
  ⟨6, 3, 4, 0, 1, by omega, by omega, by omega, by omega, by omega, trivial⟩

theorem claim_exists_tope_fin_nonvacuous :
    ∃ (k : Nat), ∃ (L : (Fin k → Sign) → Prop), ∃ (_hL : IsOrientedMatroid L), True :=
  ⟨2, parallelOM2, claim4_restriction_and_repaired_contraction.2.2.1, trivial⟩

-- 37. fact
theorem sanity_fact_pos : fact 5 = 120 := rfl

theorem sanity_fact_neg : fact 5 ≠ 100 := by decide

-- 38. ParallelIn
theorem sanity_parallelIn_pos :
    ParallelIn (TopeSet (InWindow 4 1))
      ⟨⟨0, by decide⟩, ⟨1, by decide⟩, by decide⟩
      ⟨⟨0, by decide⟩, ⟨1, by decide⟩, by decide⟩ :=
  Or.inl fun _ _ => rfl

theorem sanity_parallelIn_neg :
    ¬ ParallelIn (TopeSet (InWindow 4 1))
      ⟨⟨0, by decide⟩, ⟨1, by decide⟩, by decide⟩
      ⟨⟨0, by decide⟩, ⟨2, by decide⟩, by decide⟩ := by
  intro h
  have heq := (claim_simple_allowable_graph_and_sweep_acycloid 4 1 (by omega) (by omega) (by omega)).2.1.2.2 _ _ h
  have hv := congrArg (fun p : Pair 4 => p.snd.val) heq
  dsimp at hv
  omega

-- 39. IsAcycloid
theorem sanity_isAcycloid_pos : IsAcycloid (TopeSet (InWindow 4 1)) :=
  (claim_simple_allowable_graph_and_sweep_acycloid 4 1 (by omega) (by omega) (by omega)).2.1.1

theorem sanity_isAcycloid_neg : ¬ IsAcycloid (fun _ : Fin 1 → Sign => False) :=
  fun h => h.1.elim fun _ hx => hx

-- 40. IsSimpleAcycloid
theorem sanity_isSimpleAcycloid_pos : IsSimpleAcycloid (TopeSet (InWindow 4 1)) :=
  (claim_simple_allowable_graph_and_sweep_acycloid 4 1 (by omega) (by omega) (by omega)).2.1

theorem sanity_isSimpleAcycloid_neg : ¬ IsSimpleAcycloid (fun _ : Fin 1 → Sign => False) :=
  fun h => h.1.1.elim fun _ hx => hx

-- 41. OrthTriplePPM
theorem sanity_orthTriplePPM_pos : OrthTriplePPM Sign.pos Sign.pos Sign.pos :=
  Or.inr ⟨Or.inl rfl, Or.inr (Or.inr rfl)⟩

theorem sanity_orthTriplePPM_neg : ¬ OrthTriplePPM Sign.pos Sign.pos Sign.neg := by
  rintro (⟨h, _, _⟩ | ⟨_, h | h | h⟩) <;> cases h

-- 42. unorderedPair
theorem sanity_unorderedPair_pos :
    (unorderedPair (⟨2, by decide⟩ : Fin 3) ⟨0, by decide⟩ (by decide)).fst = ⟨0, by decide⟩ := rfl

theorem sanity_unorderedPair_neg :
    (unorderedPair (⟨2, by decide⟩ : Fin 3) ⟨0, by decide⟩ (by decide)).fst ≠ ⟨2, by decide⟩ := by
  decide

-- 43. IsSweepAcycloid
theorem sanity_isSweepAcycloid_pos : IsSweepAcycloid (TopeSet (InWindow 4 1)) :=
  (claim_simple_allowable_graph_and_sweep_acycloid 4 1 (by omega) (by omega) (by omega)).2.2

theorem sanity_isSweepAcycloid_neg : ¬ IsSweepAcycloid (fun _ : Pair 4 → Sign => False) :=
  fun h => h.1.1.elim fun _ hx => hx

-- 44. AdjSwapFlips
theorem sanity_adjSwapFlips_pos :
    ∃ σ μ : Perm 4, AdjSwapFlips σ μ ⟨⟨0, by decide⟩, ⟨1, by decide⟩, by decide⟩ := by
  rcases (claim2_isometric_simple_sweep_acycloid 4 1 (by omega) (by omega) (by omega)).2.2.1
      ⟨⟨0, by decide⟩, ⟨1, by decide⟩, by decide⟩ with ⟨σ, μ, _, _, hadj, hdiff, hsame⟩
  exact ⟨σ, μ, hadj, hdiff, hsame⟩

theorem sanity_adjSwapFlips_neg :
    ¬ AdjSwapFlips (Perm.id 3) (Perm.id 3) ⟨⟨0, by decide⟩, ⟨1, by decide⟩, by decide⟩ :=
  fun h => h.2.1 rfl

-- 45. SimpleAllowableSeq
theorem sanity_simpleAllowableSeq_pos :
    SimpleAllowableSeq (InWindow 4 1) (fun _ => False) (Perm.id 4) (Perm.id 4) := by
  apply SimpleAllowableSeq.nil
  intro x hx
  have hx3 : x = ⟨3, by decide⟩ := Fin.ext (by dsimp; omega)
  subst hx3; dsimp [Perm.id]; omega

theorem sanity_simpleAllowableSeq_neg :
    ¬ ∃ used : Pair 3 → Prop,
      SimpleAllowableSeq (fun _ : Perm 3 => False) used (Perm.id 3) (Perm.id 3) := by
  rintro ⟨used, h⟩
  cases h with
  | nil hs => exact hs
  | cons hs _ _ _ => exact hs

-- 46. IsSimpleAllowableGraph
theorem sanity_isSimpleAllowableGraph_pos : IsSimpleAllowableGraph (InWindow 4 1) :=
  (claim_simple_allowable_graph_and_sweep_acycloid 4 1 (by omega) (by omega) (by omega)).1

theorem sanity_isSimpleAllowableGraph_neg : ¬ IsSimpleAllowableGraph (fun _ : Perm 3 => False) :=
  fun h => h.1.elim fun _ hs => hs

-- 47. existsFinBool
theorem sanity_existsFinBool_pos : existsFinBool 2 (fun i => i.val == 1) = true := rfl

theorem sanity_existsFinBool_neg : existsFinBool 2 (fun _ => false) ≠ true := by decide

-- 48. graphAdjBool
theorem sanity_graphAdjBool_pos :
    graphAdjBool (fun _ : Fin 1 => (⟨⟨0, by decide⟩, ⟨1, by decide⟩, by decide⟩ : Pair 3))
      ⟨0, by decide⟩ ⟨1, by decide⟩ = true := rfl

theorem sanity_graphAdjBool_neg :
    graphAdjBool (fun _ : Fin 1 => (⟨⟨0, by decide⟩, ⟨1, by decide⟩, by decide⟩ : Pair 3))
      ⟨0, by decide⟩ ⟨2, by decide⟩ ≠ true := by decide

-- 49. graphReachSteps
theorem sanity_graphReachSteps_pos :
    graphReachSteps (fun _ : Fin 1 => (⟨⟨0, by decide⟩, ⟨1, by decide⟩, by decide⟩ : Pair 3))
      1 ⟨0, by decide⟩ ⟨1, by decide⟩ = true := rfl

theorem sanity_graphReachSteps_neg :
    graphReachSteps (fun _ : Fin 1 => (⟨⟨0, by decide⟩, ⟨1, by decide⟩, by decide⟩ : Pair 3))
      1 ⟨0, by decide⟩ ⟨2, by decide⟩ ≠ true := by decide

-- 50. compSize
theorem sanity_compSize_pos :
    compSize (fun _ : Fin 1 => (⟨⟨0, by decide⟩, ⟨1, by decide⟩, by decide⟩ : Pair 3))
      ⟨0, by decide⟩ = 2 := rfl

theorem sanity_compSize_neg :
    compSize (fun _ : Fin 1 => (⟨⟨0, by decide⟩, ⟨1, by decide⟩, by decide⟩ : Pair 3))
      ⟨2, by decide⟩ ≠ 2 := by decide

-- 51. GraphPathAvoid
theorem sanity_graphPathAvoid_pos :
    GraphPathAvoid (fun _ : Fin 1 => (⟨⟨0, by decide⟩, ⟨1, by decide⟩, by decide⟩ : Pair 3))
      ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩ :=
  GraphPathAvoid.refl _

theorem sanity_graphPathAvoid_neg :
    ¬ GraphPathAvoid (fun _ : Fin 1 => (⟨⟨0, by decide⟩, ⟨1, by decide⟩, by decide⟩ : Pair 3))
      ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩ := by
  intro h
  cases h with
  | step r hne _ _ =>
    exact hne (Fin.ext (by have := r.isLt; dsimp; omega))

-- 52. IsForest
theorem sanity_isForest_pos :
    IsForest (fun _ : Fin 1 => (⟨⟨0, by decide⟩, ⟨1, by decide⟩, by decide⟩ : Pair 3)) := by
  intro r h
  have hr : r = ⟨0, by decide⟩ := Fin.ext (by have := r.isLt; dsimp; omega)
  subst hr
  cases h with
  | step r' hne _ _ =>
    exact hne (Fin.ext (by have := r'.isLt; dsimp; omega))

theorem sanity_isForest_neg :
    ¬ IsForest (fun _ : Fin 2 => (⟨⟨0, by decide⟩, ⟨1, by decide⟩, by decide⟩ : Pair 3)) :=
  fun hf =>
    hf ⟨0, by decide⟩
      (GraphPathAvoid.step ⟨1, by decide⟩ (by decide) (Or.inl ⟨rfl, rfl⟩) (GraphPathAvoid.refl _))

-- 53. appendPair
theorem sanity_appendPair_pos :
    appendPair (fun _ : Fin 1 => (⟨⟨0, by decide⟩, ⟨1, by decide⟩, by decide⟩ : Pair 3))
      ⟨⟨1, by decide⟩, ⟨2, by decide⟩, by decide⟩ ⟨1, by decide⟩ =
      ⟨⟨1, by decide⟩, ⟨2, by decide⟩, by decide⟩ := rfl

theorem sanity_appendPair_neg :
    appendPair (fun _ : Fin 1 => (⟨⟨0, by decide⟩, ⟨1, by decide⟩, by decide⟩ : Pair 3))
      ⟨⟨1, by decide⟩, ⟨2, by decide⟩, by decide⟩ ⟨0, by decide⟩ ≠
      ⟨⟨1, by decide⟩, ⟨2, by decide⟩, by decide⟩ := by
  intro h
  have hv := congrArg (fun p : Pair 3 => p.fst.val) h
  dsimp [appendPair] at hv
  omega

-- 54. IsKnauerMarcQmm
theorem sanity_isKnauerMarcQmm_pos :
    IsKnauerMarcQmm 4 (fun i : Fin 4 => if i.val < 2 then Sign.pos else Sign.neg) := by
  refine ⟨fun i => by by_cases h : i.val < 2 <;> simp [h], by decide, by decide⟩

theorem sanity_isKnauerMarcQmm_neg :
    ¬ IsKnauerMarcQmm 4 (fun _ : Fin 4 => Sign.pos) :=
  fun ⟨_, _, hle⟩ => by revert hle; decide

end SweepAcycloid
