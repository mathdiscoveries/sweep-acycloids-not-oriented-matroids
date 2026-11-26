/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Authors: Tyler B. Hughes
-/
module

public import SweepAcycloid.OrientedMatroid

/-!
# Tamura's Non-Matroidal Acycloid `C_0` Inside `T_{W(6, 3)}` (Claim 7)

Proves `claim7_tamura_c0_band63_impl`: the restriction of `T_{W(6, 3)}` to the five star
pairs `(i, 5)` equals the band `[2, 3]` on `Fin 5` and equals the tope set of Tamura's
5-element non-matroidal acycloid `C_0` (Handa 1993, Proposition 7.7 [to check]) after reorienting
coordinate `2` (1-based element `3`).
-/

@[expose] public section

namespace SweepAcycloid

/-- **Claim 7:** For `(n, m) = (6, 3)`, the restriction of `T_{W(6, 3)}` to the five star
pairs `(i, 5)` equals the band `[2, 3]` on `Fin 5` and equals Tamura's `C_0` topes
after reorienting coordinate `2`. -/
theorem claim7_tamura_c0_band63_impl :
    ∀ v : Fin 5 → Sign,
      ((∃ σ : Perm 6, InWindow 6 3 σ ∧ ∀ i : Fin 5, v i = signVec σ (starPair6 i)) ↔
        (IsFullSupport v ∧
          (sumFin 5 (fun i => if v i = Sign.pos then 1 else 0) = 2 ∨
           sumFin 5 (fun i => if v i = Sign.pos then 1 else 0) = 3))) ∧
      ((∃ σ : Perm 6, InWindow 6 3 σ ∧ ∀ i : Fin 5, v i = signVec σ (starPair6 i)) ↔
        IsTamuraC0Tope (reorientAt2 v)) := by
  intro v
  -- First equivalence comes directly from star_restriction_eq_band 6 3
  have hband : (∃ σ : Perm 6, InWindow 6 3 σ ∧ ∀ i : Fin 5, v i = signVec σ (starPair6 i)) ↔
      (IsFullSupport v ∧
        (sumFin 5 (fun i => if v i = Sign.pos then 1 else 0) = 2 ∨
         sumFin 5 (fun i => if v i = Sign.pos then 1 else 0) = 3)) := by
    have h := star_restriction_eq_band 6 3 (by omega) (by omega) v
    dsimp [IsBand, plusCount] at h
    have hband' : (∃ σ : Perm 6, InWindow 6 3 σ ∧ ∀ i : Fin 5, v i = signVec σ (starPair6 i)) ↔
        IsFullSupport v ∧
          (2 ≤ sumFin 5 (fun i => if v i = Sign.pos then 1 else 0)) ∧
          (sumFin 5 (fun i => if v i = Sign.pos then 1 else 0) ≤ 3) := h
    rw [hband']
    constructor
    · rintro ⟨hf, hge, hle⟩; exact ⟨hf, by omega⟩
    · rintro ⟨hf, h2 | h3⟩ <;> exact ⟨hf, by omega, by omega⟩
  refine ⟨hband, ?_⟩
  rw [hband]
  -- Now prove band [2, 3] on Fin 5 ↔ IsTamuraC0Tope (reorientAt2 v)
  -- Key observation: Conforms (tamuraC0Circuit c) (reorientAt2 v) ↔ ∀ i ≠ c, v i = Sign.pos
  have hconf_pos : ∀ c : Fin 5,
      Conforms (tamuraC0Circuit c) (reorientAt2 v) ↔ ∀ i : Fin 5, i ≠ c → v i = Sign.pos := by
    intro c
    constructor
    · intro hconf i hic
      have h := hconf i
      dsimp [tamuraC0Circuit, reorientAt2] at h
      simp only [hic, ite_false] at h
      by_cases h2 : i.val = 2
      · simp only [h2, ite_true] at h
        rcases h with hz | heq
        · cases hz
        · cases hv : v i <;> simp [hv, Sign.negate] at heq ⊢
      · simp only [h2, ite_false] at h
        rcases h with hz | heq
        · cases hz
        · exact heq.symm
    · intro hall i
      dsimp [tamuraC0Circuit, reorientAt2]
      by_cases hic : i = c
      · left; simp [hic]
      · right
        simp only [hic, ite_false]
        have hvi := hall i hic
        by_cases h2 : i.val = 2 <;> simp [h2, hvi, Sign.negate]
  have hconf_neg : ∀ c : Fin 5,
      Conforms (fun i => (tamuraC0Circuit c i).negate) (reorientAt2 v) ↔
        ∀ i : Fin 5, i ≠ c → v i = Sign.neg := by
    intro c
    constructor
    · intro hconf i hic
      have h := hconf i
      dsimp [tamuraC0Circuit, reorientAt2] at h
      simp only [hic, ite_false] at h
      by_cases h2 : i.val = 2
      · simp only [h2, ite_true, Sign.negate] at h
        rcases h with hz | heq
        · cases hz
        · cases hv : v i <;> simp [hv] at heq ⊢
      · simp only [h2, ite_false, Sign.negate] at h
        rcases h with hz | heq
        · cases hz
        · exact heq.symm
    · intro hall i
      dsimp [tamuraC0Circuit, reorientAt2]
      by_cases hic : i = c
      · left; simp [hic, Sign.negate]
      · right
        simp only [hic, ite_false]
        have hvi := hall i hic
        by_cases h2 : i.val = 2 <;> simp [h2, hvi, Sign.negate]
  have hfull_reor : IsFullSupport (reorientAt2 v) ↔ IsFullSupport v := by
    constructor
    · intro hf i
      have h := hf i
      dsimp [reorientAt2] at h
      by_cases h2 : i.val = 2
      · simp only [h2, ite_true] at h
        cases hv : v i <;> simp [hv, Sign.negate] at h ⊢
      · simp only [h2, ite_false] at h; exact h
    · intro hf i
      dsimp [reorientAt2]
      by_cases h2 : i.val = 2
      · simp only [h2, ite_true]
        have := hf i
        cases hv : v i <;> simp [hv, Sign.negate] at this ⊢
      · simp only [h2, ite_false]; exact hf i
  -- Unroll the 5-element sum on Fin 5 explicitly!
  let i0 : Fin 5 := ⟨0, by decide⟩
  let i1 : Fin 5 := ⟨1, by decide⟩
  let i2 : Fin 5 := ⟨2, by decide⟩
  let i3 : Fin 5 := ⟨3, by decide⟩
  let i4 : Fin 5 := ⟨4, by decide⟩
  have hfin5 : ∀ i : Fin 5, i = i0 ∨ i = i1 ∨ i = i2 ∨ i = i3 ∨ i = i4 := by
    intro ⟨a, ha⟩
    have : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl <;> simp [i0, i1, i2, i3, i4]
  have hsum5 : sumFin 5 (fun i => if v i = Sign.pos then 1 else 0) =
      (if v i4 = Sign.pos then 1 else 0) + (if v i3 = Sign.pos then 1 else 0) +
      (if v i2 = Sign.pos then 1 else 0) + (if v i1 = Sign.pos then 1 else 0) +
      (if v i0 = Sign.pos then 1 else 0) := by
    simp only [sumFin, i0, i1, i2, i3, i4]; omega
  unfold IsTamuraC0Tope
  rw [hfull_reor]
  constructor
  · rintro ⟨hf, hcnt⟩
    refine ⟨hf, ?_⟩
    intro c
    rw [hconf_pos c, hconf_neg c]
    constructor
    · intro hall
      -- At least 4 coordinates are pos, contradicting sum ∈ {2, 3}
      rcases hfin5 c with rfl | rfl | rfl | rfl | rfl
      · have h1 := hall i1 (by decide); have h2 := hall i2 (by decide)
        have h3 := hall i3 (by decide); have h4 := hall i4 (by decide)
        rw [hsum5, h1, h2, h3, h4] at hcnt; simp at hcnt; omega
      · have h0 := hall i0 (by decide); have h2 := hall i2 (by decide)
        have h3 := hall i3 (by decide); have h4 := hall i4 (by decide)
        rw [hsum5, h0, h2, h3, h4] at hcnt; simp at hcnt; omega
      · have h0 := hall i0 (by decide); have h1 := hall i1 (by decide)
        have h3 := hall i3 (by decide); have h4 := hall i4 (by decide)
        rw [hsum5, h0, h1, h3, h4] at hcnt; simp at hcnt; omega
      · have h0 := hall i0 (by decide); have h1 := hall i1 (by decide)
        have h2 := hall i2 (by decide); have h4 := hall i4 (by decide)
        rw [hsum5, h0, h1, h2, h4] at hcnt; simp at hcnt; try omega
      · have h0 := hall i0 (by decide); have h1 := hall i1 (by decide)
        have h2 := hall i2 (by decide); have h3 := hall i3 (by decide)
        rw [hsum5, h0, h1, h2, h3] at hcnt; simp at hcnt; try omega
    · intro hall
      -- At least 4 coordinates are neg, so sum ≤ 1, contradicting sum ∈ {2, 3}
      rcases hfin5 c with rfl | rfl | rfl | rfl | rfl
      · have h1 := hall i1 (by decide); have h2 := hall i2 (by decide)
        have h3 := hall i3 (by decide); have h4 := hall i4 (by decide)
        rw [hsum5, h1, h2, h3, h4] at hcnt
        by_cases h0 : v i0 = Sign.pos <;> simp [h0] at hcnt
      · have h0 := hall i0 (by decide); have h2 := hall i2 (by decide)
        have h3 := hall i3 (by decide); have h4 := hall i4 (by decide)
        rw [hsum5, h0, h2, h3, h4] at hcnt
        by_cases h1 : v i1 = Sign.pos <;> simp [h1] at hcnt
      · have h0 := hall i0 (by decide); have h1 := hall i1 (by decide)
        have h3 := hall i3 (by decide); have h4 := hall i4 (by decide)
        rw [hsum5, h0, h1, h3, h4] at hcnt
        by_cases h2 : v i2 = Sign.pos <;> simp [h2] at hcnt
      · have h0 := hall i0 (by decide); have h1 := hall i1 (by decide)
        have h2 := hall i2 (by decide); have h4 := hall i4 (by decide)
        rw [hsum5, h0, h1, h2, h4] at hcnt
        by_cases h3 : v i3 = Sign.pos <;> simp [h3] at hcnt
      · have h0 := hall i0 (by decide); have h1 := hall i1 (by decide)
        have h2 := hall i2 (by decide); have h3 := hall i3 (by decide)
        rw [hsum5, h0, h1, h2, h3] at hcnt
        by_cases h4 : v i4 = Sign.pos <;> simp [h4] at hcnt
  · rintro ⟨hf, hno⟩
    refine ⟨hf, ?_⟩
    rw [hsum5]
    -- Case split on each of the 5 coordinates (each is pos or neg by hf)
    have h0 := hf i0; have h1 := hf i1; have h2 := hf i2; have h3 := hf i3; have h4 := hf i4
    have hno' : ∀ c : Fin 5, (¬ ∀ i : Fin 5, i ≠ c → v i = Sign.pos) ∧
        (¬ ∀ i : Fin 5, i ≠ c → v i = Sign.neg) := fun c => by
      have hc := hno c; rw [hconf_pos c, hconf_neg c] at hc; exact hc
    cases hv0 : v i0 <;> cases hv1 : v i1 <;> cases hv2 : v i2 <;>
      cases hv3 : v i3 <;> cases hv4 : v i4
    all_goals
      try (simp [hv0] at h0)
      try (simp [hv1] at h1)
      try (simp [hv2] at h2)
      try (simp [hv3] at h3)
      try (simp [hv4] at h4)
      try (left; rfl)
      try (right; rfl)
      -- Remaining 12 cases have weight 0, 1, 4, or 5 -> contradict hno' at the unique minority coord (or i0)
      try (exfalso; apply (hno' i0).1; intro i hi; rcases hfin5 i with rfl | rfl | rfl | rfl | rfl <;> first | exact absurd rfl hi | assumption)
      try (exfalso; apply (hno' i1).1; intro i hi; rcases hfin5 i with rfl | rfl | rfl | rfl | rfl <;> first | exact absurd rfl hi | assumption)
      try (exfalso; apply (hno' i2).1; intro i hi; rcases hfin5 i with rfl | rfl | rfl | rfl | rfl <;> first | exact absurd rfl hi | assumption)
      try (exfalso; apply (hno' i3).1; intro i hi; rcases hfin5 i with rfl | rfl | rfl | rfl | rfl <;> first | exact absurd rfl hi | assumption)
      try (exfalso; apply (hno' i4).1; intro i hi; rcases hfin5 i with rfl | rfl | rfl | rfl | rfl <;> first | exact absurd rfl hi | assumption)
      try (exfalso; apply (hno' i0).2; intro i hi; rcases hfin5 i with rfl | rfl | rfl | rfl | rfl <;> first | exact absurd rfl hi | assumption)
      try (exfalso; apply (hno' i1).2; intro i hi; rcases hfin5 i with rfl | rfl | rfl | rfl | rfl <;> first | exact absurd rfl hi | assumption)
      try (exfalso; apply (hno' i2).2; intro i hi; rcases hfin5 i with rfl | rfl | rfl | rfl | rfl <;> first | exact absurd rfl hi | assumption)
      try (exfalso; apply (hno' i3).2; intro i hi; rcases hfin5 i with rfl | rfl | rfl | rfl | rfl <;> first | exact absurd rfl hi | assumption)
      try (exfalso; apply (hno' i4).2; intro i hi; rcases hfin5 i with rfl | rfl | rfl | rfl | rfl <;> first | exact absurd rfl hi | assumption)

end SweepAcycloid
