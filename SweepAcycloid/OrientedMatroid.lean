/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Authors: Tyler B. Hughes
-/
module

public import SweepAcycloid.PermBase

/-!
# Oriented Matroid Minors and Non-Matroidality of `W(n, m)` (Claims 4 and 5)

Proves `claim4_restriction_and_repaired_contraction_impl` and `claim5_not_oriented_matroid_impl`
in pure core Lean 4 via the repaired restriction-contraction chain down to the constant-weight
band `B(2k, k, k)` (`k = m - 1 ≥ 2`) and a direct `(V3)` contradiction.
-/

@[expose] public section

namespace SweepAcycloid

/-! ### Helper Lemmas for Oriented Matroids -/

theorem sign_negate_invol (s : Sign) : s.negate.negate = s := by
  cases s <;> rfl

theorem sign_comp_full {a b : Sign} (h : a ≠ Sign.zero) : a.comp b = a := by
  cases a with
  | zero => exact absurd rfl h
  | pos => rfl
  | neg => rfl

theorem isTope_of_fullSupport {E : Type} {L : (E → Sign) → Prop} {T : E → Sign}
    (hT : L T) (hfull : IsFullSupport T) : IsTope L T := by
  refine ⟨hT, ?_⟩
  intro U _ hconf
  funext e
  rcases hconf e with hz | heq
  · exact absurd hz (hfull e)
  · exact heq.symm

theorem restrictOM_isOM {E F : Type} {L : (E → Sign) → Prop} (ι : F → E)
    (hL : IsOrientedMatroid L) : IsOrientedMatroid (RestrictOM L ι) := by
  rcases hL with ⟨hV0, hV1, hV2, hV3⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact ⟨fun _ => Sign.zero, hV0, fun _ => rfl⟩
  · rintro Y ⟨X, hX, hYX⟩
    refine ⟨fun e => (X e).negate, hV1 X hX, fun f => by dsimp; rw [hYX f]⟩
  · rintro Y1 Y2 ⟨X1, hX1, h1⟩ ⟨X2, hX2, h2⟩
    refine ⟨fun e => (X1 e).comp (X2 e), hV2 X1 X2 hX1 hX2, fun f => by dsimp; rw [h1 f, h2 f]⟩
  · rintro Y1 Y2 ⟨X1, hX1, h1⟩ ⟨X2, hX2, h2⟩ e he1 he2
    have hX1e : X1 (ι e) = Sign.pos := by rw [← h1 e]; exact he1
    have hX2e : X2 (ι e) = Sign.neg := by rw [← h2 e]; exact he2
    rcases hV3 X1 X2 hX1 hX2 (ι e) hX1e hX2e with ⟨Z, hZ, hZe, hZf⟩
    refine ⟨fun f => Z (ι f), ⟨Z, hZ, fun _ => rfl⟩, hZe, ?_⟩
    intro f hnp1 hnp2
    rw [h1 f, h2 f]
    apply hZf (ι f)
    · rw [← h1 f, ← h2 f]; exact hnp1
    · rw [← h1 f, ← h2 f]; exact hnp2

theorem restrictOM_topes {E F : Type} {L : (E → Sign) → Prop} (ι : F → E)
    (hL : IsOrientedMatroid L)
    (hfull : ∀ T : E → Sign, IsTope L T → IsFullSupport T)
    (hex : ∃ T : E → Sign, IsTope L T) :
    ∀ Y : F → Sign, IsTope (RestrictOM L ι) Y ↔
      ∃ T : E → Sign, IsTope L T ∧ ∀ f : F, Y f = T (ι f) := by
  rcases hL with ⟨_, _, hV2, _⟩
  rcases hex with ⟨T0, hT0⟩
  have hT0full : IsFullSupport T0 := hfull T0 hT0
  intro Y
  constructor
  · rintro ⟨⟨X, hX, hYX⟩, hmax⟩
    let T : E → Sign := fun e => (X e).comp (T0 e)
    have hTL : L T := hV2 X T0 hX hT0.1
    have hTfull : IsFullSupport T := by
      intro e
      dsimp [T]
      cases X e with
      | zero => exact hT0full e
      | pos => intro h; cases h
      | neg => intro h; cases h
    have hTtope : IsTope L T := isTope_of_fullSupport hTL hTfull
    let U : F → Sign := fun f => T (ι f)
    have hUL : RestrictOM L ι U := ⟨T, hTL, fun _ => rfl⟩
    have hconf : Conforms Y U := by
      intro f
      dsimp [U, T]
      rw [hYX f]
      cases X (ι f) <;> simp [Sign.comp]
    have hUY : U = Y := hmax U hUL hconf
    refine ⟨T, hTtope, ?_⟩
    intro f
    exact (congrFun hUY f).symm
  · rintro ⟨T, hT, hYT⟩
    have hYfull : IsFullSupport Y := fun f => by rw [hYT f]; exact hfull T hT (ι f)
    exact isTope_of_fullSupport ⟨T, hT.1, hYT⟩ hYfull

theorem contractOM_isOM {E : Type} {L : (E → Sign) → Prop} (e : E)
    (hL : IsOrientedMatroid L) : IsOrientedMatroid (ContractOM L e) := by
  rcases hL with ⟨hV0, hV1, hV2, hV3⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact ⟨fun _ => Sign.zero, hV0, rfl, fun _ => rfl⟩
  · rintro Y ⟨X, hX, hXe, hYX⟩
    refine ⟨fun g => (X g).negate, hV1 X hX, by dsimp; rw [hXe]; rfl, fun f => by dsimp; rw [hYX f]⟩
  · rintro Y1 Y2 ⟨X1, hX1, h1e, h1⟩ ⟨X2, hX2, h2e, h2⟩
    refine ⟨fun g => (X1 g).comp (X2 g), hV2 X1 X2 hX1 hX2,
      by dsimp; rw [h1e, h2e]; rfl, fun f => by dsimp; rw [h1 f, h2 f]⟩
  · rintro Y1 Y2 ⟨X1, hX1, h1e, h1⟩ ⟨X2, hX2, h2e, h2⟩ f hf1 hf2
    have hX1f : X1 f.val = Sign.pos := by rw [← h1 f]; exact hf1
    have hX2f : X2 f.val = Sign.neg := by rw [← h2 f]; exact hf2
    rcases hV3 X1 X2 hX1 hX2 f.val hX1f hX2f with ⟨Z, hZ, hZf, hZg⟩
    have hZe : Z e = Sign.zero := by
      have := hZg e (by rw [h1e]; intro h; cases h.1) (by rw [h1e]; intro h; cases h.1)
      rw [h1e, h2e] at this; exact this
    refine ⟨fun g => Z g.val, ⟨Z, hZ, hZe, fun _ => rfl⟩, hZf, ?_⟩
    intro g hnp1 hnp2
    rw [h1 g, h2 g]
    apply hZg g.val
    · rw [← h1 g, ← h2 g]; exact hnp1
    · rw [← h1 g, ← h2 g]; exact hnp2

theorem contractOM_topes {E : Type} [DecidableEq E] {L : (E → Sign) → Prop} (e : E)
    (hL : IsOrientedMatroid L)
    (hfull : ∀ T : E → Sign, IsTope L T → IsFullSupport T)
    (hS : ∃ Y0 : {f : E // f ≠ e} → Sign,
      IsTope L (extendAt e Sign.pos Y0) ∧ IsTope L (extendAt e Sign.neg Y0)) :
    ∀ Y : {f : E // f ≠ e} → Sign, IsTope (ContractOM L e) Y ↔
      (IsTope L (extendAt e Sign.pos Y) ∧ IsTope L (extendAt e Sign.neg Y)) := by
  have hCL := contractOM_isOM e hL
  rcases hL with ⟨_, _, hV2, hV3⟩
  rcases hS with ⟨Y0, hY0p, hY0n⟩
  have hY0full : IsFullSupport Y0 := by
    intro f
    have := hfull _ hY0p f.val
    dsimp [extendAt] at this
    simp only [f.property, dite_false] at this
    exact this
  -- Helper: from (Y, +) and (Y, -) in L, (Y, 0) is in L
  have hzero_of_pm : ∀ Y : {f : E // f ≠ e} → Sign,
      L (extendAt e Sign.pos Y) → L (extendAt e Sign.neg Y) →
      L (extendAt e Sign.zero Y) := by
    intro Y hp hn
    have hpe : extendAt e Sign.pos Y e = Sign.pos := by simp [extendAt]
    have hne : extendAt e Sign.neg Y e = Sign.neg := by simp [extendAt]
    rcases hV3 _ _ hp hn e hpe hne with ⟨Z, hZ, hZe, hZf⟩
    have hZeq : Z = extendAt e Sign.zero Y := by
      funext g
      dsimp [extendAt]
      by_cases hg : g = e
      · subst hg; simp only [dite_true]; exact hZe
      · simp only [hg, dite_false]
        have h1 : extendAt e Sign.pos Y g = Y ⟨g, hg⟩ := by simp [extendAt, hg]
        have h2 : extendAt e Sign.neg Y g = Y ⟨g, hg⟩ := by simp [extendAt, hg]
        have h3 := hZf g (by rw [h1, h2]; intro h; rw [h.1] at h; cases h.2)
                         (by rw [h1, h2]; intro h; rw [h.1] at h; cases h.2)
        rw [h1, h2] at h3
        cases hY : Y ⟨g, hg⟩ <;> simp [hY, Sign.comp] at h3 ⊢ <;> exact h3
    rw [← hZeq]; exact hZ
  have hY0inC : ContractOM L e Y0 := by
    refine ⟨extendAt e Sign.zero Y0, hzero_of_pm Y0 hY0p.1 hY0n.1, by simp [extendAt], ?_⟩
    intro f; simp [extendAt, f.property]
  intro Y
  constructor
  · rintro ⟨⟨X, hX, hXe, hYX⟩, hmax⟩
    -- First show Y has full support via composition with Y0 in ContractOM L e
    let U : {f : E // f ≠ e} → Sign := fun f => (Y f).comp (Y0 f)
    have hUC : ContractOM L e U := hCL.2.2.1 Y Y0 ⟨X, hX, hXe, hYX⟩ hY0inC
    have hconf : Conforms Y U := fun f => by
      dsimp [U]; cases Y f <;> simp [Sign.comp]
    have hUY : U = Y := hmax U hUC hconf
    have hYfull : IsFullSupport Y := by
      intro f
      rw [← congrFun hUY f]
      dsimp [U]
      cases Y f with
      | zero => exact hY0full f
      | pos => intro h; cases h
      | neg => intro h; cases h
    -- Compose X with (Y0, +) and (Y0, -)
    have hXp : (fun g => (X g).comp (extendAt e Sign.pos Y0 g)) = extendAt e Sign.pos Y := by
      funext g
      dsimp [extendAt]
      by_cases hg : g = e
      · subst hg; simp only [hXe]; rfl
      · simp only [hg, dite_false, ← hYX ⟨g, hg⟩]
        exact sign_comp_full (hYfull ⟨g, hg⟩)
    have hXn : (fun g => (X g).comp (extendAt e Sign.neg Y0 g)) = extendAt e Sign.neg Y := by
      funext g
      dsimp [extendAt]
      by_cases hg : g = e
      · subst hg; simp only [hXe]; rfl
      · simp only [hg, dite_false, ← hYX ⟨g, hg⟩]
        exact sign_comp_full (hYfull ⟨g, hg⟩)
    have hLp : L (extendAt e Sign.pos Y) := by rw [← hXp]; exact hV2 X _ hX hY0p.1
    have hLn : L (extendAt e Sign.neg Y) := by rw [← hXn]; exact hV2 X _ hX hY0n.1
    have hfp : IsFullSupport (extendAt e Sign.pos Y) := by
      intro g; dsimp [extendAt]; by_cases hg : g = e
      · simp only [hg, dite_true]; intro h; cases h
      · simp only [hg, dite_false]; exact hYfull ⟨g, hg⟩
    have hfn : IsFullSupport (extendAt e Sign.neg Y) := by
      intro g; dsimp [extendAt]; by_cases hg : g = e
      · simp only [hg, dite_true]; intro h; cases h
      · simp only [hg, dite_false]; exact hYfull ⟨g, hg⟩
    exact ⟨isTope_of_fullSupport hLp hfp, isTope_of_fullSupport hLn hfn⟩
  · rintro ⟨hp, hn⟩
    have hYfull : IsFullSupport Y := by
      intro f
      have := hfull _ hp f.val
      dsimp [extendAt] at this
      simp only [f.property, dite_false] at this
      exact this
    have hYC : ContractOM L e Y :=
      ⟨extendAt e Sign.zero Y, hzero_of_pm Y hp.1 hn.1, by simp [extendAt],
        fun f => by simp [extendAt, f.property]⟩
    exact isTope_of_fullSupport hYC hYfull

private theorem parallelOM2_counterexample :
    IsOrientedMatroid parallelOM2 ∧
    (∀ T : Fin 2 → Sign, IsTope parallelOM2 T → IsFullSupport T) ∧
    (∃ X : Fin 2 → Sign, parallelOM2 X ∧ X ⟨1, Nat.lt_succ_self 1⟩ ≠ Sign.zero) ∧
    (¬ ∃ Y : {f : Fin 2 // f ≠ ⟨1, Nat.lt_succ_self 1⟩} → Sign,
      IsTope parallelOM2 (extendAt ⟨1, Nat.lt_succ_self 1⟩ Sign.pos Y) ∧
      IsTope parallelOM2 (extendAt ⟨1, Nat.lt_succ_self 1⟩ Sign.neg Y)) ∧
    IsTope (ContractOM parallelOM2 ⟨1, Nat.lt_succ_self 1⟩) (fun _ => Sign.zero) := by
  have hfin2 : ∀ i : Fin 2, i = ⟨0, Nat.zero_lt_succ 1⟩ ∨ i = ⟨1, Nat.lt_succ_self 1⟩ := by
    intro ⟨v, hv⟩
    have : v = 0 ∨ v = 1 := by omega
    rcases this with rfl | rfl
    · left; rfl
    · right; rfl
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- IsOrientedMatroid parallelOM2
    refine ⟨Or.inl ⟨rfl, rfl⟩, ?_, ?_, ?_⟩
    · rintro X (⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩)
      · exact Or.inl ⟨by change (X _).negate = _; rw [h0]; rfl, by change (X _).negate = _; rw [h1]; rfl⟩
      · exact Or.inr (Or.inr ⟨by change (X _).negate = _; rw [h0]; rfl, by change (X _).negate = _; rw [h1]; rfl⟩)
      · exact Or.inr (Or.inl ⟨by change (X _).negate = _; rw [h0]; rfl, by change (X _).negate = _; rw [h1]; rfl⟩)
    · rintro X Y (⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩) (⟨k0, k1⟩ | ⟨k0, k1⟩ | ⟨k0, k1⟩)
      · exact Or.inl ⟨by change (X _).comp (Y _) = _; rw [h0, k0]; rfl, by change (X _).comp (Y _) = _; rw [h1, k1]; rfl⟩
      · exact Or.inr (Or.inl ⟨by change (X _).comp (Y _) = _; rw [h0, k0]; rfl, by change (X _).comp (Y _) = _; rw [h1, k1]; rfl⟩)
      · exact Or.inr (Or.inr ⟨by change (X _).comp (Y _) = _; rw [h0, k0]; rfl, by change (X _).comp (Y _) = _; rw [h1, k1]; rfl⟩)
      · exact Or.inr (Or.inl ⟨by change (X _).comp (Y _) = _; rw [h0]; rfl, by change (X _).comp (Y _) = _; rw [h1]; rfl⟩)
      · exact Or.inr (Or.inl ⟨by change (X _).comp (Y _) = _; rw [h0]; rfl, by change (X _).comp (Y _) = _; rw [h1]; rfl⟩)
      · exact Or.inr (Or.inl ⟨by change (X _).comp (Y _) = _; rw [h0]; rfl, by change (X _).comp (Y _) = _; rw [h1]; rfl⟩)
      · exact Or.inr (Or.inr ⟨by change (X _).comp (Y _) = _; rw [h0]; rfl, by change (X _).comp (Y _) = _; rw [h1]; rfl⟩)
      · exact Or.inr (Or.inr ⟨by change (X _).comp (Y _) = _; rw [h0]; rfl, by change (X _).comp (Y _) = _; rw [h1]; rfl⟩)
      · exact Or.inr (Or.inr ⟨by change (X _).comp (Y _) = _; rw [h0]; rfl, by change (X _).comp (Y _) = _; rw [h1]; rfl⟩)
    · rintro X Y hX hY e hXe hYe
      refine ⟨fun _ => Sign.zero, Or.inl ⟨rfl, rfl⟩, rfl, ?_⟩
      intro f hnp1 _
      -- Since X e = pos and Y e = neg, X must be ++ and Y must be --
      have hXp : X ⟨0, Nat.zero_lt_succ 1⟩ = Sign.pos ∧ X ⟨1, Nat.lt_succ_self 1⟩ = Sign.pos := by
        rcases hX with ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩
        · rcases hfin2 e with rfl | rfl
          · rw [h0] at hXe; cases hXe
          · rw [h1] at hXe; cases hXe
        · exact ⟨h0, h1⟩
        · rcases hfin2 e with rfl | rfl
          · rw [h0] at hXe; cases hXe
          · rw [h1] at hXe; cases hXe
      have hYn : Y ⟨0, Nat.zero_lt_succ 1⟩ = Sign.neg ∧ Y ⟨1, Nat.lt_succ_self 1⟩ = Sign.neg := by
        rcases hY with ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩
        · rcases hfin2 e with rfl | rfl
          · rw [h0] at hYe; cases hYe
          · rw [h1] at hYe; cases hYe
        · rcases hfin2 e with rfl | rfl
          · rw [h0] at hYe; cases hYe
          · rw [h1] at hYe; cases hYe
        · exact ⟨h0, h1⟩
      exfalso
      rcases hfin2 f with rfl | rfl
      · exact hnp1 ⟨hXp.1, hYn.1⟩
      · exact hnp1 ⟨hXp.2, hYn.2⟩
  · -- Full-support topes
    rintro T ⟨hTL, hmax⟩ e
    rcases hTL with ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩
    · exfalso
      have hU : parallelOM2 (fun _ => Sign.pos) := Or.inr (Or.inl ⟨rfl, rfl⟩)
      have hconf : Conforms T (fun _ => Sign.pos) := fun i => by
        rcases hfin2 i with rfl | rfl
        · exact Or.inl h0
        · exact Or.inl h1
      have heq := hmax _ hU hconf
      have h0' := congrFun heq ⟨0, Nat.zero_lt_succ 1⟩
      rw [h0] at h0'; cases h0'
    · rcases hfin2 e with rfl | rfl
      · rw [h0]; intro h; cases h
      · rw [h1]; intro h; cases h
    · rcases hfin2 e with rfl | rfl
      · rw [h0]; intro h; cases h
      · rw [h1]; intro h; cases h
  · -- Element 1 is not a loop
    exact ⟨fun _ => Sign.pos, Or.inr (Or.inl ⟨rfl, rfl⟩), fun h => by cases h⟩
  · -- S is empty
    rintro ⟨Y, ⟨hp, _⟩, ⟨hn, _⟩⟩
    have h0ne1 : (⟨0, Nat.zero_lt_succ 1⟩ : Fin 2) ≠ ⟨1, Nat.lt_succ_self 1⟩ := by
      intro h; have := congrArg Fin.val h; dsimp at this; omega
    have hp1 : extendAt (⟨1, Nat.lt_succ_self 1⟩ : Fin 2) Sign.pos Y ⟨1, Nat.lt_succ_self 1⟩ = Sign.pos := by
      simp [extendAt]
    have hn1 : extendAt (⟨1, Nat.lt_succ_self 1⟩ : Fin 2) Sign.neg Y ⟨1, Nat.lt_succ_self 1⟩ = Sign.neg := by
      simp [extendAt]
    have hp0 : extendAt (⟨1, Nat.lt_succ_self 1⟩ : Fin 2) Sign.pos Y ⟨0, Nat.zero_lt_succ 1⟩ = Sign.pos := by
      rcases hp with ⟨_, h1⟩ | ⟨h0, _⟩ | ⟨_, h1⟩
      · rw [hp1] at h1; cases h1
      · exact h0
      · rw [hp1] at h1; cases h1
    have hn0 : extendAt (⟨1, Nat.lt_succ_self 1⟩ : Fin 2) Sign.neg Y ⟨0, Nat.zero_lt_succ 1⟩ = Sign.neg := by
      rcases hn with ⟨_, h1⟩ | ⟨_, h1⟩ | ⟨h0, _⟩
      · rw [hn1] at h1; cases h1
      · rw [hn1] at h1; cases h1
      · exact h0
    simp only [extendAt, h0ne1, dite_false] at hp0 hn0
    rw [hp0] at hn0; cases hn0
  · -- (0) is a tope of parallelOM2 / 1
    refine ⟨⟨fun _ => Sign.zero, Or.inl ⟨rfl, rfl⟩, rfl, fun _ => rfl⟩, ?_⟩
    rintro U ⟨X, hX, hX1, hUX⟩ _
    funext f
    have hX0 : X ⟨0, Nat.zero_lt_succ 1⟩ = Sign.zero := by
      rcases hX with ⟨h0, _⟩ | ⟨_, h1⟩ | ⟨_, h1⟩
      · exact h0
      · rw [hX1] at h1; cases h1
      · rw [hX1] at h1; cases h1
    rw [hUX f]
    rcases hfin2 f.val with h0 | h1
    · rw [h0]; exact hX0
    · exact absurd h1 f.property

/-- **Claim 4:** Oriented-matroid restriction and repaired contraction tope rules,
together with the 2-element parallel counterexample to the unrepaired contraction rule. -/
theorem claim4_restriction_and_repaired_contraction_impl :
    (∀ (E F : Type) (L : (E → Sign) → Prop) (ι : F → E),
      IsOrientedMatroid L →
      IsOrientedMatroid (RestrictOM L ι) ∧
      ((∀ T : E → Sign, IsTope L T → IsFullSupport T) →
       (∃ T : E → Sign, IsTope L T) →
        ∀ Y : F → Sign, IsTope (RestrictOM L ι) Y ↔
          ∃ T : E → Sign, IsTope L T ∧ ∀ f : F, Y f = T (ι f))) ∧
    (∀ (E : Type) [DecidableEq E] (L : (E → Sign) → Prop) (e : E),
      IsOrientedMatroid L →
      IsOrientedMatroid (ContractOM L e) ∧
      ((∀ T : E → Sign, IsTope L T → IsFullSupport T) →
       (∃ Y0 : {f : E // f ≠ e} → Sign,
          IsTope L (extendAt e Sign.pos Y0) ∧ IsTope L (extendAt e Sign.neg Y0)) →
        ∀ Y : {f : E // f ≠ e} → Sign, IsTope (ContractOM L e) Y ↔
          (IsTope L (extendAt e Sign.pos Y) ∧ IsTope L (extendAt e Sign.neg Y)))) ∧
    (IsOrientedMatroid parallelOM2 ∧
      (∀ T : Fin 2 → Sign, IsTope parallelOM2 T → IsFullSupport T) ∧
      (∃ X : Fin 2 → Sign, parallelOM2 X ∧ X ⟨1, Nat.lt_succ_self 1⟩ ≠ Sign.zero) ∧
      (¬ ∃ Y : {f : Fin 2 // f ≠ ⟨1, Nat.lt_succ_self 1⟩} → Sign,
        IsTope parallelOM2 (extendAt ⟨1, Nat.lt_succ_self 1⟩ Sign.pos Y) ∧
        IsTope parallelOM2 (extendAt ⟨1, Nat.lt_succ_self 1⟩ Sign.neg Y)) ∧
      IsTope (ContractOM parallelOM2 ⟨1, Nat.lt_succ_self 1⟩) (fun _ => Sign.zero)) := by
  refine ⟨?_, ?_, parallelOM2_counterexample⟩
  · intro E F L ι hL
    exact ⟨restrictOM_isOM ι hL, fun hf hex => restrictOM_topes ι hL hf hex⟩
  · intro E _ L e hL
    exact ⟨contractOM_isOM e hL, fun hf hS => contractOM_topes e hL hf hS⟩

/-! ### Band Reduction Chain and Non-Matroidality (Claim 5) -/

def plusCount (k : Nat) (Y : Fin k → Sign) : Nat :=
  sumFin k (fun i => if Y i = Sign.pos then 1 else 0)

def IsBand (k a b : Nat) (Y : Fin k → Sign) : Prop :=
  IsFullSupport Y ∧ a ≤ plusCount k Y ∧ plusCount k Y ≤ b

private theorem plusCount_prefix (k a : Nat) (ha : a ≤ k) :
    plusCount k (fun i => if i.val < a then Sign.pos else Sign.neg) = a := by
  induction k generalizing a with
  | zero =>
    have : a = 0 := by omega
    subst this; rfl
  | succ k ih =>
    unfold plusCount
    simp only [sumFin]
    by_cases hka : k < a
    · have ha' : a = k + 1 := by omega
      subst ha'
      simp only [Nat.lt_succ_self, ite_true]
      have hcongr : sumFin k (fun i =>
          if (if i.val < k + 1 then Sign.pos else Sign.neg) = Sign.pos then 1 else 0) =
          sumFin k (fun i => if (if i.val < k then Sign.pos else Sign.neg) = Sign.pos then 1 else 0) := by
        apply sumFin_congr; intro i
        have h1 : i.val < k := i.isLt
        have h2 : i.val < k + 1 := Nat.lt_trans h1 (Nat.lt_succ_self k)
        simp [h1, h2]
      rw [hcongr]
      have hih := ih k (Nat.le_refl k)
      unfold plusCount at hih
      dsimp at hih ⊢
      omega
    · have hak : a ≤ k := by omega
      simp only [hka, ite_false]
      have hne : Sign.neg ≠ Sign.pos := fun h => by cases h
      simp only [hne, ite_false, Nat.zero_add]
      have := ih a hak
      unfold plusCount at this
      exact this

private theorem exists_band_member (k a b : Nat) (hab : a ≤ b) (hbk : b ≤ k) :
    ∃ Y : Fin k → Sign, IsBand k a b Y := by
  refine ⟨fun i => if i.val < a then Sign.pos else Sign.neg, ?_, ?_, ?_⟩
  · intro i; by_cases h : i.val < a <;> simp [h]
  · rw [plusCount_prefix k a (Nat.le_trans hab hbk)]; exact Nat.le_refl a
  · rw [plusCount_prefix k a (Nat.le_trans hab hbk)]; exact hab

private theorem band_contract_step {k a b : Nat} (hab : a < b) (hbk : b ≤ k + 1)
    {L : (Fin (k + 1) → Sign) → Prop} (hL : IsOrientedMatroid L)
    (htopes : ∀ T : Fin (k + 1) → Sign, IsTope L T ↔ IsBand (k + 1) a b T) :
    ∃ L' : (Fin k → Sign) → Prop,
      IsOrientedMatroid L' ∧ ∀ Y : Fin k → Sign, IsTope L' Y ↔ IsBand k a (b - 1) Y := by
  let e : Fin (k + 1) := ⟨k, Nat.lt_succ_self k⟩
  let ι : Fin k → {f : Fin (k + 1) // f ≠ e} := fun i =>
    ⟨⟨i.val, Nat.lt_trans i.isLt (Nat.lt_succ_self k)⟩, by
      intro h; have := congrArg Fin.val h; dsimp [e] at this; have := i.isLt; omega⟩
  let ιInv : {f : Fin (k + 1) // f ≠ e} → Fin k := fun f =>
    ⟨f.val.val, by
      have hne : f.val.val ≠ k := fun hv => f.property (Fin.ext hv)
      have := f.val.isLt; omega⟩
  have hι_left : ∀ i : Fin k, ιInv (ι i) = i := fun _ => Fin.ext rfl
  have hι_right : ∀ f : {f : Fin (k + 1) // f ≠ e}, ι (ιInv f) = f := fun _ => Subtype.ext (Fin.ext rfl)
  -- Helper: plusCount of extendAt e s (Y ∘ ιInv)
  have hplus_ext : ∀ (s : Sign) (Y : Fin k → Sign),
      plusCount (k + 1) (extendAt e s (fun f => Y (ιInv f))) =
      (if s = Sign.pos then 1 else 0) + plusCount k Y := by
    intro s Y
    unfold plusCount
    simp only [sumFin]
    have he : extendAt e s (fun f => Y (ιInv f)) e = s := by simp [extendAt]
    change (if extendAt e s (fun f => Y (ιInv f)) e = Sign.pos then 1 else 0) +
      sumFin k (fun i => if extendAt e s (fun f => Y (ιInv f))
        ⟨i.val, Nat.lt_trans i.isLt (Nat.lt_succ_self k)⟩ = Sign.pos then 1 else 0) = _
    rw [he]
    congr 1
    apply sumFin_congr
    intro i
    have hne : (⟨i.val, Nat.lt_trans i.isLt (Nat.lt_succ_self k)⟩ : Fin (k + 1)) ≠ e := (ι i).property
    simp only [extendAt, hne, dite_false]
    rfl
  have hfull_ext : ∀ (s : Sign) (Y : Fin k → Sign), s ≠ Sign.zero →
      (IsFullSupport (extendAt e s (fun f => Y (ιInv f))) ↔ IsFullSupport Y) := by
    intro s Y hs
    constructor
    · intro hf i
      have := hf (ι i).val
      simp only [extendAt, (ι i).property, dite_false] at this
      exact this
    · intro hf g
      dsimp [extendAt]
      by_cases hg : g = e
      · simp only [hg, dite_true]; exact hs
      · simp only [hg, dite_false]; exact hf (ιInv ⟨g, hg⟩)
  -- Characterize extendAt membership in IsBand (k + 1) a b
  have hmem_pm : ∀ Y : Fin k → Sign,
      (IsBand (k + 1) a b (extendAt e Sign.pos (fun f => Y (ιInv f))) ∧
       IsBand (k + 1) a b (extendAt e Sign.neg (fun f => Y (ιInv f)))) ↔
      IsBand k a (b - 1) Y := by
    intro Y
    unfold IsBand
    rw [hplus_ext Sign.pos Y, hplus_ext Sign.neg Y]
    rw [hfull_ext Sign.pos Y (by decide), hfull_ext Sign.neg Y (by decide)]
    simp only [ite_true]
    have hnp : Sign.neg ≠ Sign.pos := by decide
    simp only [hnp, ite_false, Nat.zero_add]
    constructor
    · rintro ⟨⟨hf, _, hle1⟩, ⟨_, hge2, _⟩⟩
      exact ⟨hf, hge2, by omega⟩
    · rintro ⟨hf, hge, hle⟩
      exact ⟨⟨hf, by omega, by omega⟩, ⟨hf, hge, by omega⟩⟩
  -- Witness Y0 in S
  rcases exists_band_member k a (b - 1) (by omega) (by omega) with ⟨Y0, hY0⟩
  have hY0S : IsTope L (extendAt e Sign.pos (fun f => Y0 (ιInv f))) ∧
      IsTope L (extendAt e Sign.neg (fun f => Y0 (ιInv f))) := by
    rw [htopes, htopes]
    exact (hmem_pm Y0).mpr hY0
  have hLfull : ∀ T, IsTope L T → IsFullSupport T := fun T hT => ((htopes T).mp hT).1
  have hCL := contractOM_isOM e hL
  have hCtopes := contractOM_topes e hL hLfull ⟨fun f => Y0 (ιInv f), hY0S⟩
  -- Pull back along ι : Fin k → {f // f ≠ e} via RestrictOM
  let L' := RestrictOM (ContractOM L e) ι
  have hL' : IsOrientedMatroid L' := restrictOM_isOM ι hCL
  have hCfull : ∀ T, IsTope (ContractOM L e) T → IsFullSupport T := by
    intro T hT
    have h1 := ((htopes _).mp ((hCtopes T).mp hT).1).1
    intro f
    have := h1 f.val
    simp only [extendAt, f.property, dite_false] at this
    exact this
  have hCex : ∃ T, IsTope (ContractOM L e) T :=
    ⟨fun f => Y0 (ιInv f), (hCtopes _).mpr hY0S⟩
  have hRtopes := restrictOM_topes ι hCL hCfull hCex
  refine ⟨L', hL', ?_⟩
  intro Y
  rw [hRtopes Y]
  constructor
  · rintro ⟨T, hT, hYT⟩
    have hTeq : T = fun f => Y (ιInv f) := by
      funext f
      have := hYT (ιInv f)
      rw [hι_right f] at this
      exact this.symm
    subst hTeq
    have hpm := (hCtopes _).mp hT
    rw [htopes, htopes] at hpm
    exact (hmem_pm Y).mp hpm
  · intro hY
    refine ⟨fun f => Y (ιInv f), ?_, fun _ => rfl⟩
    rw [hCtopes]
    rw [htopes, htopes]
    exact (hmem_pm Y).mpr hY

private theorem band_contract_chain :
    ∀ (steps : Nat) (k a b : Nat), b = a + steps → b ≤ k →
      (∃ L : (Fin k → Sign) → Prop, IsOrientedMatroid L ∧ ∀ T, IsTope L T ↔ IsBand k a b T) →
      ∃ L' : (Fin (k - steps) → Sign) → Prop,
        IsOrientedMatroid L' ∧ ∀ T, IsTope L' T ↔ IsBand (k - steps) a a T := by
  intro steps
  induction steps with
  | zero =>
    intro k a b hb _ hOM
    have hb' : b = a := by omega
    subst hb'
    simpa using hOM
  | succ s ih =>
    intro k a b hb hbk ⟨L, hL, htopes⟩
    cases k with
    | zero => omega
    | succ k' =>
      have hstep := band_contract_step (a := a) (b := b) (by omega) hbk hL htopes
      have hrec := ih k' a (b - 1) (by omega) (by omega) hstep
      have hsub : k' + 1 - (s + 1) = k' - s := by omega
      rw [hsub]
      exact hrec

/-- Direct `(V3)` contradiction: for `k ≥ 2`, the constant-weight band `B(2k, k, k)`
is NOT the tope set of any oriented matroid on `Fin (2 * k)`. -/
private theorem no_om_constant_band (k : Nat) (hk : 2 ≤ k) :
    ¬ ∃ L : (Fin (2 * k) → Sign) → Prop,
      IsOrientedMatroid L ∧ ∀ T, IsTope L T ↔ IsBand (2 * k) k k T := by
  rintro ⟨L, ⟨_, _, hV2, hV3⟩, htopes⟩
  -- Define X: + on {0 .. k-1}, - on {k .. 2k-1}
  let X : Fin (2 * k) → Sign := fun i => if i.val < k then Sign.pos else Sign.neg
  -- Define Y: + on {1 .. k}, - on {0} ∪ {k+1 .. 2k-1}
  let Y : Fin (2 * k) → Sign := fun i =>
    if 1 ≤ i.val ∧ i.val ≤ k then Sign.pos else Sign.neg
  have hX_cnt : plusCount (2 * k) X = k := plusCount_prefix (2 * k) k (by omega)
  have hX_band : IsBand (2 * k) k k X :=
    ⟨fun i => by dsimp [X]; by_cases h : i.val < k <;> simp [h],
     by rw [hX_cnt]; exact Nat.le_refl k, by rw [hX_cnt]; exact Nat.le_refl k⟩
  have hY_cnt : plusCount (2 * k) Y = k := by
    -- Y differs from X at 0 (pos -> neg) and k (neg -> pos)
    let i0 : Fin (2 * k) := ⟨0, by omega⟩
    let ik : Fin (2 * k) := ⟨k, by omega⟩
    let fX : Fin (2 * k) → Nat := fun i => if X i = Sign.pos then 1 else 0
    let fM : Fin (2 * k) → Nat := fun i => if i = i0 then 0 else fX i
    let fY : Fin (2 * k) → Nat := fun i => if Y i = Sign.pos then 1 else 0
    have h1 := sumFin_update fX i0 0
    have hX0 : fX i0 = 1 := by
      dsimp [fX, X, i0]; have hlt : (0 : Nat) < k := by omega
      simp [hlt]
    have hM : sumFin (2 * k) fM + 1 = k := by
      have hfx : sumFin (2 * k) fX = k := hX_cnt
      dsimp [fM] at *
      rw [hX0, hfx] at h1
      omega
    have h2 := sumFin_update fM ik 1
    have hMk : fM ik = 0 := by
      dsimp [fM, fX, X, ik]; simp [Nat.lt_irrefl]
    have hYeq : sumFin (2 * k) fY = sumFin (2 * k) (fun i => if i = ik then 1 else fM i) := by
      apply sumFin_congr
      intro i
      dsimp [fY, fM, fX, X, Y, i0, ik]
      by_cases hik : i = ⟨k, by omega⟩
      · subst hik
        have h1k : 1 ≤ k ∧ k ≤ k := ⟨by omega, Nat.le_refl k⟩
        simp [h1k]
      · simp only [hik, ite_false]
        by_cases hi0 : i = ⟨0, by omega⟩
        · subst hi0; simp
        · simp only [hi0, ite_false]
          have hv0 : i.val ≠ 0 := fun h => hi0 (Fin.ext h)
          have hvk : i.val ≠ k := fun h => hik (Fin.ext h)
          by_cases hlt : i.val < k
          · have h1k : 1 ≤ i.val ∧ i.val ≤ k := ⟨by omega, by omega⟩
            simp [hlt, h1k]
          · have h1k : ¬ (1 ≤ i.val ∧ i.val ≤ k) := by omega
            simp [hlt, h1k]
    unfold plusCount
    change sumFin (2 * k) fY = k
    rw [hYeq]
    rw [hMk] at h2
    omega
  have hY_band : IsBand (2 * k) k k Y :=
    ⟨fun i => by dsimp [Y]; by_cases h : 1 ≤ i.val ∧ i.val ≤ k <;> simp [h],
     by rw [hY_cnt]; exact Nat.le_refl k, by rw [hY_cnt]; exact Nat.le_refl k⟩
  have hXL : L X := ((htopes X).mpr hX_band).1
  have hYL : L Y := ((htopes Y).mpr hY_band).1
  let e0 : Fin (2 * k) := ⟨0, by omega⟩
  let ek : Fin (2 * k) := ⟨k, by omega⟩
  have hXe0 : X e0 = Sign.pos := by
    have hlt : (0 : Nat) < k := by omega
    simp [X, e0, hlt]
  have hYe0 : Y e0 = Sign.neg := by simp [Y, e0]
  rcases hV3 X Y hXL hYL e0 hXe0 hYe0 with ⟨Z, hZL, hZe0, hZf⟩
  -- Z agrees with + on {1 .. k-1} and with - on {k+1 .. 2k-1}
  have hZ_mid : ∀ i : Fin (2 * k), 1 ≤ i.val → i.val < k → Z i = Sign.pos := by
    intro i h1 h2
    have hXi : X i = Sign.pos := by simp [X, h2]
    have hYi : Y i = Sign.pos := by
      have h1k : 1 ≤ i.val ∧ i.val ≤ k := ⟨h1, by omega⟩
      simp [Y, h1k]
    have h := hZf i (by rw [hXi, hYi]; intro p; cases p.2) (by rw [hXi, hYi]; intro p; cases p.1)
    rw [hXi, hYi] at h; exact h
  have hZ_hi : ∀ i : Fin (2 * k), k < i.val → Z i = Sign.neg := by
    intro i h1
    have hXi : X i = Sign.neg := by
      have hnot : ¬ (i.val < k) := by omega
      simp [X, hnot]
    have hYi : Y i = Sign.neg := by
      have hnot : ¬ (1 ≤ i.val ∧ i.val ≤ k) := by omega
      simp [Y, hnot]
    have h := hZf i (by rw [hXi, hYi]; intro p; cases p.1) (by rw [hXi, hYi]; intro p; cases p.2)
    rw [hXi, hYi] at h; exact h
  -- Helper: any vector W with + on {0 .. k} has plusCount ≥ k + 1
  have hge_k1 : ∀ W : Fin (2 * k) → Sign,
      (∀ i : Fin (2 * k), i.val ≤ k → W i = Sign.pos) → k + 1 ≤ plusCount (2 * k) W := by
    intro W hW
    have hcmp : plusCount (2 * k) (fun i => if i.val < k + 1 then Sign.pos else Sign.neg) ≤
        plusCount (2 * k) W := by
      apply sumFin_le
      intro i
      by_cases h : i.val < k + 1
      · have hWi := hW i (by omega)
        simp [h, hWi]
      · simp [h]
    rw [plusCount_prefix (2 * k) (k + 1) (by omega)] at hcmp
    exact hcmp
  -- Helper: any vector W with - on {0} ∪ {k .. 2k-1} has plusCount ≤ k - 1
  have hle_km1 : ∀ W : Fin (2 * k) → Sign,
      (∀ i : Fin (2 * k), i.val = 0 ∨ k ≤ i.val → W i = Sign.neg) → plusCount (2 * k) W ≤ k - 1 := by
    intro W hW
    have hcmp : plusCount (2 * k) W ≤
        plusCount (2 * k) (fun i => if i.val < k - 1 then Sign.pos else Sign.neg) := by
      -- Compare via indicator on {1 .. k-1} (size k - 1)
      have h1 : plusCount (2 * k) W ≤
          sumFin (2 * k) (fun i => if 1 ≤ i.val ∧ i.val < k then 1 else 0) := by
        apply sumFin_le
        intro i
        by_cases h : 1 ≤ i.val ∧ i.val < k
        · simp [h]; by_cases hp : W i = Sign.pos <;> simp [hp]
        · have hneg := hW i (by omega)
          simp [h, hneg]
      -- sumFin (2*k) of (1 ≤ i < k) = k - 1
      have h2 : sumFin (2 * k) (fun i => if 1 ≤ i.val ∧ i.val < k then 1 else 0) = k - 1 := by
        have hupd := sumFin_update (fun i : Fin (2 * k) => if i.val < k then 1 else 0) e0 0
        have he0v : (if e0.val < k then (1 : Nat) else 0) = 1 := by
          have hlt : (0 : Nat) < k := by omega
          simp [e0, hlt]
        have hpre : sumFin (2 * k) (fun i : Fin (2 * k) => if i.val < k then 1 else 0) = k := by
          have := plusCount_prefix (2 * k) k (by omega)
          unfold plusCount at this
          simpa using this
        have hcongr : sumFin (2 * k) (fun i : Fin (2 * k) => if 1 ≤ i.val ∧ i.val < k then 1 else 0) =
            sumFin (2 * k) (fun i : Fin (2 * k) => if i = e0 then 0 else if i.val < k then 1 else 0) := by
          apply sumFin_congr
          intro i
          by_cases hi : i = e0
          · subst hi; simp [e0]
          · have hv : i.val ≠ 0 := fun h => hi (Fin.ext h)
            simp only [hi, ite_false]
            by_cases hlt : i.val < k
            · have h1k : 1 ≤ i.val ∧ i.val < k := ⟨by omega, hlt⟩
              simp [h1k]
            · simp [hlt]
        rw [hcongr]
        omega
      rw [plusCount_prefix (2 * k) (k - 1) (by omega)]
      omega
    rw [plusCount_prefix (2 * k) (k - 1) (by omega)] at hcmp
    exact hcmp
  -- Now split on Z ek
  cases hZk : Z ek with
  | pos =>
    let W : Fin (2 * k) → Sign := fun i => (Z i).comp (X i)
    have hWL : L W := hV2 Z X hZL hXL
    have hWfull : IsFullSupport W := fun i => by
      dsimp [W]; cases Z i with
      | zero => exact hX_band.1 i
      | pos => intro h; cases h
      | neg => intro h; cases h
    have hWband : IsBand (2 * k) k k W := (htopes W).mp (isTope_of_fullSupport hWL hWfull)
    have hWpos : ∀ i : Fin (2 * k), i.val ≤ k → W i = Sign.pos := by
      intro i hi
      dsimp [W]
      by_cases h0 : i.val = 0
      · have hi0 : i = e0 := Fin.ext h0
        rw [hi0, hZe0, hXe0]; rfl
      · by_cases hik : i.val = k
        · have hik' : i = ek := Fin.ext hik
          rw [hik', hZk]; rfl
        · rw [hZ_mid i (by omega) (by omega)]; rfl
    have hge := hge_k1 W hWpos
    have hle := hWband.2.2
    omega
  | neg =>
    let W : Fin (2 * k) → Sign := fun i => (Z i).comp (Y i)
    have hWL : L W := hV2 Z Y hZL hYL
    have hWfull : IsFullSupport W := fun i => by
      dsimp [W]; cases Z i with
      | zero => exact hY_band.1 i
      | pos => intro h; cases h
      | neg => intro h; cases h
    have hWband : IsBand (2 * k) k k W := (htopes W).mp (isTope_of_fullSupport hWL hWfull)
    have hWneg : ∀ i : Fin (2 * k), i.val = 0 ∨ k ≤ i.val → W i = Sign.neg := by
      intro i hi
      dsimp [W]
      rcases hi with h0 | hkge
      · have hi0 : i = e0 := Fin.ext h0
        rw [hi0, hZe0, hYe0]; rfl
      · by_cases hik : i.val = k
        · have hik' : i = ek := Fin.ext hik
          rw [hik', hZk]; rfl
        · rw [hZ_hi i (by omega)]; rfl
    have hle := hle_km1 W hWneg
    have hge := hWband.2.1
    omega
  | zero =>
    -- Since k ≥ 2, build tope T with + on {0 .. k-2} ∪ {k} (size k)
    let T : Fin (2 * k) → Sign := fun i =>
      if i.val < k - 1 ∨ i.val = k then Sign.pos else Sign.neg
    have hT_cnt : plusCount (2 * k) T = k := by
      let ikm1 : Fin (2 * k) := ⟨k - 1, by omega⟩
      let fX : Fin (2 * k) → Nat := fun i => if X i = Sign.pos then 1 else 0
      let fM : Fin (2 * k) → Nat := fun i => if i = ikm1 then 0 else fX i
      let fT : Fin (2 * k) → Nat := fun i => if T i = Sign.pos then 1 else 0
      have h1 := sumFin_update fX ikm1 0
      have hXkm1 : fX ikm1 = 1 := by
        have hlt : k - 1 < k := by omega
        simp [fX, X, ikm1, hlt]
      have h2 := sumFin_update fM ek 1
      have hMk : fM ek = 0 := by
        dsimp [fM, fX, X, ek]; simp [Nat.lt_irrefl]
      have hTeq : sumFin (2 * k) fT = sumFin (2 * k) (fun i => if i = ek then 1 else fM i) := by
        apply sumFin_congr
        intro i
        dsimp [fT, fM, fX, X, T, ikm1, ek]
        by_cases hik : i = ⟨k, by omega⟩
        · subst hik; simp
        · simp only [hik, ite_false]
          by_cases hik1 : i = ⟨k - 1, by omega⟩
          · subst hik1
            have hne_k : k - 1 ≠ k := by omega
            simp [hne_k]
          · simp only [hik1, ite_false]
            have hv1 : i.val ≠ k - 1 := fun h => hik1 (Fin.ext h)
            have hv2 : i.val ≠ k := fun h => hik (Fin.ext h)
            by_cases hlt : i.val < k
            · have hcond : i.val < k - 1 ∨ i.val = k := Or.inl (by omega)
              simp [hlt, hcond]
            · have hcond : ¬ (i.val < k - 1 ∨ i.val = k) := by omega
              simp [hlt, hcond]
      unfold plusCount
      change sumFin (2 * k) fT = k
      rw [hTeq]
      have hfx : sumFin (2 * k) fX = k := hX_cnt
      dsimp [fM] at *
      rw [hXkm1, hfx] at h1
      rw [hMk] at h2
      omega
    have hT_band : IsBand (2 * k) k k T :=
      ⟨fun i => by dsimp [T]; by_cases h : i.val < k - 1 ∨ i.val = k <;> simp [h],
       by rw [hT_cnt]; exact Nat.le_refl k, by rw [hT_cnt]; exact Nat.le_refl k⟩
    have hTL : L T := ((htopes T).mpr hT_band).1
    let W : Fin (2 * k) → Sign := fun i => (Z i).comp (T i)
    have hWL : L W := hV2 Z T hZL hTL
    have hWfull : IsFullSupport W := fun i => by
      dsimp [W]; cases Z i with
      | zero => exact hT_band.1 i
      | pos => intro h; cases h
      | neg => intro h; cases h
    have hWband : IsBand (2 * k) k k W := (htopes W).mp (isTope_of_fullSupport hWL hWfull)
    have hWpos : ∀ i : Fin (2 * k), i.val ≤ k → W i = Sign.pos := by
      intro i hi
      dsimp [W]
      by_cases h0 : i.val = 0
      · have hi0 : i = e0 := Fin.ext h0
        have hTe0 : T e0 = Sign.pos := by
          have hlt : (0 : Nat) < k - 1 := by omega
          simp [T, e0, hlt]
        rw [hi0, hZe0, hTe0]; rfl
      · by_cases hik : i.val = k
        · have hik' : i = ek := Fin.ext hik
          have hTek : T ek = Sign.pos := by dsimp [T, ek]; simp
          rw [hik', hZk, hTek]; rfl
        · rw [hZ_mid i (by omega) (by omega)]; rfl
    have hge := hge_k1 W hWpos
    have hle := hWband.2.2
    omega

/-- Star restriction of `W(n, m)` to `{(i, n - 1) : i < n - 1}` is exactly `IsBand (n - 1) (m - 1) (n - m)`. -/
theorem star_restriction_eq_band (n m : Nat) (hm : 1 ≤ m) (h2m : 2 * m ≤ n) :
    let k := n - 1
    let star : Fin k → Pair n := fun i =>
      ⟨⟨i.val, by have := i.isLt; omega⟩, ⟨k, by omega⟩, i.isLt⟩
    ∀ Y : Fin k → Sign,
      (∃ σ : Perm n, InWindow n m σ ∧ ∀ i : Fin k, Y i = signVec σ (star i)) ↔
      IsBand k (m - 1) (n - m) Y := by
  intro k star Y
  let x : Fin n := ⟨k, by omega⟩
  have hx : x.val + 1 = n := by dsimp [x, k]; omega
  constructor
  · rintro ⟨σ, hσ, hY⟩
    have hfull : IsFullSupport Y := fun i => by rw [hY i]; exact signVec_ne_zero σ (star i)
    -- plusCount k Y = (σ.inv x).val
    have hcnt : plusCount k Y = (σ.inv x).val := by
      -- Count how many j : Fin n have σ.inv j < σ.inv x
      have htot : sumFin n (fun j : Fin n => if (σ.inv j).val < (σ.inv x).val then 1 else 0) =
          (σ.inv x).val := by
        -- Sum over j = sum over p = σ.inv j (bijection via σ)
        -- Simpler: use direct induction on a = (σ.inv x).val!
        have hbij : ∀ (a : Nat), a ≤ n →
            sumFin n (fun j : Fin n => if (σ.inv j).val < a then 1 else 0) = a := by
          intro a
          induction a with
          | zero =>
            intro _
            apply sumFin_eq_zero_iff.mpr
            intro j; simp
          | succ a ih =>
            intro ha
            let ja : Fin n := σ.toFun ⟨a, ha⟩
            have hupd := sumFin_update
              (fun j : Fin n => if (σ.inv j).val < a then 1 else 0) ja 1
            have hja : (if (σ.inv ja).val < a then (1 : Nat) else 0) = 0 := by
              dsimp [ja]; rw [σ.left_inv]; simp [Nat.lt_irrefl]
            have hcongr : sumFin n (fun j : Fin n => if (σ.inv j).val < a + 1 then 1 else 0) =
                sumFin n (fun j : Fin n => if j = ja then 1 else if (σ.inv j).val < a then 1 else 0) := by
              apply sumFin_congr
              intro j
              by_cases hj : j = ja
              · subst hj; dsimp [ja]; rw [σ.left_inv]; simp
              · simp only [hj, ite_false]
                have hne : (σ.inv j).val ≠ a := by
                  intro hv
                  apply hj
                  have h1 : σ.inv j = ⟨a, ha⟩ := Fin.ext hv
                  have h2 := congrArg σ.toFun h1
                  rw [σ.right_inv] at h2
                  exact h2
                by_cases hlt : (σ.inv j).val < a
                · have hlt' : (σ.inv j).val < a + 1 := Nat.lt_trans hlt (Nat.lt_succ_self a)
                  simp [hlt, hlt']
                · have hlt' : ¬ ((σ.inv j).val < a + 1) := by omega
                  simp [hlt, hlt']
            rw [hcongr]
            have hprev := ih (Nat.le_of_lt ha)
            omega
        exact hbij (σ.inv x).val (Nat.le_of_lt (σ.inv x).isLt)
      -- Split off the last term j = x (which contributes 0 since ¬ (σ⁻¹ x < σ⁻¹ x))
      have hsplit : sumFin n (fun j : Fin n => if (σ.inv j).val < (σ.inv x).val then 1 else 0) =
          plusCount k Y := by
        rw [sumFin_eq_succ (k := k) (by omega)]
        have hx_irrefl : ¬ ((σ.inv ⟨k, by omega⟩).val < (σ.inv x).val) := by
          dsimp [x]; exact Nat.lt_irrefl _
        simp only [hx_irrefl, ite_false, Nat.zero_add]
        unfold plusCount
        apply sumFin_congr
        intro i
        rw [hY i]
        unfold signVec star
        by_cases h : σ.inv ⟨i.val, by have := i.isLt; omega⟩ < σ.inv x
        · have h' : (σ.inv ⟨i.val, by have := i.isLt; omega⟩).val < (σ.inv x).val := h
          simp [h, h', x]
        · have h' : ¬ ((σ.inv ⟨i.val, by have := i.isLt; omega⟩).val < (σ.inv x).val) := h
          simp [h, h', x]
      rw [← hsplit, htot]
    have hwin := hσ x hx
    exact ⟨hfull, by omega, by omega⟩
  · rintro ⟨hfull, hge, hle⟩
    -- Build permutation via perm_of_inj_rank
    let r : Fin n → Nat := fun j =>
      if hj : j.val < k then
        if Y ⟨j.val, hj⟩ = Sign.pos then j.val else n + 1 + j.val
      else n
    have hr_inj : Function.Injective r := by
      intro a b hab
      dsimp [r] at hab
      by_cases ha : a.val < k <;> by_cases hb : b.val < k
      · simp only [ha, hb, dite_true] at hab
        by_cases hYa : Y ⟨a.val, ha⟩ = Sign.pos <;> by_cases hYb : Y ⟨b.val, hb⟩ = Sign.pos <;>
          simp only [hYa, hYb, ite_true, ite_false] at hab
        · exact Fin.ext hab
        · have := a.isLt; omega
        · have := b.isLt; omega
        · exact Fin.ext (by omega)
      · simp only [ha, hb, dite_true, dite_false] at hab
        by_cases hYa : Y ⟨a.val, ha⟩ = Sign.pos <;> simp only [hYa, ite_true, ite_false] at hab
        · have := a.isLt; omega
        · omega
      · simp only [ha, hb, dite_true, dite_false] at hab
        by_cases hYb : Y ⟨b.val, hb⟩ = Sign.pos <;> simp only [hYb, ite_true, ite_false] at hab
        · have := b.isLt; omega
        · omega
      · apply Fin.ext; have := a.isLt; have := b.isLt; omega
    rcases perm_of_inj_rank r hr_inj with ⟨σ, hσ_ord⟩
    have hY_eq : ∀ i : Fin k, Y i = signVec σ (star i) := by
      intro i
      unfold signVec star
      simp only [hσ_ord]
      dsimp [r]
      have hi : i.val < k := i.isLt
      have hk_not : ¬ (k < k) := Nat.lt_irrefl k
      simp only [hi, hk_not, dite_true, dite_false]
      cases hYi : Y i with
      | zero => exact absurd hYi (hfull i)
      | pos =>
        have hlt : i.val < n := by omega
        simp [hlt]
      | neg =>
        have hnot : ¬ (n + 1 + i.val < n) := by omega
        simp [hnot]
    -- Compute (σ.inv x).val = plusCount k Y
    have hpos_x : (σ.inv x).val = plusCount k Y := by
      have htot : sumFin n (fun j : Fin n => if (σ.inv j).val < (σ.inv x).val then 1 else 0) =
          (σ.inv x).val := by
        have hbij : ∀ (a : Nat), a ≤ n →
            sumFin n (fun j : Fin n => if (σ.inv j).val < a then 1 else 0) = a := by
          intro a
          induction a with
          | zero => intro _; apply sumFin_eq_zero_iff.mpr; intro j; simp
          | succ a ih =>
            intro ha
            let ja : Fin n := σ.toFun ⟨a, ha⟩
            have hupd := sumFin_update
              (fun j : Fin n => if (σ.inv j).val < a then 1 else 0) ja 1
            have hja : (if (σ.inv ja).val < a then (1 : Nat) else 0) = 0 := by
              dsimp [ja]; rw [σ.left_inv]; simp [Nat.lt_irrefl]
            have hcongr : sumFin n (fun j : Fin n => if (σ.inv j).val < a + 1 then 1 else 0) =
                sumFin n (fun j : Fin n => if j = ja then 1 else if (σ.inv j).val < a then 1 else 0) := by
              apply sumFin_congr
              intro j
              by_cases hj : j = ja
              · subst hj; dsimp [ja]; rw [σ.left_inv]; simp
              · simp only [hj, ite_false]
                have hne : (σ.inv j).val ≠ a := by
                  intro hv; apply hj
                  have h1 : σ.inv j = ⟨a, ha⟩ := Fin.ext hv
                  have h2 := congrArg σ.toFun h1; rw [σ.right_inv] at h2; exact h2
                by_cases hlt : (σ.inv j).val < a
                · simp [hlt, Nat.lt_trans hlt (Nat.lt_succ_self a)]
                · have hlt' : ¬ ((σ.inv j).val < a + 1) := by omega
                  simp [hlt, hlt']
            rw [hcongr]
            have hprev := ih (Nat.le_of_lt ha)
            omega
        exact hbij (σ.inv x).val (Nat.le_of_lt (σ.inv x).isLt)
      rw [← htot, sumFin_eq_succ (k := k) (by omega)]
      have hx_irrefl : ¬ ((σ.inv ⟨k, by omega⟩).val < (σ.inv x).val) := by
        dsimp [x]; exact Nat.lt_irrefl _
      simp only [hx_irrefl, ite_false, Nat.zero_add]
      unfold plusCount
      apply sumFin_congr
      intro i
      have h1 := hY_eq i
      unfold signVec star at h1
      by_cases h : σ.inv ⟨i.val, by have := i.isLt; omega⟩ < σ.inv x
      · have h' : (σ.inv ⟨i.val, by have := i.isLt; omega⟩).val < (σ.inv x).val := h
        simp [h, h', h1, x]
      · have h' : ¬ ((σ.inv ⟨i.val, by have := i.isLt; omega⟩).val < (σ.inv x).val) := h
        simp [h, h', h1, x]
    have hσ_win : InWindow n m σ := by
      intro y hy
      have hyx : y = x := Fin.ext (by dsimp [x, k]; omega)
      subst hyx
      rw [hpos_x]
      omega
    exact ⟨σ, hσ_win, hY_eq⟩

/-- **Claim 5:** For every `n, m` with `3 ≤ m` and `2 * m ≤ n`, `T_{W(n, m)}` is not
the tope set of any oriented matroid on `Pair n`. -/
theorem claim5_not_oriented_matroid_impl (n m : Nat) (hm : 3 ≤ m) (h2m : 2 * m ≤ n) :
    ¬ ∃ L : (Pair n → Sign) → Prop,
      IsOrientedMatroid L ∧ ∀ T : Pair n → Sign, IsTope L T ↔ TopeSet (InWindow n m) T := by
  rintro ⟨L, hL, htopes⟩
  let k := n - 1
  let star : Fin k → Pair n := fun i =>
    ⟨⟨i.val, by have := i.isLt; omega⟩, ⟨k, by omega⟩, i.isLt⟩
  -- Every tope of L has full support
  have hfull : ∀ T : Pair n → Sign, IsTope L T → IsFullSupport T := by
    intro T hT e
    rcases (htopes T).mp hT with ⟨σ, _, rfl⟩
    exact signVec_ne_zero σ e
  -- Existence of at least one tope (W(n, m) is nonempty since band [m-1, n-m] is nonempty)
  have hex : ∃ T : Pair n → Sign, IsTope L T := by
    rcases exists_band_member k (m - 1) (n - m) (by omega) (by omega) with ⟨Y0, hY0⟩
    rcases (star_restriction_eq_band n m (by omega) h2m Y0).mpr hY0 with ⟨σ0, hσ0, _⟩
    exact ⟨signVec σ0, (htopes _).mpr ⟨σ0, hσ0, rfl⟩⟩
  -- Restrict L to the star pairs -> OM on Fin (n - 1) with topes IsBand (n - 1) (m - 1) (n - m)
  let L0 := RestrictOM L star
  have hL0 : IsOrientedMatroid L0 := restrictOM_isOM star hL
  have hL0_topes : ∀ Y : Fin k → Sign, IsTope L0 Y ↔ IsBand k (m - 1) (n - m) Y := by
    intro Y
    rw [restrictOM_topes star hL hfull hex Y]
    rw [← star_restriction_eq_band n m (by omega) h2m Y]
    constructor
    · rintro ⟨T, hT, hYT⟩
      rcases (htopes T).mp hT with ⟨σ, hσ, rfl⟩
      exact ⟨σ, hσ, hYT⟩
    · rintro ⟨σ, hσ, hYσ⟩
      exact ⟨signVec σ, (htopes _).mpr ⟨σ, hσ, rfl⟩, hYσ⟩
  -- Contract n - 2m + 1 times to reach B(2(m-1), m-1, m-1)
  let steps := n - 2 * m + 1
  have hchain := band_contract_chain steps k (m - 1) (n - m) (by omega) (by omega) ⟨L0, hL0, hL0_topes⟩
  have hdim : k - steps = 2 * (m - 1) := by omega
  rw [hdim] at hchain
  exact no_om_constant_band (m - 1) (by omega) hchain

end SweepAcycloid
