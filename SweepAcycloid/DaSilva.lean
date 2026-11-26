/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Authors: Tyler B. Hughes
-/
module

public import SweepAcycloid.PermBase

/-!
# Independent da Silva Witness for `W(n, m)` (Claim 6)

Proves `claim6_dasilva_potential_not_sweep_impl`: for all `n, m` with `3 ≤ m` and `2 * m ≤ n`,
`I_0 = ({0}, {2, ..., n - 1}, {1})` is a potential sweep of `W(n, m)` that is not a sweep.
-/

@[expose] public section

namespace SweepAcycloid

/-- **Claim 6:** For every `n, m` with `3 ≤ m` and `2 * m ≤ n`, `I_0 = ({0}, {2..n-1}, {1})`
is a potential sweep of `W(n, m)` that is not a sweep of `W(n, m)`. -/
theorem claim6_dasilva_potential_not_sweep_impl (n m : Nat) (hm : 3 ≤ m) (h2m : 2 * m ≤ n) :
    IsPotentialSweep (InWindow n m) (@daSilvaBlock n) ∧
    ¬ IsSweep (InWindow n m) (@daSilvaBlock n) := by
  have hn : 6 ≤ n := by omega
  let e0 : Fin n := ⟨0, by omega⟩
  let e1 : Fin n := ⟨1, by omega⟩
  let x : Fin n := ⟨n - 1, by omega⟩
  have hx : x.val + 1 = n := by dsimp [x]; omega
  constructor
  · -- Part 1: IsPotentialSweep
    constructor
    · -- Witness σ ∈ W(n, m) refining daSilvaBlock: 0 at pos 0, 1 at pos n - 1, x at pos m - 1
      let posM : Fin n := ⟨m - 1, by omega⟩
      -- Build permutation via explicit rank: 0 -> 0, 1 -> n, x -> m - 1, others in {1..n-1}\{m-1}
      -- Even simpler: start from swap e1 x (moves 1 to n-1, x to 1), then swap position 1 with posM!
      let σ0 : Perm n := (Perm.swap e1 x).comp (Perm.swap e1 posM)
      have hpos_ne0 : posM ≠ e0 := by intro h; have := congrArg Fin.val h; dsimp [posM, e0] at this; omega
      have hpos_ne1 : posM ≠ e1 := by intro h; have := congrArg Fin.val h; dsimp [posM, e1] at this; omega
      have hpos_nex : posM ≠ x := by intro h; have := congrArg Fin.val h; dsimp [posM, x] at this; omega
      have h0_ne1 : e0 ≠ e1 := by intro h; have := congrArg Fin.val h; dsimp [e0, e1] at this; omega
      have h0_nex : e0 ≠ x := by intro h; have := congrArg Fin.val h; dsimp [e0, x] at this; omega
      have h1_nex : e1 ≠ x := by intro h; have := congrArg Fin.val h; dsimp [e1, x] at this; omega
      have hσ0_inv0 : σ0.inv e0 = e0 := by
        dsimp [σ0, Perm.comp, Perm.swap, swapFin]
        simp [h0_ne1, h0_nex, hpos_ne0.symm]
      have hσ0_inv1 : σ0.inv e1 = x := by
        dsimp [σ0, Perm.comp, Perm.swap, swapFin]
        simp [h1_nex.symm, hpos_nex.symm]
      have hσ0_invx : σ0.inv x = posM := by
        dsimp [σ0, Perm.comp, Perm.swap, swapFin]
        simp [h1_nex.symm]
      refine ⟨σ0, ?_, ?_⟩
      · intro y hy
        have hyx : y = x := Fin.ext (by dsimp [x]; omega)
        subst hyx; rw [hσ0_invx]; dsimp [posM]; omega
      · intro i j hij
        dsimp [daSilvaBlock] at hij
        by_cases hi0 : i.val = 0
        · have hi : i = e0 := Fin.ext hi0
          subst hi
          rw [hσ0_inv0]
          have hj0 : j ≠ e0 := by intro h; subst h; simp [e0] at hij
          have hj_pos : (σ0.inv j).val ≠ 0 := by
            intro hv; apply hj0
            have h1 : σ0.inv j = σ0.inv e0 := by rw [hσ0_inv0]; exact Fin.ext hv
            exact σ0.inv_inj h1
          change 0 < (σ0.inv j).val; omega
        · by_cases hi1 : i.val = 1
          · simp [hi1] at hij
            by_cases hj0 : j.val = 0 <;> by_cases hj1 : j.val = 1 <;> simp [hj0, hj1] at hij
          · simp only [hi0, hi1, ite_false] at hij
            have hj1 : j.val = 1 := by
              by_cases hj0 : j.val = 0
              · simp [hj0] at hij
              · by_cases hj1' : j.val = 1
                · exact hj1'
                · simp [hj0, hj1'] at hij
            have hj : j = e1 := Fin.ext hj1
            subst hj
            rw [hσ0_inv1]
            have hi_ne1 : i ≠ e1 := fun h => hi1 (congrArg Fin.val h)
            have hi_lt : (σ0.inv i).val ≠ n - 1 := by
              intro hv; apply hi_ne1
              have h1 : σ0.inv i = σ0.inv e1 := by rw [hσ0_inv1]; exact Fin.ext hv
              exact σ0.inv_inj h1
            have := (σ0.inv i).isLt
            change (σ0.inv i).val < n - 1; omega
    · -- For any σ ∈ W(n, m) refining daSilvaBlock and ρ = rev σ, I_0 ∘ ρ ∈ W(n, m)
      intro σ ρ hσ href hrev
      have hρ : ρ = revPerm σ := isReverse_eq_revPerm hrev
      subst hρ
      -- Since σ refines daSilvaBlock, σ.inv 0 = 0 and σ.inv 1 = n - 1
      have hσ0 : σ.inv e0 = e0 := by
        apply Fin.ext; dsimp [e0]
        by_cases h0 : (σ.inv e0).val = 0
        · exact h0
        · exfalso
          let a := σ.toFun e0
          have ha0 : a ≠ e0 := by
            intro heq; apply h0
            have h1 := congrArg σ.inv heq; rw [σ.left_inv] at h1
            exact congrArg Fin.val h1.symm
          have hblk : daSilvaBlock e0 < daSilvaBlock a := by
            dsimp [daSilvaBlock, e0]
            have ha0v : a.val ≠ 0 := fun hv => ha0 (Fin.ext hv)
            by_cases ha1 : a.val = 1 <;> simp [ha0v, ha1]
          have hlt := href e0 a hblk
          dsimp [a] at hlt; rw [σ.left_inv] at hlt
          change (σ.inv e0).val < 0 at hlt; omega
      have hσ1 : σ.inv e1 = x := by
        apply Fin.ext; dsimp [x]
        by_cases hx1 : (σ.inv e1).val = n - 1
        · exact hx1
        · exfalso
          let a := σ.toFun x
          have ha1 : a ≠ e1 := by
            intro heq; apply hx1
            have h1 := congrArg σ.inv heq; rw [σ.left_inv] at h1
            exact congrArg Fin.val h1.symm
          have hblk : daSilvaBlock a < daSilvaBlock e1 := by
            dsimp [daSilvaBlock, e1]
            have ha1v : a.val ≠ 1 := fun hv => ha1 (Fin.ext hv)
            by_cases ha0 : a.val = 0 <;> simp [ha0, ha1v]
          have hlt := href a e1 hblk
          dsimp [a] at hlt; rw [σ.left_inv] at hlt
          change n - 1 < (σ.inv e1).val at hlt
          have := (σ.inv e1).isLt; omega
      -- In revPerm σ, e0 sits at x (pos n-1) and e1 sits at e0 (pos 0)
      have hρ0 : (revPerm σ).inv e0 = x := by
        apply Fin.ext; have := revPerm_invFun_val σ e0; rw [hσ0] at this; dsimp [e0, x] at *; omega
      have hρ1 : (revPerm σ).inv e1 = e0 := by
        apply Fin.ext; have := revPerm_invFun_val σ e1; rw [hσ1] at this; dsimp [e0, x] at *; omega
      -- Define τ = (revPerm σ).comp (Perm.swap e0 x): swaps positions 0 and n - 1 back!
      let τ : Perm n := (revPerm σ).comp (Perm.swap e0 x)
      have hτ0 : τ.inv e0 = e0 := by
        dsimp [τ, Perm.comp, Perm.swap, swapFin]
        rw [hρ0]; have hne : x ≠ e0 := by intro h; have := congrArg Fin.val h; dsimp [x, e0] at this; omega
        simp [hne]
      have hτ1 : τ.inv e1 = x := by
        dsimp [τ, Perm.comp, Perm.swap, swapFin]
        rw [hρ1]; simp
      have hτ_mid : ∀ i : Fin n, i ≠ e0 → i ≠ e1 → τ.inv i = (revPerm σ).inv i := by
        intro i hi0 hi1
        dsimp [τ, Perm.comp, Perm.swap, swapFin]
        have h1 : (revPerm σ).inv i ≠ e0 := by
          intro h; exact hi1 ((revPerm σ).inv_inj (h.trans hρ1.symm))
        have h2 : (revPerm σ).inv i ≠ x := by
          intro h; exact hi0 ((revPerm σ).inv_inj (h.trans hρ0.symm))
        simp [h1, h2]
      refine ⟨τ, ?_, ?_⟩
      · -- IsPartitionComp daSilvaBlock (revPerm σ) τ
        intro i j
        by_cases hi0 : i = e0
        · subst hi0; rw [hτ0]
          by_cases hj0 : j = e0
          · subst hj0
            rw [hτ0]
            constructor
            · intro h; exact absurd h (Nat.lt_irrefl _)
            · rintro (h | ⟨_, h⟩)
              · exact absurd h (Nat.lt_irrefl _)
              · exact absurd h (Nat.lt_irrefl _)
          · have hbj : daSilvaBlock e0 < daSilvaBlock j := by
              dsimp [daSilvaBlock, e0]
              have hv : j.val ≠ 0 := fun h => hj0 (Fin.ext h)
              by_cases hj1 : j.val = 1 <;> simp [hv, hj1]
            have hτj_pos : e0 < τ.inv j := by
              have hne : τ.inv j ≠ e0 := fun h => hj0 (τ.inv_inj (h.trans hτ0.symm))
              have hnev : (τ.inv j).val ≠ 0 := fun hv => hne (Fin.ext hv)
              change 0 < (τ.inv j).val; omega
            exact ⟨fun _ => Or.inl hbj, fun _ => hτj_pos⟩
        · by_cases hi1 : i = e1
          · subst hi1; rw [hτ1]
            have hnot_lt : ¬ (x < τ.inv j) := by
              change ¬ (n - 1 < (τ.inv j).val); have := (τ.inv j).isLt; omega
            have hnot_rhs : ¬ (daSilvaBlock e1 < daSilvaBlock j ∨
                (daSilvaBlock e1 = daSilvaBlock j ∧ (revPerm σ).inv e1 < (revPerm σ).inv j)) := by
              rintro (hbl | ⟨hbe, hlt⟩)
              · dsimp [daSilvaBlock, e1] at hbl
                by_cases hj0 : j.val = 0
                · simp [hj0] at hbl
                · by_cases hj1 : j.val = 1 <;> simp [hj0, hj1] at hbl
              · have hj1 : j = e1 := by
                  dsimp [daSilvaBlock, e1] at hbe
                  by_cases hj0 : j.val = 0
                  · simp [hj0] at hbe
                  · by_cases hj1' : j.val = 1
                    · exact Fin.ext hj1'
                    · simp [hj0, hj1'] at hbe
                subst hj1; exact Nat.lt_irrefl _ hlt
            exact ⟨fun h => absurd h hnot_lt, fun h => absurd h hnot_rhs⟩
          · -- i is in middle block (daSilvaBlock i = 1)
            have hbi : daSilvaBlock i = 1 := by
              dsimp [daSilvaBlock]
              have hv0 : i.val ≠ 0 := fun h => hi0 (Fin.ext h)
              have hv1 : i.val ≠ 1 := fun h => hi1 (Fin.ext h)
              simp [hv0, hv1]
            rw [hτ_mid i hi0 hi1]
            by_cases hj0 : j = e0
            · subst hj0; rw [hτ0]
              have hnot_lt : ¬ ((revPerm σ).inv i < e0) := by
                change ¬ ((revPerm σ).inv i).val < 0; omega
              have hbj : daSilvaBlock e0 = 0 := by simp [daSilvaBlock, e0]
              rw [hbi, hbj]
              exact ⟨fun h => absurd h hnot_lt, fun h => by omega⟩
            · by_cases hj1 : j = e1
              · subst hj1; rw [hτ1]
                have hbj : daSilvaBlock e1 = 2 := by simp [daSilvaBlock, e1]
                have hlt : (revPerm σ).inv i < x := by
                  have hne : (revPerm σ).inv i ≠ x := fun h => hi0 ((revPerm σ).inv_inj (h.trans hρ0.symm))
                  have hnev : ((revPerm σ).inv i).val ≠ n - 1 := fun hv => hne (Fin.ext hv)
                  have := ((revPerm σ).inv i).isLt
                  change ((revPerm σ).inv i).val < n - 1; omega
                rw [hbi, hbj]
                exact ⟨fun _ => Or.inl (by omega), fun _ => hlt⟩
              · have hbj : daSilvaBlock j = 1 := by
                  dsimp [daSilvaBlock]
                  have hv0 : j.val ≠ 0 := fun h => hj0 (Fin.ext h)
                  have hv1 : j.val ≠ 1 := fun h => hj1 (Fin.ext h)
                  simp [hv0, hv1]
                rw [hτ_mid j hj0 hj1, hbi, hbj]
                simp
      · -- τ ∈ W(n, m): x ≠ 0, x ≠ 1, so τ.inv x = (revPerm σ).inv x ∈ [m-1, n-m]
        intro y hy
        have hyx : y = x := Fin.ext (by dsimp [x]; omega)
        subst hyx
        have hx0 : x ≠ e0 := by intro h; have := congrArg Fin.val h; dsimp [x, e0] at this; omega
        have hx1 : x ≠ e1 := by intro h; have := congrArg Fin.val h; dsimp [x, e1] at this; omega
        rw [hτ_mid x hx0 hx1]
        exact revPerm_inWindow hσ x hx
  · -- Part 2: ¬ IsSweep (InWindow n m) daSilvaBlock
    intro hsweep
    -- Witness σ ∈ W(n, m) with 0 at pos 0, 1 at pos 1, x at pos m - 1: simply Perm.swap ⟨m-1, _⟩ x!
    let posM : Fin n := ⟨m - 1, by omega⟩
    let σ : Perm n := Perm.swap posM x
    have hσ_win : InWindow n m σ := by
      intro y hy
      have hyx : y = x := Fin.ext (by dsimp [x]; omega)
      subst hyx
      dsimp [σ, Perm.swap, swapFin]
      have hne : x ≠ posM := by intro h; have := congrArg Fin.val h; dsimp [x, posM] at this; omega
      simp only [hne, ite_false, ite_true]
      dsimp [posM]; omega
    rcases hsweep σ hσ_win with ⟨τ, hcomp, hτ_win⟩
    -- In τ, which letters i satisfy τ.inv i < τ.inv x?
    -- Since daSilvaBlock x = 1, these are: i = 0, OR (i ≠ 0 ∧ i ≠ 1 ∧ σ.inv i < σ.inv x = m - 1).
    -- Every such letter has (σ.inv i).val < m - 1 AND i ≠ 1 (whereas σ.inv 1 = 1 < m - 1)!
    -- So (τ.inv x).val ≤ m - 2, contradicting hτ_win!
    have hσ_invx : (σ.inv x).val = m - 1 := by
      dsimp [σ, Perm.swap, swapFin]
      have h : x ≠ posM := by intro h; have := congrArg Fin.val h; dsimp [x, posM] at this; omega
      simp [h, posM]
    have hσ_inv0 : (σ.inv e0).val = 0 := by
      dsimp [σ, Perm.swap, swapFin]
      have h1 : e0 ≠ posM := by intro h; have := congrArg Fin.val h; dsimp [e0, posM] at this; omega
      have h2 : e0 ≠ x := by intro h; have := congrArg Fin.val h; dsimp [e0, x] at this; omega
      simp [h1, h2, e0]
    have hσ_inv1 : (σ.inv e1).val = 1 := by
      dsimp [σ, Perm.swap, swapFin]
      have h1 : e1 ≠ posM := by intro h; have := congrArg Fin.val h; dsimp [e1, posM] at this; omega
      have h2 : e1 ≠ x := by intro h; have := congrArg Fin.val h; dsimp [e1, x] at this; omega
      simp [h1, h2, e1]
    have hbx : daSilvaBlock x = 1 := by
      dsimp [daSilvaBlock, x]
      have h1 : n - 1 ≠ 0 := by omega
      have h2 : n - 1 ≠ 1 := by omega
      simp [h1, h2]
    -- Every letter y with τ.inv y < τ.inv x satisfies (σ.inv y).val < m - 1 and (σ.inv y).val ≠ 1
    have hpre : ∀ y : Fin n, (τ.inv y).val < (τ.inv x).val →
        (σ.inv y).val < m - 1 ∧ (σ.inv y).val ≠ 1 := by
      intro y hy
      have h1 := (hcomp y x).mp hy
      rw [hbx] at h1
      rcases h1 with hbl | ⟨hbe, hlt⟩
      · -- daSilvaBlock y < 1 forces y = e0
        have hy0 : y = e0 := by
          dsimp [daSilvaBlock] at hbl
          by_cases hv0 : y.val = 0
          · exact Fin.ext hv0
          · by_cases hv1 : y.val = 1 <;> simp [hv0, hv1] at hbl
        subst hy0
        rw [hσ_inv0]; omega
      · -- daSilvaBlock y = 1 forces y ≠ e1
        have hy1 : y ≠ e1 := by
          intro heq; subst heq; simp [daSilvaBlock, e1] at hbe
        have hne1 : (σ.inv y).val ≠ 1 := by
          intro hv
          apply hy1
          exact σ.inv_inj (Fin.ext (by rw [hσ_inv1]; exact hv))
        change (σ.inv y).val < (σ.inv x).val at hlt
        rw [hσ_invx] at hlt
        exact ⟨hlt, hne1⟩
    -- Pigeonhole: m - 1 letters strictly before x in τ map injectively into Fin (m - 2)
    have hτx : m ≤ (τ.inv x).val + 1 := (hτ_win x hx).1
    let g : Fin (m - 1) → Fin (m - 2) := fun t =>
      let y := τ.toFun ⟨t.val, by have := t.isLt; omega⟩
      have hy : (τ.inv y).val < (τ.inv x).val := by
        dsimp [y]; rw [τ.left_inv]; dsimp; have := t.isLt; omega
      have hp := hpre y hy
      if (σ.inv y).val = 0 then ⟨0, by omega⟩
      else ⟨(σ.inv y).val - 1, by omega⟩
    have hg_inj : Function.Injective g := by
      intro t1 t2 ht
      let y1 := τ.toFun ⟨t1.val, by have := t1.isLt; omega⟩
      let y2 := τ.toFun ⟨t2.val, by have := t2.isLt; omega⟩
      have hp1 := hpre y1 (by dsimp [y1]; rw [τ.left_inv]; dsimp; have := t1.isLt; omega)
      have hp2 := hpre y2 (by dsimp [y2]; rw [τ.left_inv]; dsimp; have := t2.isLt; omega)
      have hv : (g t1).val = (g t2).val := congrArg Fin.val ht
      dsimp only [g] at hv
      have hseq : (σ.inv y1).val = (σ.inv y2).val := by
        have hv1 : (g t1).val = if (σ.inv y1).val = 0 then 0 else (σ.inv y1).val - 1 := by
          dsimp only [g, y1]; split <;> rfl
        have hv2 : (g t2).val = if (σ.inv y2).val = 0 then 0 else (σ.inv y2).val - 1 := by
          dsimp only [g, y2]; split <;> rfl
        rw [hv1, hv2] at hv
        by_cases h1 : (σ.inv y1).val = 0 <;> by_cases h2 : (σ.inv y2).val = 0
        · omega
        · simp only [h1, h2, ite_true, ite_false] at hv; have := hp2.2; omega
        · simp only [h1, h2, ite_true, ite_false] at hv; have := hp1.2; omega
        · simp only [h1, h2, ite_false] at hv; omega
      have h12 : (⟨t1.val, by have := t1.isLt; omega⟩ : Fin n) = ⟨t2.val, by have := t2.isLt; omega⟩ :=
        τ.toFun_inj (σ.inv_inj (Fin.ext hseq))
      have h12v : t1.val = t2.val := by simpa using congrArg Fin.val h12
      exact Fin.ext h12v
    have hpig := pigeonhole_fin g hg_inj
    omega

end SweepAcycloid
