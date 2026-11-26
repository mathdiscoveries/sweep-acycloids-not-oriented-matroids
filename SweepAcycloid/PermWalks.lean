/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Authors: Tyler B. Hughes
-/
module

public import SweepAcycloid.PermBase

/-!
# Permutations, Window Bijection, Isometric Walks, and Simplicity (Claims 1 and 2)

Proves `claim1_reversal_and_bijection_impl` and `claim2_isometric_simple_sweep_acycloid_impl`
in pure core Lean 4.
-/

@[expose] public section

namespace SweepAcycloid

/-! ### Helper: `deletePos` and Claim 1 Bijection -/

private def deletePos {k : Nat} (p : Fin (k + 1)) (i : Fin k) : Fin (k + 1) :=
  if i.val < p.val then ⟨i.val, Nat.lt_trans i.isLt (Nat.lt_succ_self k)⟩
  else ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩

private theorem deletePos_ne {k : Nat} (p : Fin (k + 1)) (i : Fin k) :
    deletePos p i ≠ p := by
  unfold deletePos
  by_cases h : i.val < p.val
  · simp only [h, ite_true]
    intro heq; have := congrArg Fin.val heq; dsimp at this; omega
  · simp only [h, ite_false]
    intro heq; have := congrArg Fin.val heq; dsimp at this; omega

private def contractPos {k : Nat} (p q : Fin (k + 1)) (hne : q ≠ p) : Fin k :=
  if h : q.val < p.val then
    ⟨q.val, by have := p.isLt; omega⟩
  else
    ⟨q.val - 1, by
      have hne' : q.val ≠ p.val := fun hv => hne (Fin.ext hv)
      have := q.isLt
      omega⟩

private theorem contractPos_deletePos {k : Nat} (p : Fin (k + 1)) (i : Fin k) :
    contractPos p (deletePos p i) (deletePos_ne p i) = i := by
  unfold contractPos deletePos
  by_cases h : i.val < p.val
  · simp only [h, ite_true]
    apply Fin.ext; simp
  · simp only [h, ite_false]
    have h2 : ¬ (i.val + 1 < p.val) := by omega
    apply Fin.ext; simp [h2]

private theorem deletePos_contractPos {k : Nat} (p q : Fin (k + 1)) (hne : q ≠ p) :
    deletePos p (contractPos p q hne) = q := by
  unfold deletePos contractPos
  by_cases h : q.val < p.val
  · simp only [h]
    apply Fin.ext; dsimp; simp [h]
  · simp only [h]
    have hne' : q.val ≠ p.val := fun hv => hne (Fin.ext hv)
    have h2 : ¬ (q.val - 1 < p.val) := by omega
    apply Fin.ext; dsimp; simp only [h2, ite_false]; omega

/-- **Claim 1:** `W(n, m)` is closed under reversal (P1) and admits an explicit bijection
with `Fin w × Perm k` where `w = n - 2m + 2` and `k = n - 1`. -/
theorem claim1_reversal_and_bijection_impl (n m w k : Nat)
    (hm : 1 ≤ m) (h2m : 2 * m ≤ n) (hw : w + 2 * m = n + 2) (hk : k + 1 = n) :
    (∀ σ : Perm n, InWindow n m σ → ∃ τ : Perm n, IsReverse σ τ ∧ InWindow n m τ) ∧
    Nonempty (Bijection {σ : Perm n // InWindow n m σ} (Fin w × Perm k)) := by
  refine ⟨?_, ?_⟩
  · intro σ hσ
    exact ⟨revPerm σ, revPerm_isReverse σ, revPerm_inWindow hσ⟩
  · subst hk
    let x : Fin (k + 1) := ⟨k, Nat.lt_succ_self k⟩
    let toF : {σ : Perm (k + 1) // InWindow (k + 1) m σ} → Fin w × Perm k := fun ⟨σ, hσ⟩ =>
      let p : Fin (k + 1) := σ.inv x
      have hp : m ≤ p.val + 1 ∧ p.val + m ≤ k + 1 := hσ x rfl
      let r : Fin w := ⟨p.val + 1 - m, by omega⟩
      let π : Perm k :=
        { toFun := fun i =>
            ⟨(σ.toFun (deletePos p i)).val, by
              have hne : σ.toFun (deletePos p i) ≠ x := by
                intro heq
                have h1 := congrArg σ.inv heq
                rw [σ.left_inv] at h1
                exact deletePos_ne p i h1
              have hv : (σ.toFun (deletePos p i)).val ≠ k := fun h => hne (Fin.ext h)
              have := (σ.toFun (deletePos p i)).isLt
              omega⟩
          inv := fun a =>
            have hne : σ.inv ⟨a.val, Nat.lt_trans a.isLt (Nat.lt_succ_self k)⟩ ≠ p := by
              intro heq
              have h1 := congrArg σ.toFun heq
              rw [σ.right_inv, σ.right_inv] at h1
              have := congrArg Fin.val h1
              dsimp [x] at this
              have := a.isLt
              omega
            contractPos p (σ.inv ⟨a.val, Nat.lt_trans a.isLt (Nat.lt_succ_self k)⟩) hne
          left_inv := fun i => by
            dsimp
            simp only [σ.left_inv]
            exact contractPos_deletePos p i
          right_inv := fun a => by
            dsimp
            apply Fin.ext; dsimp
            rw [deletePos_contractPos, σ.right_inv] }
      (r, π)
    let invF : Fin w × Perm k → {σ : Perm (k + 1) // InWindow (k + 1) m σ} := fun ⟨r, π⟩ =>
      let p : Fin (k + 1) := ⟨r.val + m - 1, by have := r.isLt; omega⟩
      let σ : Perm (k + 1) :=
        { toFun := fun q =>
            if h : q = p then x
            else
              let j := contractPos p q h
              ⟨(π.toFun j).val, Nat.lt_trans (π.toFun j).isLt (Nat.lt_succ_self k)⟩
          inv := fun a =>
            if h : a.val < k then deletePos p (π.inv ⟨a.val, h⟩)
            else p
          left_inv := fun q => by
            dsimp
            by_cases h : q = p
            · subst h
              simp only [dite_true]
              have hlt : ¬ (x.val < k) := by dsimp [x]; omega
              simp [hlt]
            · simp only [h, dite_false]
              have hlt : (π.toFun (contractPos p q h)).val < k := (π.toFun _).isLt
              simp only [hlt, dite_true]
              have hfin : (⟨(π.toFun (contractPos p q h)).val, hlt⟩ : Fin k) =
                  π.toFun (contractPos p q h) := Fin.ext rfl
              rw [hfin, π.left_inv, deletePos_contractPos]
          right_inv := fun a => by
            dsimp
            by_cases h : a.val < k
            · simp only [h, dite_true]
              have hne := deletePos_ne p (π.inv ⟨a.val, h⟩)
              simp only [hne, dite_false]
              apply Fin.ext; dsimp
              rw [contractPos_deletePos, π.right_inv]
            · simp only [h, dite_false, dite_true]
              apply Fin.ext; dsimp [x]; have ha := a.isLt; omega }
      have hwin : InWindow (k + 1) m σ := by
        intro y hy
        have hyx : y = x := Fin.ext (by dsimp [x]; omega)
        subst hyx
        dsimp [σ, p, x]
        have hlt : ¬ (k < k) := Nat.lt_irrefl k
        simp only [hlt, dite_false]
        have hr := r.isLt
        omega
      ⟨σ, hwin⟩
    refine ⟨⟨toF, invF, ?_, ?_⟩⟩
    · intro ⟨σ, hσ⟩
      apply Subtype.ext
      apply Perm.ext
      intro q
      dsimp [toF, invF]
      have hp_eq : (⟨(σ.inv x).val + 1 - m + m - 1, by
          have := hσ x rfl; have := (σ.inv x).isLt; omega⟩ : Fin (k + 1)) = σ.inv x := by
        apply Fin.ext; dsimp; have := hσ x rfl; omega
      by_cases hq : q = σ.inv x
      · subst hq
        rw [hp_eq]
        simp only [dite_true, σ.right_inv]
      · have hq' : q ≠ ⟨(σ.inv x).val + 1 - m + m - 1, by
            have := hσ x rfl; have := (σ.inv x).isLt; omega⟩ := by
          rw [hp_eq]; exact hq
        simp only [hq', dite_false]
        have hd : deletePos (σ.inv x)
            (contractPos ⟨(σ.inv x).val + 1 - m + m - 1, by
              have := hσ x rfl; have := (σ.inv x).isLt; omega⟩ q hq') = q := by
          have hsub : contractPos ⟨(σ.inv x).val + 1 - m + m - 1, by
              have := hσ x rfl; have := (σ.inv x).isLt; omega⟩ q hq' =
              contractPos (σ.inv x) q hq := by
            have hcongr_p : ∀ (p1 p2 : Fin (k + 1)) (h1 : q ≠ p1) (h2 : q ≠ p2),
                p1 = p2 → contractPos p1 q h1 = contractPos p2 q h2 := by
              intro p1 p2 h1 h2 hp; subst hp; rfl
            exact hcongr_p _ _ hq' hq hp_eq
          rw [hsub, deletePos_contractPos]
        apply Fin.ext
        simpa using congrArg Fin.val (congrArg σ.toFun hd)
    · intro ⟨r, π⟩
      dsimp [toF, invF]
      have hlt : ¬ (k < k) := Nat.lt_irrefl k
      apply Prod.ext
      · apply Fin.ext; dsimp [x]; simp only [hlt, dite_false]; omega
      · apply Perm.ext
        intro i
        dsimp [x]
        simp only [hlt, dite_false]
        have hne := deletePos_ne ⟨r.val + m - 1, by have := r.isLt; omega⟩ i
        simp only [hne, dite_false]
        apply Fin.ext; dsimp
        rw [contractPos_deletePos]

/-! ### Helper Lemmas on `signVec`, `swapAdjPerm`, and `invDist` -/

theorem signVec_neg_iff {n : Nat} (σ : Perm n) (e : Pair n) :
    signVec σ e = Sign.neg ↔ σ.inv e.snd < σ.inv e.fst := by
  unfold signVec
  by_cases h : σ.inv e.fst < σ.inv e.snd
  · simp only [h, ite_true]
    constructor
    · intro heq; cases heq
    · intro h2; exact absurd (Nat.lt_trans h h2) (Nat.lt_irrefl _)
  · simp only [h, ite_false]
    constructor
    · intro _
      have hne : σ.inv e.fst ≠ σ.inv e.snd := by
        intro heq
        have h1 := σ.inv_inj heq
        have := congrArg Fin.val h1
        have := e.lt
        omega
      have hne' : (σ.inv e.fst).val ≠ (σ.inv e.snd).val := fun hv => hne (Fin.ext hv)
      change (σ.inv e.snd).val < (σ.inv e.fst).val
      change ¬ ((σ.inv e.fst).val < (σ.inv e.snd).val) at h
      omega
    · intro _; exact trivial

theorem signVec_swapAdjPerm_other {n : Nat} (σ : Perm n) (k : Nat) (hk : k + 1 < n)
    (e : Pair n)
    (hne : ¬ ((e.fst = σ.toFun ⟨k, Nat.lt_trans (Nat.lt_succ_self k) hk⟩ ∧
               e.snd = σ.toFun ⟨k + 1, hk⟩) ∨
              (e.fst = σ.toFun ⟨k + 1, hk⟩ ∧
               e.snd = σ.toFun ⟨k, Nat.lt_trans (Nat.lt_succ_self k) hk⟩))) :
    signVec (swapAdjPerm σ k hk) e = signVec σ e := by
  let a := σ.toFun ⟨k, Nat.lt_trans (Nat.lt_succ_self k) hk⟩
  let b := σ.toFun ⟨k + 1, hk⟩
  have hinv : ∀ z : Fin n, (swapAdjPerm σ k hk).inv z =
      swapFin ⟨k, Nat.lt_trans (Nat.lt_succ_self k) hk⟩ ⟨k + 1, hk⟩ (σ.inv z) := fun _ => rfl
  have h1 : ∀ z : Fin n, z = a ↔ σ.inv z = ⟨k, Nat.lt_trans (Nat.lt_succ_self k) hk⟩ := by
    intro z; constructor
    · intro hz; rw [hz, σ.left_inv]
    · intro hz; have := congrArg σ.toFun hz; rw [σ.right_inv] at this; exact this
  have h2 : ∀ z : Fin n, z = b ↔ σ.inv z = ⟨k + 1, hk⟩ := by
    intro z; constructor
    · intro hz; rw [hz, σ.left_inv]
    · intro hz; have := congrArg σ.toFun hz; rw [σ.right_inv] at this; exact this
  unfold signVec
  rw [hinv e.fst, hinv e.snd]
  have hiff : (swapFin ⟨k, Nat.lt_trans (Nat.lt_succ_self k) hk⟩ ⟨k + 1, hk⟩ (σ.inv e.fst) <
      swapFin ⟨k, Nat.lt_trans (Nat.lt_succ_self k) hk⟩ ⟨k + 1, hk⟩ (σ.inv e.snd)) ↔
      (σ.inv e.fst < σ.inv e.snd) := by
    unfold swapFin
    have hneq_fin : (⟨k + 1, hk⟩ : Fin n) ≠ ⟨k, Nat.lt_trans (Nat.lt_succ_self k) hk⟩ := by
      intro h; have := congrArg Fin.val h; dsimp at this; omega
    by_cases hf1 : σ.inv e.fst = ⟨k, Nat.lt_trans (Nat.lt_succ_self k) hk⟩
    · by_cases hs2 : σ.inv e.snd = ⟨k + 1, hk⟩
      · exfalso; exact hne (Or.inl ⟨(h1 _).mpr hf1, (h2 _).mpr hs2⟩)
      · by_cases hs1 : σ.inv e.snd = ⟨k, Nat.lt_trans (Nat.lt_succ_self k) hk⟩
        · have heq := σ.inv_inj (hf1.trans hs1.symm)
          have := e.lt; have := congrArg Fin.val heq; omega
        · simp only [hf1, hs1, hs2, ite_true, ite_false]
          change (k + 1 < (σ.inv e.snd).val) ↔ (k < (σ.inv e.snd).val)
          have hs1' : (σ.inv e.snd).val ≠ k := fun hv => hs1 (Fin.ext hv)
          have hs2' : (σ.inv e.snd).val ≠ k + 1 := fun hv => hs2 (Fin.ext hv)
          omega
    · by_cases hf2 : σ.inv e.fst = ⟨k + 1, hk⟩
      · by_cases hs1 : σ.inv e.snd = ⟨k, Nat.lt_trans (Nat.lt_succ_self k) hk⟩
        · exfalso; exact hne (Or.inr ⟨(h2 _).mpr hf2, (h1 _).mpr hs1⟩)
        · by_cases hs2 : σ.inv e.snd = ⟨k + 1, hk⟩
          · have heq := σ.inv_inj (hf2.trans hs2.symm)
            have := e.lt; have := congrArg Fin.val heq; omega
          · simp only [hf2, hs1, hs2, hneq_fin, ite_true, ite_false]
            change (k < (σ.inv e.snd).val) ↔ (k + 1 < (σ.inv e.snd).val)
            have hs1' : (σ.inv e.snd).val ≠ k := fun hv => hs1 (Fin.ext hv)
            have hs2' : (σ.inv e.snd).val ≠ k + 1 := fun hv => hs2 (Fin.ext hv)
            omega
      · by_cases hs1 : σ.inv e.snd = ⟨k, Nat.lt_trans (Nat.lt_succ_self k) hk⟩
        · simp only [hf1, hf2, hs1, ite_true, ite_false]
          change ((σ.inv e.fst).val < k + 1) ↔ ((σ.inv e.fst).val < k)
          have hf1' : (σ.inv e.fst).val ≠ k := fun hv => hf1 (Fin.ext hv)
          have hf2' : (σ.inv e.fst).val ≠ k + 1 := fun hv => hf2 (Fin.ext hv)
          omega
        · by_cases hs2 : σ.inv e.snd = ⟨k + 1, hk⟩
          · simp only [hf1, hf2, hs2, hneq_fin, ite_true, ite_false]
            change ((σ.inv e.fst).val < k) ↔ ((σ.inv e.fst).val < k + 1)
            have hf1' : (σ.inv e.fst).val ≠ k := fun hv => hf1 (Fin.ext hv)
            have hf2' : (σ.inv e.fst).val ≠ k + 1 := fun hv => hf2 (Fin.ext hv)
            omega
          · simp [hf1, hf2, hs1, hs2]
  by_cases h : σ.inv e.fst < σ.inv e.snd
  · simp [h, hiff.mpr h]
  · have h' : ¬ (swapFin ⟨k, Nat.lt_trans (Nat.lt_succ_self k) hk⟩ ⟨k + 1, hk⟩ (σ.inv e.fst) <
        swapFin ⟨k, Nat.lt_trans (Nat.lt_succ_self k) hk⟩ ⟨k + 1, hk⟩ (σ.inv e.snd)) :=
      fun hh => h (hiff.mp hh)
    simp [h, h']

theorem signVec_swapAdjPerm_swapped {n : Nat} (σ : Perm n) (k : Nat) (hk : k + 1 < n)
    (e : Pair n)
    (hpair : (e.fst = σ.toFun ⟨k, Nat.lt_trans (Nat.lt_succ_self k) hk⟩ ∧
              e.snd = σ.toFun ⟨k + 1, hk⟩) ∨
             (e.fst = σ.toFun ⟨k + 1, hk⟩ ∧
              e.snd = σ.toFun ⟨k, Nat.lt_trans (Nat.lt_succ_self k) hk⟩)) :
    signVec (swapAdjPerm σ k hk) e = (signVec σ e).negate := by
  have hinv : ∀ z : Fin n, (swapAdjPerm σ k hk).inv z =
      swapFin ⟨k, Nat.lt_trans (Nat.lt_succ_self k) hk⟩ ⟨k + 1, hk⟩ (σ.inv z) := fun _ => rfl
  have hne : (⟨k + 1, hk⟩ : Fin n) ≠ ⟨k, Nat.lt_trans (Nat.lt_succ_self k) hk⟩ := by
    intro h; have := congrArg Fin.val h; dsimp at this; omega
  unfold signVec
  rw [hinv e.fst, hinv e.snd]
  rcases hpair with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h1, h2, σ.left_inv, σ.left_inv]
    dsimp [swapFin]
    simp only [ite_true, hne, ite_false]
    have hlt1 : (⟨k, Nat.lt_trans (Nat.lt_succ_self k) hk⟩ : Fin n) < ⟨k + 1, hk⟩ :=
      Nat.lt_succ_self k
    have hlt2 : ¬ ((⟨k + 1, hk⟩ : Fin n) < ⟨k, Nat.lt_trans (Nat.lt_succ_self k) hk⟩) := by
      change ¬ (k + 1 < k); omega
    simp only [hlt1, hlt2, ite_true, ite_false]; rfl
  · rw [h1, h2, σ.left_inv, σ.left_inv]
    dsimp [swapFin]
    simp only [ite_true, hne, ite_false]
    have hlt1 : (⟨k, Nat.lt_trans (Nat.lt_succ_self k) hk⟩ : Fin n) < ⟨k + 1, hk⟩ :=
      Nat.lt_succ_self k
    have hlt2 : ¬ ((⟨k + 1, hk⟩ : Fin n) < ⟨k, Nat.lt_trans (Nat.lt_succ_self k) hk⟩) := by
      change ¬ (k + 1 < k); omega
    simp only [hlt1, hlt2, ite_true, ite_false]; rfl

theorem invDist_self {n : Nat} (σ : Perm n) : invDist σ σ = 0 := by
  unfold invDist
  apply sumFin_eq_zero_iff.mpr
  intro i
  apply sumFin_eq_zero_iff.mpr
  intro j
  by_cases h : i.val < j.val <;> simp [h]

/-- Changing a single pair `(p, q)` with `p < q` in a double `sumFin`. -/
private theorem invDist_swapAdjPerm_rel {n : Nat} (σ τ : Perm n) (k : Nat) (hk : k + 1 < n) :
    let a := σ.toFun ⟨k, Nat.lt_trans (Nat.lt_succ_self k) hk⟩
    let b := σ.toFun ⟨k + 1, hk⟩
    (τ.inv b < τ.inv a → invDist (swapAdjPerm σ k hk) τ + 1 = invDist σ τ) ∧
    (τ.inv a < τ.inv b → invDist σ τ + 1 = invDist (swapAdjPerm σ k hk) τ) := by
  intro a b
  have hab : a ≠ b := by
    intro heq
    have h1 := σ.toFun_inj heq
    have := congrArg Fin.val h1; dsimp at this; omega
  -- Define ordered pair (p, q) of {a, b}
  have hord : (a.val < b.val) ∨ (b.val < a.val) := by
    have hne : a.val ≠ b.val := fun hv => hab (Fin.ext hv)
    omega
  let p : Fin n := if a.val < b.val then a else b
  let q : Fin n := if a.val < b.val then b else a
  have hpq : p.val < q.val := by
    dsimp [p, q]
    rcases hord with h | h
    · simp [h]
    · have h' : ¬ (a.val < b.val) := by omega
      simp [h', h]
  have hpair_pq : (p = a ∧ q = b) ∨ (p = b ∧ q = a) := by
    dsimp [p, q]
    rcases hord with h | h
    · left; simp [h]
    · right; have h' : ¬ (a.val < b.val) := by omega
      simp [h']
  -- Term-by-term comparison on invDist
  let term : Perm n → Fin n → Fin n → Nat := fun ρ i j =>
    if h : i.val < j.val then
      if signVec ρ ⟨i, j, h⟩ ≠ signVec τ ⟨i, j, h⟩ then 1 else 0
    else 0
  have hother : ∀ i j : Fin n, ¬ (i = p ∧ j = q) →
      term (swapAdjPerm σ k hk) i j = term σ i j := by
    intro i j hne
    dsimp [term]
    by_cases hij : i.val < j.val
    · simp only [hij, dite_true]
      have hne_ab : ¬ ((i = a ∧ j = b) ∨ (i = b ∧ j = a)) := by
        rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · rcases hpair_pq with ⟨hp, hq⟩ | ⟨hp, hq⟩
          · exact hne ⟨hp.symm, hq.symm⟩
          · omega
        · rcases hpair_pq with ⟨hp, hq⟩ | ⟨hp, hq⟩
          · omega
          · exact hne ⟨hp.symm, hq.symm⟩
      rw [signVec_swapAdjPerm_other σ k hk ⟨i, j, hij⟩ hne_ab]
    · simp [hij]
  -- Relate sumFin of term (swapAdjPerm σ k hk) and term σ at the single entry (p, q)
  have hsum_rel :
      invDist (swapAdjPerm σ k hk) τ + term σ p q =
      invDist σ τ + term (swapAdjPerm σ k hk) p q := by
    unfold invDist
    -- Update inner row at i = p
    have hrow_eq : ∀ i : Fin n, i ≠ p →
        sumFin n (term (swapAdjPerm σ k hk) i) = sumFin n (term σ i) := by
      intro i hip
      apply sumFin_congr
      intro j
      exact hother i j (fun ⟨h1, _⟩ => hip h1)
    have hrow_p :
        sumFin n (term (swapAdjPerm σ k hk) p) + term σ p q =
        sumFin n (term σ p) + term (swapAdjPerm σ k hk) p q := by
      have hcongr : sumFin n (term (swapAdjPerm σ k hk) p) =
          sumFin n (fun j => if j = q then term (swapAdjPerm σ k hk) p q else term σ p j) := by
        apply sumFin_congr
        intro j
        by_cases hj : j = q
        · subst hj; simp
        · simp only [hj, ite_false]
          exact hother p j (fun ⟨_, h2⟩ => hj h2)
      rw [hcongr]
      exact sumFin_update (term σ p) q (term (swapAdjPerm σ k hk) p q)
    have houter : sumFin n (fun i => sumFin n (term (swapAdjPerm σ k hk) i)) =
        sumFin n (fun i => if i = p then sumFin n (term (swapAdjPerm σ k hk) p) else sumFin n (term σ i)) := by
      apply sumFin_congr
      intro i
      by_cases hi : i = p
      · subst hi; simp
      · simp only [hi, ite_false]
        exact hrow_eq i hi
    have hupd := sumFin_update (fun i => sumFin n (term σ i)) p (sumFin n (term (swapAdjPerm σ k hk) p))
    change sumFin n (fun i => sumFin n (term (swapAdjPerm σ k hk) i)) + term σ p q =
      sumFin n (fun i => sumFin n (term σ i)) + term (swapAdjPerm σ k hk) p q
    rw [houter]
    omega
  -- Evaluate term σ p q and term (swapAdjPerm σ k hk) p q
  have hflip : signVec (swapAdjPerm σ k hk) ⟨p, q, hpq⟩ = (signVec σ ⟨p, q, hpq⟩).negate :=
    signVec_swapAdjPerm_swapped σ k hk ⟨p, q, hpq⟩ hpair_pq
  have hσ_pos : signVec σ ⟨p, q, hpq⟩ = if p = a then Sign.pos else Sign.neg := by
    unfold signVec
    dsimp only
    rcases hpair_pq with ⟨hp, hq⟩ | ⟨hp, hq⟩
    · simp only [hp, hq, ite_true]
      dsimp [a, b]
      rw [σ.left_inv, σ.left_inv]
      have hlt : (⟨k, Nat.lt_trans (Nat.lt_succ_self k) hk⟩ : Fin n) < ⟨k + 1, hk⟩ := Nat.lt_succ_self k
      simp [hlt]
    · have hne_pa : p ≠ a := by rw [hp]; exact hab.symm
      rw [show (if p = a then Sign.pos else Sign.neg) = Sign.neg by simp [hne_pa]]
      simp only [hp, hq]
      dsimp [a, b]
      rw [σ.left_inv, σ.left_inv]
      have hnot : ¬ ((⟨k + 1, hk⟩ : Fin n) < ⟨k, Nat.lt_trans (Nat.lt_succ_self k) hk⟩) := by
        change ¬ (k + 1 < k); omega
      simp [hnot]
  constructor
  · intro hinv
    have hdiff : signVec σ ⟨p, q, hpq⟩ ≠ signVec τ ⟨p, q, hpq⟩ := by
      rcases hpair_pq with ⟨hp, hq⟩ | ⟨hp, hq⟩
      · rw [hσ_pos]; simp only [hp, ite_true]
        unfold signVec; dsimp only
        simp only [hq]
        have hnot : ¬ (τ.inv a < τ.inv b) := fun h => Nat.lt_irrefl _ (Nat.lt_trans h hinv)
        simp [hnot]
      · have hne_pa : p ≠ a := by rw [hp]; exact hab.symm
        rw [hσ_pos]; simp only [hne_pa, ite_false]
        unfold signVec; dsimp only
        simp only [hp, hq, hinv, ite_true]
        intro h; cases h
    have hsame : signVec (swapAdjPerm σ k hk) ⟨p, q, hpq⟩ = signVec τ ⟨p, q, hpq⟩ := by
      rw [hflip]
      have h1 := signVec_ne_zero σ ⟨p, q, hpq⟩
      have h2 := signVec_ne_zero τ ⟨p, q, hpq⟩
      cases hs : signVec σ ⟨p, q, hpq⟩ <;> cases ht : signVec τ ⟨p, q, hpq⟩ <;>
        simp [hs, ht, Sign.negate] at h1 h2 hdiff ⊢
    have ht1 : term σ p q = 1 := by dsimp [term]; simp [hpq, hdiff]
    have ht2 : term (swapAdjPerm σ k hk) p q = 0 := by dsimp [term]; simp [hpq, hsame]
    omega
  · intro hord_ab
    have hsame : signVec σ ⟨p, q, hpq⟩ = signVec τ ⟨p, q, hpq⟩ := by
      rcases hpair_pq with ⟨hp, hq⟩ | ⟨hp, hq⟩
      · rw [hσ_pos]; simp only [hp, ite_true]
        unfold signVec; dsimp only; simp [hq, hord_ab]
      · have hne_pa : p ≠ a := by rw [hp]; exact hab.symm
        rw [hσ_pos]; simp only [hne_pa, ite_false]
        unfold signVec; dsimp only; simp only [hp, hq]
        have hnot : ¬ (τ.inv b < τ.inv a) := fun h => Nat.lt_irrefl _ (Nat.lt_trans h hord_ab)
        simp [hnot]
    have hdiff : signVec (swapAdjPerm σ k hk) ⟨p, q, hpq⟩ ≠ signVec τ ⟨p, q, hpq⟩ := by
      rw [hflip, ← hsame]
      have h1 := signVec_ne_zero σ ⟨p, q, hpq⟩
      cases hs : signVec σ ⟨p, q, hpq⟩ <;> simp [hs, Sign.negate] at h1 ⊢
    have ht1 : term σ p q = 0 := by dsimp [term]; simp [hpq, hsame]
    have ht2 : term (swapAdjPerm σ k hk) p q = 1 := by dsimp [term]; simp [hpq, hdiff]
    omega

theorem invDist_le_of_adjSwap {n : Nat} {σ μ : Perm n} (h : IsAdjSwap σ μ) (τ : Perm n) :
    invDist σ τ ≤ invDist μ τ + 1 := by
  rcases h with ⟨k, hk, h1, h2, h3⟩
  have hμ : μ = swapAdjPerm σ k hk := isAdjSwap_eq_swapAdjPerm h1 h2 h3
  subst hμ
  have hrel := invDist_swapAdjPerm_rel σ τ k hk
  let a := σ.toFun ⟨k, Nat.lt_trans (Nat.lt_succ_self k) hk⟩
  let b := σ.toFun ⟨k + 1, hk⟩
  have hne : τ.inv a ≠ τ.inv b := by
    intro heq
    have h1 := σ.toFun_inj (τ.inv_inj heq)
    have := congrArg Fin.val h1; dsimp at this; omega
  have hne' : (τ.inv a).val ≠ (τ.inv b).val := fun hv => hne (Fin.ext hv)
  by_cases hlt : τ.inv b < τ.inv a
  · have := hrel.1 hlt; omega
  · have hgt : τ.inv a < τ.inv b := by
      change (τ.inv a).val < (τ.inv b).val
      change ¬ ((τ.inv b).val < (τ.inv a).val) at hlt
      omega
    have := hrel.2 hgt; omega

theorem walk_length_ge_invDist {n : Nat} {S : Perm n → Prop} {L : Nat} {σ τ : Perm n}
    (hw : WalkIn S L σ τ) : invDist σ τ ≤ L := by
  induction hw with
  | nil _ => rw [invDist_self]; exact Nat.le_refl 0
  | @cons _ _ _ τ' _ hadj _ ih =>
    have hstep := invDist_le_of_adjSwap hadj τ'
    omega

/-! ### Key Step Lemma: Admissible Inverted Adjacent Swap in `W(n, m)` -/

private theorem exists_admissible_inverted_swap {n m : Nat}
    (hm : 1 ≤ m) (h2m : 2 * m ≤ n)
    {σ τ : Perm n} (hσ : InWindow n m σ) (hτ : InWindow n m τ) (hne : σ ≠ τ) :
    ∃ (k : Nat) (hk : k + 1 < n),
      InWindow n m (swapAdjPerm σ k hk) ∧
      τ.inv (σ.toFun ⟨k + 1, hk⟩) < τ.inv (σ.toFun ⟨k, Nat.lt_trans (Nat.lt_succ_self k) hk⟩) := by
  have hn : 1 ≤ n := by omega
  let x : Fin n := ⟨n - 1, by omega⟩
  have hx : x.val + 1 = n := by dsimp [x]; omega
  -- First, there exists at least one inverted adjacent pair (else σ = τ)
  have hex_inv : ∃ (k : Nat) (hk : k + 1 < n),
      τ.inv (σ.toFun ⟨k + 1, hk⟩) < τ.inv (σ.toFun ⟨k, Nat.lt_trans (Nat.lt_succ_self k) hk⟩) := by
    by_cases h : ∃ (k : Nat) (hk : k + 1 < n),
        τ.inv (σ.toFun ⟨k + 1, hk⟩) < τ.inv (σ.toFun ⟨k, Nat.lt_trans (Nat.lt_succ_self k) hk⟩)
    · exact h
    · exfalso
      apply hne
      have hmono : ∀ (k : Nat) (hk : k + 1 < n),
          (τ.inv (σ.toFun ⟨k, Nat.lt_trans (Nat.lt_succ_self k) hk⟩)).val <
          (τ.inv (σ.toFun ⟨k + 1, hk⟩)).val := by
        intro k hk
        have hnot : ¬ (τ.inv (σ.toFun ⟨k + 1, hk⟩) <
            τ.inv (σ.toFun ⟨k, Nat.lt_trans (Nat.lt_succ_self k) hk⟩)) := fun hi => h ⟨k, hk, hi⟩
        have hne_v : (τ.inv (σ.toFun ⟨k, Nat.lt_trans (Nat.lt_succ_self k) hk⟩)).val ≠
            (τ.inv (σ.toFun ⟨k + 1, hk⟩)).val := by
          intro heq
          have := σ.toFun_inj (τ.inv_inj (Fin.ext heq))
          have := congrArg Fin.val this; dsimp at this; omega
        change ¬ ((τ.inv (σ.toFun ⟨k + 1, hk⟩)).val <
            (τ.inv (σ.toFun ⟨k, Nat.lt_trans (Nat.lt_succ_self k) hk⟩)).val) at hnot
        omega
      have hid := strictMono_fin_eq_id (fun i => τ.inv (σ.toFun i)) hmono
      apply Perm.ext
      intro i
      have h1 := congrArg τ.toFun (hid i)
      rw [τ.right_inv] at h1
      exact h1
  -- Suppose no admissible inverted swap exists
  by_cases hadm : ∃ (k : Nat) (hk : k + 1 < n),
      InWindow n m (swapAdjPerm σ k hk) ∧
      τ.inv (σ.toFun ⟨k + 1, hk⟩) < τ.inv (σ.toFun ⟨k, Nat.lt_trans (Nat.lt_succ_self k) hk⟩)
  · exact hadm
  · exfalso
    -- Helper: how swapAdjPerm moves x
    let p : Nat := (σ.inv x).val
    have hp_win : m ≤ p + 1 ∧ p + m ≤ n := hσ x hx
    have hswap_win_of_ne : ∀ (k : Nat) (hk : k + 1 < n),
        (k ≠ p ∧ k + 1 ≠ p) → InWindow n m (swapAdjPerm σ k hk) := by
      intro k hk ⟨hkp, hk1p⟩ y hy
      have hyx : y = x := Fin.ext (by dsimp [x]; omega)
      subst hyx
      have h1 : σ.inv x ≠ ⟨k, Nat.lt_trans (Nat.lt_succ_self k) hk⟩ := by
        intro h; exact hkp (congrArg Fin.val h).symm
      have h2 : σ.inv x ≠ ⟨k + 1, hk⟩ := by
        intro h; exact hk1p (congrArg Fin.val h).symm
      have hpos : (swapAdjPerm σ k hk).inv x = σ.inv x := by
        dsimp [swapAdjPerm, Perm.comp, Perm.swap, swapFin]
        simp [h1, h2]
      rw [hpos]; exact hp_win
    have hswap_right : ∀ (hk : p + 1 < n), p + 1 + m ≤ n → InWindow n m (swapAdjPerm σ p hk) := by
      intro hk hpm y hy
      have hyx : y = x := Fin.ext (by dsimp [x]; omega)
      subst hyx
      have hpos : (swapAdjPerm σ p hk).inv x = ⟨p + 1, hk⟩ := by
        dsimp [swapAdjPerm, Perm.comp, Perm.swap, swapFin]
        have heq : σ.inv x = ⟨p, Nat.lt_trans (Nat.lt_succ_self p) hk⟩ := Fin.ext rfl
        simp [heq]
      rw [hpos]; dsimp; omega
    have hswap_left : ∀ (hk : p < n), 1 ≤ p → m ≤ p →
        InWindow n m (swapAdjPerm σ (p - 1) (by omega)) := by
      intro hk hp1 hmp y hy
      have hyx : y = x := Fin.ext (by dsimp [x]; omega)
      subst hyx
      have hpos : (swapAdjPerm σ (p - 1) (by omega)).inv x = ⟨p - 1, by omega⟩ := by
        dsimp [swapAdjPerm, Perm.comp, Perm.swap, swapFin]
        have heq2 : σ.inv x = ⟨p - 1 + 1, by omega⟩ := Fin.ext (by dsimp [p]; omega)
        simp [heq2]
      rw [hpos]; dsimp; omega
    -- Any inverted swap k0 must violate InWindow, so either (p = m - 1, k0 = p - 1) or (p = n - m, k0 = p)
    rcases hex_inv with ⟨k0, hk0, hinv0⟩
    have hnotwin0 : ¬ InWindow n m (swapAdjPerm σ k0 hk0) := fun hw => hadm ⟨k0, hk0, hw, hinv0⟩
    have hcases : (m = p + 1 ∧ k0 + 1 = p) ∨ (p + m = n ∧ k0 = p) := by
      by_cases hkp : k0 = p
      · right
        refine ⟨?_, hkp⟩
        by_cases hpm : p + 1 + m ≤ n
        · exfalso; subst hkp; exact hnotwin0 (hswap_right hk0 hpm)
        · omega
      · by_cases hk1p : k0 + 1 = p
        · left
          refine ⟨?_, hk1p⟩
          by_cases hmp : m ≤ p
          · exfalso
            have hp1 : 1 ≤ p := by omega
            have hsw := hswap_left (σ.inv x).isLt hp1 hmp
            have heqk : k0 = p - 1 := by omega
            have heqperm : swapAdjPerm σ k0 hk0 = swapAdjPerm σ (p - 1) (by omega) := by
              apply Perm.ext; intro i
              dsimp [swapAdjPerm, Perm.comp, Perm.swap, swapFin]
              have ha : (⟨k0, Nat.lt_trans (Nat.lt_succ_self k0) hk0⟩ : Fin n) = ⟨p - 1, by omega⟩ :=
                Fin.ext heqk
              have hb : (⟨k0 + 1, hk0⟩ : Fin n) = ⟨p - 1 + 1, by omega⟩ := Fin.ext (by dsimp; omega)
              rw [ha, hb]
            rw [heqperm] at hnotwin0
            exact hnotwin0 hsw
          · omega
        · exfalso; exact hnotwin0 (hswap_win_of_ne k0 hk0 ⟨hkp, hk1p⟩)
    -- Helper: order monotonicity across a contiguous range without inverted steps
    have hrange_mono : ∀ (a b : Nat) (hb : b < n) (hab : a ≤ b),
        (∀ j : Nat, ∀ hj : j + 1 < n, a ≤ j → j + 1 ≤ b →
          (τ.inv (σ.toFun ⟨j, Nat.lt_trans (Nat.lt_succ_self j) hj⟩)).val <
          (τ.inv (σ.toFun ⟨j + 1, hj⟩)).val) →
        (τ.inv (σ.toFun ⟨a, Nat.lt_of_le_of_lt hab hb⟩)).val ≤
        (τ.inv (σ.toFun ⟨b, hb⟩)).val := by
      intro a b
      induction b with
      | zero =>
        intro hb hab _
        have ha : a = 0 := by omega
        subst ha; exact Nat.le_refl _
      | succ b ih =>
        intro hb hab hstep
        by_cases heq : a = b + 1
        · subst heq; exact Nat.le_refl _
        · have hab' : a ≤ b := by omega
          have h1 := ih (Nat.lt_trans (Nat.lt_succ_self b) hb) hab'
            (fun j hj hja hjb => hstep j hj hja (Nat.le_trans hjb (Nat.le_succ b)))
          have h2 := hstep b hb hab' (Nat.le_refl (b + 1))
          omega
    rcases hcases with ⟨hmp, hk0p⟩ | ⟨hpm, hk0p⟩
    · -- LEFT EDGE: p = m - 1, k0 = p - 1 = m - 2, and every j ≠ k0 is NOT inverted
      have hnotinv : ∀ (j : Nat) (hj : j + 1 < n), j ≠ k0 →
          (τ.inv (σ.toFun ⟨j, Nat.lt_trans (Nat.lt_succ_self j) hj⟩)).val <
          (τ.inv (σ.toFun ⟨j + 1, hj⟩)).val := by
        intro j hj hjk
        have hwj : InWindow n m (swapAdjPerm σ j hj) := by
          by_cases hjp : j = p
          · subst hjp
            exact hswap_right hj (by omega)
          · exact hswap_win_of_ne j hj ⟨hjp, by omega⟩
        have hno : ¬ (τ.inv (σ.toFun ⟨j + 1, hj⟩) <
            τ.inv (σ.toFun ⟨j, Nat.lt_trans (Nat.lt_succ_self j) hj⟩)) :=
          fun hi => hadm ⟨j, hj, hwj, hi⟩
        have hnev : (τ.inv (σ.toFun ⟨j, Nat.lt_trans (Nat.lt_succ_self j) hj⟩)).val ≠
            (τ.inv (σ.toFun ⟨j + 1, hj⟩)).val := by
          intro heq
          have := σ.toFun_inj (τ.inv_inj (Fin.ext heq))
          have := congrArg Fin.val this; dsimp at this; omega
        change ¬ ((τ.inv (σ.toFun ⟨j + 1, hj⟩)).val <
            (τ.inv (σ.toFun ⟨j, Nat.lt_trans (Nat.lt_succ_self j) hj⟩)).val) at hno
        omega
      -- Every letter y with τ.inv y < τ.inv x must have (σ.inv y).val < k0
      have hlt_k0 : ∀ y : Fin n, (τ.inv y).val < (τ.inv x).val → (σ.inv y).val < k0 := by
        intro y hy
        have hnot_ge_p : ¬ (p ≤ (σ.inv y).val) := by
          intro hge
          have hle := hrange_mono p (σ.inv y).val (σ.inv y).isLt hge
            (fun j hj hjp _ => hnotinv j hj (by omega))
          have hsp : σ.toFun ⟨p, Nat.lt_of_le_of_lt hge (σ.inv y).isLt⟩ = x := by
            have : (⟨p, Nat.lt_of_le_of_lt hge (σ.inv y).isLt⟩ : Fin n) = σ.inv x := Fin.ext rfl
            rw [this, σ.right_inv]
          have hsy : σ.toFun ⟨(σ.inv y).val, (σ.inv y).isLt⟩ = y := by
            have : (⟨(σ.inv y).val, (σ.inv y).isLt⟩ : Fin n) = σ.inv y := Fin.ext rfl
            rw [this, σ.right_inv]
          rw [hsp, hsy] at hle
          omega
        have hne_k0 : (σ.inv y).val ≠ k0 := by
          intro heq
          have hsy : σ.toFun ⟨k0, Nat.lt_trans (Nat.lt_succ_self k0) hk0⟩ = y := by
            have : (⟨k0, Nat.lt_trans (Nat.lt_succ_self k0) hk0⟩ : Fin n) = σ.inv y := Fin.ext heq.symm
            rw [this, σ.right_inv]
          have hsx : σ.toFun ⟨k0 + 1, hk0⟩ = x := by
            have : (⟨k0 + 1, hk0⟩ : Fin n) = σ.inv x := Fin.ext hk0p
            rw [this, σ.right_inv]
          rw [hsy, hsx] at hinv0
          change (τ.inv x).val < (τ.inv y).val at hinv0
          omega
        omega
      -- Pigeonhole: τ.toFun 0 .. τ.toFun (p - 1) gives p distinct elements mapping into Fin k0 (k0 = p - 1)
      have hτx : p ≤ (τ.inv x).val := by have := hτ x hx; omega
      let g : Fin p → Fin k0 := fun t =>
        let y := τ.toFun ⟨t.val, by have := t.isLt; omega⟩
        ⟨(σ.inv y).val, hlt_k0 y (by
          dsimp [y]; rw [τ.left_inv]; dsimp; have := t.isLt; omega)⟩
      have hg_inj' : Function.Injective g := by
        intro t1 t2 ht
        have hv : (σ.inv (τ.toFun ⟨t1.val, by have := t1.isLt; omega⟩)).val =
            (σ.inv (τ.toFun ⟨t2.val, by have := t2.isLt; omega⟩)).val := by
          simpa [g] using congrArg Fin.val ht
        have h1 : (⟨t1.val, by have := t1.isLt; omega⟩ : Fin n) = ⟨t2.val, by have := t2.isLt; omega⟩ :=
          τ.toFun_inj (σ.inv_inj (Fin.ext hv))
        have h1v : t1.val = t2.val := by simpa using congrArg Fin.val h1
        exact Fin.ext h1v
      have hpig := pigeonhole_fin g hg_inj'
      omega
    · -- RIGHT EDGE: p = n - m, k0 = p, and every j ≠ p is NOT inverted
      have hnotinv : ∀ (j : Nat) (hj : j + 1 < n), j ≠ p →
          (τ.inv (σ.toFun ⟨j, Nat.lt_trans (Nat.lt_succ_self j) hj⟩)).val <
          (τ.inv (σ.toFun ⟨j + 1, hj⟩)).val := by
        intro j hj hjp
        have hwj : InWindow n m (swapAdjPerm σ j hj) := by
          by_cases hj1p : j + 1 = p
          · have hp1 : 1 ≤ p := by omega
            have hmp' : m ≤ p := by omega
            have hsw := hswap_left (σ.inv x).isLt hp1 hmp'
            have heqj : j = p - 1 := by omega
            have heqperm : swapAdjPerm σ j hj = swapAdjPerm σ (p - 1) (by omega) := by
              apply Perm.ext; intro i
              dsimp [swapAdjPerm, Perm.comp, Perm.swap, swapFin]
              have ha : (⟨j, Nat.lt_trans (Nat.lt_succ_self j) hj⟩ : Fin n) = ⟨p - 1, by omega⟩ :=
                Fin.ext heqj
              have hb : (⟨j + 1, hj⟩ : Fin n) = ⟨p - 1 + 1, by omega⟩ := Fin.ext (by dsimp; omega)
              rw [ha, hb]
            rw [heqperm]; exact hsw
          · exact hswap_win_of_ne j hj ⟨hjp, hj1p⟩
        have hno : ¬ (τ.inv (σ.toFun ⟨j + 1, hj⟩) <
            τ.inv (σ.toFun ⟨j, Nat.lt_trans (Nat.lt_succ_self j) hj⟩)) :=
          fun hi => hadm ⟨j, hj, hwj, hi⟩
        have hnev : (τ.inv (σ.toFun ⟨j, Nat.lt_trans (Nat.lt_succ_self j) hj⟩)).val ≠
            (τ.inv (σ.toFun ⟨j + 1, hj⟩)).val := by
          intro heq
          have := σ.toFun_inj (τ.inv_inj (Fin.ext heq))
          have := congrArg Fin.val this; dsimp at this; omega
        change ¬ ((τ.inv (σ.toFun ⟨j + 1, hj⟩)).val <
            (τ.inv (σ.toFun ⟨j, Nat.lt_trans (Nat.lt_succ_self j) hj⟩)).val) at hno
        omega
      -- Every letter y with τ.inv x < τ.inv y must have p + 1 < (σ.inv y).val
      have hgt_p1 : ∀ y : Fin n, (τ.inv x).val < (τ.inv y).val → p + 1 < (σ.inv y).val := by
        intro y hy
        have hnot_le_p : ¬ ((σ.inv y).val ≤ p) := by
          intro hle_p
          have hle := hrange_mono (σ.inv y).val p (σ.inv x).isLt hle_p
            (fun j hj _ hjb => hnotinv j hj (by omega))
          have hsp : σ.toFun ⟨p, (σ.inv x).isLt⟩ = x := by
            have : (⟨p, (σ.inv x).isLt⟩ : Fin n) = σ.inv x := Fin.ext rfl
            rw [this, σ.right_inv]
          have hsy : σ.toFun ⟨(σ.inv y).val, Nat.lt_of_le_of_lt hle_p (σ.inv x).isLt⟩ = y := by
            have : (⟨(σ.inv y).val, Nat.lt_of_le_of_lt hle_p (σ.inv x).isLt⟩ : Fin n) = σ.inv y :=
              Fin.ext rfl
            rw [this, σ.right_inv]
          rw [hsp, hsy] at hle
          omega
        have hne_p1 : (σ.inv y).val ≠ p + 1 := by
          intro heq
          have hsy : σ.toFun ⟨k0 + 1, hk0⟩ = y := by
            have : (⟨k0 + 1, hk0⟩ : Fin n) = σ.inv y := Fin.ext (by dsimp; omega)
            rw [this, σ.right_inv]
          have hsx : σ.toFun ⟨k0, Nat.lt_trans (Nat.lt_succ_self k0) hk0⟩ = x := by
            have : (⟨k0, Nat.lt_trans (Nat.lt_succ_self k0) hk0⟩ : Fin n) = σ.inv x := Fin.ext hk0p
            rw [this, σ.right_inv]
          rw [hsy, hsx] at hinv0
          change (τ.inv y).val < (τ.inv x).val at hinv0
          omega
        omega
      -- Pigeonhole: m - 1 letters strictly after x in τ map into {p+2 .. n-1} of size m - 2
      have hτx : (τ.inv x).val + m ≤ n := (hτ x hx).2
      let g : Fin (m - 1) → Fin (m - 2) := fun t =>
        let y := τ.toFun ⟨(τ.inv x).val + 1 + t.val, by have := t.isLt; omega⟩
        ⟨(σ.inv y).val - (p + 2), by
          have hgt := hgt_p1 y (by dsimp [y]; rw [τ.left_inv]; dsimp; omega)
          have := (σ.inv y).isLt
          omega⟩
      have hg_inj : Function.Injective g := by
        intro t1 t2 ht
        have hv : (σ.inv (τ.toFun ⟨(τ.inv x).val + 1 + t1.val, by have := t1.isLt; omega⟩)).val - (p + 2) =
            (σ.inv (τ.toFun ⟨(τ.inv x).val + 1 + t2.val, by have := t2.isLt; omega⟩)).val - (p + 2) := by
          simpa [g] using congrArg Fin.val ht
        have hgt1 := hgt_p1 (τ.toFun ⟨(τ.inv x).val + 1 + t1.val, by have := t1.isLt; omega⟩)
          (by rw [τ.left_inv]; dsimp; omega)
        have hgt2 := hgt_p1 (τ.toFun ⟨(τ.inv x).val + 1 + t2.val, by have := t2.isLt; omega⟩)
          (by rw [τ.left_inv]; dsimp; omega)
        have heq_s : (σ.inv (τ.toFun ⟨(τ.inv x).val + 1 + t1.val, by have := t1.isLt; omega⟩)).val =
            (σ.inv (τ.toFun ⟨(τ.inv x).val + 1 + t2.val, by have := t2.isLt; omega⟩)).val := by
          omega
        have h1 := τ.toFun_inj (σ.inv_inj (Fin.ext heq_s))
        have h2 := congrArg Fin.val h1; dsimp at h2
        exact Fin.ext (by omega)
      have hpig := pigeonhole_fin g hg_inj
      -- Note: m = 1 is impossible here because p + 1 = n contradicts hk0 : p + 1 < n
      omega

private theorem walk_in_window_aux {n m : Nat} (hm : 1 ≤ m) (h2m : 2 * m ≤ n) :
    ∀ (d : Nat) (σ τ : Perm n), invDist σ τ = d →
      InWindow n m σ → InWindow n m τ → WalkIn (InWindow n m) d σ τ := by
  intro d
  induction d with
  | zero =>
    intro σ τ hd hσ hτ
    have heq : σ = τ := by
      apply Perm.eq_of_inv_lt_iff
      intro i j
      -- invDist = 0 implies signVec σ = signVec τ on all pairs
      have hall : ∀ a b : Fin n, ∀ hab : a.val < b.val,
          signVec σ ⟨a, b, hab⟩ = signVec τ ⟨a, b, hab⟩ := by
        intro a b hab
        unfold invDist at hd
        have h1 := (sumFin_eq_zero_iff.mp hd) a
        have h2 := (sumFin_eq_zero_iff.mp h1) b
        simp only [hab, dite_true] at h2
        by_cases hne : signVec σ ⟨a, b, hab⟩ ≠ signVec τ ⟨a, b, hab⟩
        · simp [hne] at h2
        · by_cases heq' : signVec σ ⟨a, b, hab⟩ = signVec τ ⟨a, b, hab⟩
          · exact heq'
          · exact absurd heq' hne
      rcases Nat.lt_trichotomy i.val j.val with hij | hij | hji
      · have hs := hall i j hij
        unfold signVec at hs
        by_cases h1 : σ.inv i < σ.inv j <;> by_cases h2 : τ.inv i < τ.inv j <;>
          simp [h1, h2] at hs ⊢
      · have hij' : i = j := Fin.ext hij
        subst hij'; simp
      · have hs := hall j i hji
        have hne_σ : σ.inv i ≠ σ.inv j := fun h =>
          Nat.ne_of_gt hji (congrArg Fin.val (σ.inv_inj h))
        have hne_τ : τ.inv i ≠ τ.inv j := fun h =>
          Nat.ne_of_gt hji (congrArg Fin.val (τ.inv_inj h))
        unfold signVec at hs
        have hne_σ' : (σ.inv i).val ≠ (σ.inv j).val := fun hv => hne_σ (Fin.ext hv)
        have hne_τ' : (τ.inv i).val ≠ (τ.inv j).val := fun hv => hne_τ (Fin.ext hv)
        by_cases h1 : σ.inv j < σ.inv i <;> by_cases h2 : τ.inv j < τ.inv i <;>
          simp [h1, h2] at hs
        · constructor <;> intro h <;> exact absurd (Nat.lt_trans h (by assumption)) (Nat.lt_irrefl _)
        · have h1' : (σ.inv i).val < (σ.inv j).val := by
            change ¬ ((σ.inv j).val < (σ.inv i).val) at h1; omega
          have h2' : (τ.inv i).val < (τ.inv j).val := by
            change ¬ ((τ.inv j).val < (τ.inv i).val) at h2; omega
          exact ⟨fun _ => h2', fun _ => h1'⟩
    subst heq
    exact WalkIn.nil hσ
  | succ d ih =>
    intro σ τ hd hσ hτ
    have hne : σ ≠ τ := by
      intro heq; subst heq; rw [invDist_self] at hd; omega
    rcases exists_admissible_inverted_swap hm h2m hσ hτ hne with ⟨k, hk, hsw_win, hinv⟩
    have hrel := (invDist_swapAdjPerm_rel σ τ k hk).1 hinv
    have hd' : invDist (swapAdjPerm σ k hk) τ = d := by omega
    exact WalkIn.cons hσ (swapAdjPerm_isAdjSwap σ k hk) (ih (swapAdjPerm σ k hk) τ hd' hsw_win hτ)

/-- Construct an explicit permutation `σ ∈ W(n, m)` and an adjacent swap inside `W(n, m)`
flipping a given pair `e : Pair n` and fixing all other pairs. -/
private theorem exists_edge_flipping_pair {n m : Nat}
    (hn : 4 ≤ n) (hm : 1 ≤ m) (h2m : 2 * m ≤ n) (e : Pair n) :
    ∃ σ τ : Perm n, InWindow n m σ ∧ InWindow n m τ ∧
      IsAdjSwap σ τ ∧ signVec σ e ≠ signVec τ e ∧
      ∀ f : Pair n, f ≠ e → signVec σ f = signVec τ f := by
  let x : Fin n := ⟨n - 1, by omega⟩
  have hx : x.val + 1 = n := by dsimp [x]; omega
  by_cases hsnd : e.snd = x
  · -- Pair is (i, x): put x at position m - 1 and i at position m
    let pos1 : Fin n := ⟨m - 1, by omega⟩
    let pos2 : Fin n := ⟨m, by omega⟩
    let σ1 : Perm n := Perm.swap x pos1
    let σ : Perm n := σ1.comp (Perm.swap (σ1.inv e.fst) pos2)
    have hσ_pos1 : σ.toFun pos1 = x := by
      dsimp [σ, Perm.comp, Perm.swap, swapFin, σ1]
      have hne_p : pos1 ≠ pos2 := by intro h; have := congrArg Fin.val h; dsimp [pos1, pos2] at this; omega
      have hne_f : pos1 ≠ swapFin x pos1 e.fst := by
        intro h
        have h1 := congrArg (swapFin x pos1) h
        rw [swapFin_invol] at h1
        have hxef : x = e.fst := by
          have : swapFin x pos1 pos1 = x := by
            dsimp [swapFin]
            by_cases hxp : pos1 = x
            · rw [hxp]; simp
            · simp [hxp]
          rw [this] at h1; exact h1
        have := congrArg Fin.val hxef; have := e.lt; have := congrArg Fin.val hsnd; omega
      have hσ1_pos1 : σ1.toFun pos1 = x := by
        dsimp [σ1, Perm.swap, swapFin]; by_cases h : pos1 = x <;> simp [h]
      have hne_f' : pos1 ≠ σ1.inv e.fst := hne_f
      change σ1.toFun (swapFin (σ1.inv e.fst) pos2 pos1) = x
      rw [show swapFin (σ1.inv e.fst) pos2 pos1 = pos1 by
        unfold swapFin; simp [hne_f', hne_p]]
      exact hσ1_pos1
    have hσ_pos2 : σ.toFun pos2 = e.fst := by
      change σ1.toFun (swapFin (σ1.inv e.fst) pos2 pos2) = e.fst
      rw [show swapFin (σ1.inv e.fst) pos2 pos2 = σ1.inv e.fst by
        dsimp [swapFin]; by_cases h : pos2 = σ1.inv e.fst <;> simp [h]]
      exact σ1.right_inv e.fst
    have hσ_win : InWindow n m σ := by
      intro y hy
      have hyx : y = x := Fin.ext (by dsimp [x]; omega)
      subst hyx
      have hinvx : σ.inv x = pos1 := by rw [← hσ_pos1, σ.left_inv]
      rw [hinvx]; dsimp [pos1]; omega
    have hk : (m - 1) + 1 < n := by omega
    let τ := swapAdjPerm σ (m - 1) hk
    have hτ_win : InWindow n m τ := by
      intro y hy
      have hyx : y = x := Fin.ext (by dsimp [x]; omega)
      subst hyx
      have hinvx : σ.inv x = ⟨m - 1, Nat.lt_trans (Nat.lt_succ_self (m - 1)) hk⟩ := by
        rw [← hσ_pos1, σ.left_inv]
      have hτx : τ.inv x = ⟨(m - 1) + 1, hk⟩ := by
        dsimp [τ, swapAdjPerm, Perm.comp, Perm.swap, swapFin]
        rw [hinvx]; simp
      rw [hτx]; dsimp; omega
    have hpair_e : (e.fst = σ.toFun ⟨m - 1, Nat.lt_trans (Nat.lt_succ_self (m - 1)) hk⟩ ∧
        e.snd = σ.toFun ⟨(m - 1) + 1, hk⟩) ∨
        (e.fst = σ.toFun ⟨(m - 1) + 1, hk⟩ ∧
        e.snd = σ.toFun ⟨m - 1, Nat.lt_trans (Nat.lt_succ_self (m - 1)) hk⟩) := by
      right
      have hm1 : (⟨(m - 1) + 1, hk⟩ : Fin n) = pos2 := Fin.ext (by dsimp [pos2]; omega)
      rw [hm1, hσ_pos2, hsnd, hσ_pos1]; exact ⟨rfl, rfl⟩
    refine ⟨σ, τ, hσ_win, hτ_win, swapAdjPerm_isAdjSwap σ (m - 1) hk, ?_, ?_⟩
    · rw [signVec_swapAdjPerm_swapped σ (m - 1) hk e hpair_e]
      have hz := signVec_ne_zero σ e
      cases hs : signVec σ e <;> simp [hs, Sign.negate] at hz ⊢
    · intro f hfe
      symm
      apply signVec_swapAdjPerm_other σ (m - 1) hk f
      have hm1 : (⟨(m - 1) + 1, hk⟩ : Fin n) = pos2 := Fin.ext (by dsimp [pos2]; omega)
      rw [hm1, hσ_pos2, hσ_pos1]
      rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · have := f.lt; rw [h1, h2] at this; have := e.lt; rw [hsnd] at this; omega
      · apply hfe
        cases e; cases f; dsimp at h1 h2 hsnd; subst h1; subst hsnd; subst h2; rfl
  · -- Pair has neither endpoint equal to x: put x at m - 1, e.fst at n - 2, e.snd at n - 1
    have hfst_ne_x : e.fst ≠ x := by
      intro h; have h1 := congrArg Fin.val h; have := e.lt; have := e.snd.isLt; dsimp [x] at h1; omega
    let posX : Fin n := ⟨m - 1, by omega⟩
    let posA : Fin n := ⟨n - 2, by omega⟩
    let posB : Fin n := ⟨n - 1, by omega⟩
    have hposXA : posX ≠ posA := by intro h; have := congrArg Fin.val h; dsimp [posX, posA] at this; omega
    have hposXB : posX ≠ posB := by intro h; have := congrArg Fin.val h; dsimp [posX, posB] at this; omega
    have hposAB : posA ≠ posB := by intro h; have := congrArg Fin.val h; dsimp [posA, posB] at this; omega
    let σ1 : Perm n := Perm.swap x posX
    let σ2 : Perm n := σ1.comp (Perm.swap (σ1.inv e.fst) posA)
    let σ : Perm n := σ2.comp (Perm.swap (σ2.inv e.snd) posB)
    have hσ1_X : σ1.toFun posX = x := by
      dsimp [σ1, Perm.swap, swapFin]; by_cases h : posX = x <;> simp [h]
    have hσ2_X : σ2.toFun posX = x := by
      dsimp [σ2, Perm.comp, Perm.swap, swapFin]
      have hne1 : posX ≠ σ1.inv e.fst := by
        intro h; have h1 := congrArg σ1.toFun h; rw [σ1.right_inv, hσ1_X] at h1; exact hfst_ne_x h1.symm
      simp [hne1, hposXA, hσ1_X]
    have hσ2_A : σ2.toFun posA = e.fst := by
      change σ1.toFun (swapFin (σ1.inv e.fst) posA posA) = e.fst
      rw [show swapFin (σ1.inv e.fst) posA posA = σ1.inv e.fst by
        dsimp [swapFin]; by_cases h : posA = σ1.inv e.fst <;> simp [h]]
      exact σ1.right_inv e.fst
    have hσ_X : σ.toFun posX = x := by
      dsimp [σ, Perm.comp, Perm.swap, swapFin]
      have hne1 : posX ≠ σ2.inv e.snd := by
        intro h; have h1 := congrArg σ2.toFun h; rw [σ2.right_inv, hσ2_X] at h1; exact hsnd h1.symm
      simp [hne1, hposXB, hσ2_X]
    have hσ_A : σ.toFun posA = e.fst := by
      dsimp [σ, Perm.comp, Perm.swap, swapFin]
      have hne1 : posA ≠ σ2.inv e.snd := by
        intro h; have h1 := congrArg σ2.toFun h; rw [σ2.right_inv, hσ2_A] at h1
        have := e.lt; have := congrArg Fin.val h1; omega
      simp [hne1, hposAB, hσ2_A]
    have hσ_B : σ.toFun posB = e.snd := by
      change σ2.toFun (swapFin (σ2.inv e.snd) posB posB) = e.snd
      rw [show swapFin (σ2.inv e.snd) posB posB = σ2.inv e.snd by
        dsimp [swapFin]; by_cases h : posB = σ2.inv e.snd <;> simp [h]]
      exact σ2.right_inv e.snd
    have hσ_win : InWindow n m σ := by
      intro y hy
      have hyx : y = x := Fin.ext (by dsimp [x]; omega)
      subst hyx
      have hinvx : σ.inv x = posX := by rw [← hσ_X, σ.left_inv]
      rw [hinvx]; dsimp [posX]; omega
    have hk : (n - 2) + 1 < n := by omega
    let τ := swapAdjPerm σ (n - 2) hk
    have hτ_win : InWindow n m τ := by
      intro y hy
      have hyx : y = x := Fin.ext (by dsimp [x]; omega)
      subst hyx
      have hinvx : σ.inv x = posX := by rw [← hσ_X, σ.left_inv]
      have hτx : τ.inv x = posX := by
        dsimp [τ, swapAdjPerm, Perm.comp, Perm.swap, swapFin]
        rw [hinvx]
        have h1 : posX ≠ ⟨n - 2, Nat.lt_trans (Nat.lt_succ_self (n - 2)) hk⟩ := hposXA
        have h2 : posX ≠ ⟨(n - 2) + 1, hk⟩ := by
          intro h; apply hposXB; exact Fin.ext (by have := congrArg Fin.val h; dsimp [posB] at *; omega)
        simp [h1, h2]
      rw [hτx]; dsimp [posX]; omega
    have hposB' : (⟨(n - 2) + 1, hk⟩ : Fin n) = posB := Fin.ext (by dsimp [posB]; omega)
    have hpair_e : (e.fst = σ.toFun ⟨n - 2, Nat.lt_trans (Nat.lt_succ_self (n - 2)) hk⟩ ∧
        e.snd = σ.toFun ⟨(n - 2) + 1, hk⟩) ∨
        (e.fst = σ.toFun ⟨(n - 2) + 1, hk⟩ ∧
        e.snd = σ.toFun ⟨n - 2, Nat.lt_trans (Nat.lt_succ_self (n - 2)) hk⟩) := by
      left; rw [hposB', hσ_B, hσ_A]; exact ⟨rfl, rfl⟩
    refine ⟨σ, τ, hσ_win, hτ_win, swapAdjPerm_isAdjSwap σ (n - 2) hk, ?_, ?_⟩
    · rw [signVec_swapAdjPerm_swapped σ (n - 2) hk e hpair_e]
      have hz := signVec_ne_zero σ e
      cases hs : signVec σ e <;> simp [hs, Sign.negate] at hz ⊢
    · intro f hfe
      symm
      apply signVec_swapAdjPerm_other σ (n - 2) hk f
      rw [hposB', hσ_B, hσ_A]
      rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · apply hfe; cases e; cases f; dsimp at h1 h2; subst h1; subst h2; rfl
      · have := f.lt; rw [h1, h2] at this; have := e.lt; omega

/-- **Claim 2:** For `n ≥ 4`, `1 ≤ m`, `2 * m ≤ n`, `W(n, m)` has isometric simple-swap walks
(exact distance `invDist`), every pair is flipped by an edge inside `W(n, m)` (no loops,
no parallel or antiparallel pairs), and `signVec` satisfies transitivity. -/
theorem claim2_isometric_simple_sweep_acycloid_impl (n m : Nat)
    (hn : 4 ≤ n) (hm : 1 ≤ m) (h2m : 2 * m ≤ n) :
    (∀ σ τ : Perm n, InWindow n m σ → InWindow n m τ →
      WalkIn (InWindow n m) (invDist σ τ) σ τ) ∧
    (∀ L : Nat, ∀ σ τ : Perm n, WalkIn (InWindow n m) L σ τ → invDist σ τ ≤ L) ∧
    (∀ e : Pair n, ∃ σ τ : Perm n, InWindow n m σ ∧ InWindow n m τ ∧
      IsAdjSwap σ τ ∧ signVec σ e ≠ signVec τ e ∧
      ∀ f : Pair n, f ≠ e → signVec σ f = signVec τ f) ∧
    (∀ σ : Perm n, ∀ i j k : Fin n, ∀ hij : i.val < j.val, ∀ hjk : j.val < k.val,
      signVec σ ⟨i, j, hij⟩ = signVec σ ⟨j, k, hjk⟩ →
      signVec σ ⟨i, k, Nat.lt_trans hij hjk⟩ = signVec σ ⟨i, j, hij⟩) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro σ τ hσ hτ
    exact walk_in_window_aux hm h2m (invDist σ τ) σ τ rfl hσ hτ
  · intro L σ τ hw
    exact walk_length_ge_invDist hw
  · intro e
    exact exists_edge_flipping_pair hn hm h2m e
  · intro σ i j k hij hjk heq
    unfold signVec at heq ⊢
    dsimp only at heq ⊢
    by_cases h1 : σ.inv i < σ.inv j <;> by_cases h2 : σ.inv j < σ.inv k
    · have h12 : σ.inv i < σ.inv k := Nat.lt_trans h1 h2
      simp [h1, h12]
    · simp [h1, h2] at heq
    · simp [h1, h2] at heq
    · have h1' : ¬ ((σ.inv i).val < (σ.inv j).val) := h1
      have h2' : ¬ ((σ.inv j).val < (σ.inv k).val) := h2
      have h3 : ¬ (σ.inv i < σ.inv k) := by
        change ¬ ((σ.inv i).val < (σ.inv k).val)
        omega
      simp [h1, h3]

end SweepAcycloid
