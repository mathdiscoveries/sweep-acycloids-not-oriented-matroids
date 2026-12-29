/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Authors: Tyler B. Hughes
-/
module

public import SweepAcycloid.Defs

/-!
# Basic Permutation, Sum, and Pigeonhole Lemmas

Pure-kernel foundation for `SweepAcycloid`: extensionality, composition, reversal,
adjacent transpositions, `sumFin` algebraic identities, and pigeonhole on `Fin`.
-/

@[expose] public section

namespace SweepAcycloid

/-! ### Extensionality and Basic Permutation Operations -/

theorem Perm.toFun_inj {n : Nat} (σ : Perm n) {i j : Fin n}
    (h : σ.toFun i = σ.toFun j) : i = j := by
  have h1 := congrArg σ.inv h
  rw [σ.left_inv, σ.left_inv] at h1
  exact h1

theorem Perm.inv_inj {n : Nat} (σ : Perm n) {i j : Fin n}
    (h : σ.inv i = σ.inv j) : i = j := by
  have h1 := congrArg σ.toFun h
  rw [σ.right_inv, σ.right_inv] at h1
  exact h1

theorem Perm.ext {n : Nat} {σ τ : Perm n} (h : ∀ i : Fin n, σ.toFun i = τ.toFun i) :
    σ = τ := by
  cases σ with
  | mk tf1 if1 li1 ri1 =>
    cases τ with
    | mk tf2 if2 li2 ri2 =>
      have htf : tf1 = tf2 := funext h
      subst htf
      have hif : if1 = if2 := funext fun x => by
        have h1 : tf1 (if1 x) = tf1 (if2 x) := by rw [ri1, ri2]
        have h2 := congrArg if1 h1
        rw [li1, li1] at h2
        exact h2
      subst hif
      rfl

theorem Perm.ext_inv {n : Nat} {σ τ : Perm n} (h : ∀ i : Fin n, σ.inv i = τ.inv i) :
    σ = τ := by
  apply Perm.ext
  intro i
  have h1 : σ.inv (σ.toFun i) = τ.inv (τ.toFun i) := by rw [σ.left_inv, τ.left_inv]
  rw [h] at h1
  exact τ.inv_inj h1

/-- Identity permutation on `Fin n`. -/
def Perm.id (n : Nat) : Perm n where
  toFun := fun i => i
  inv := fun i => i
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl

/-- Swap two letters/positions `a` and `b` in `Fin n`. -/
def swapFin {n : Nat} (a b x : Fin n) : Fin n :=
  if x = a then b else if x = b then a else x

theorem swapFin_invol {n : Nat} (a b x : Fin n) : swapFin a b (swapFin a b x) = x := by
  unfold swapFin
  by_cases hxa : x = a
  · subst hxa
    by_cases hab : b = x
    · subst hab; simp
    · simp [hab]
  · by_cases hxb : x = b
    · subst hxb; simp
    · simp [hxa, hxb]

/-- Transposition permutation swapping `a` and `b`. -/
def Perm.swap {n : Nat} (a b : Fin n) : Perm n where
  toFun := swapFin a b
  inv := swapFin a b
  left_inv := swapFin_invol a b
  right_inv := swapFin_invol a b

/-- Composition `(σ.comp τ).toFun i = σ.toFun (τ.toFun i)`. -/
def Perm.comp {n : Nat} (σ τ : Perm n) : Perm n where
  toFun := fun i => σ.toFun (τ.toFun i)
  inv := fun i => τ.inv (σ.inv i)
  left_inv := fun i => by simp [σ.left_inv, τ.left_inv]
  right_inv := fun i => by simp [τ.right_inv, σ.right_inv]

/-- Reverse of a permutation: `(revPerm σ).toFun i = σ.toFun (n - 1 - i)`. -/
def revPerm {n : Nat} (σ : Perm n) : Perm n where
  toFun := fun i => σ.toFun ⟨n - 1 - i.val, by omega⟩
  inv := fun a => ⟨n - 1 - (σ.inv a).val, by omega⟩
  left_inv := fun i => by
    apply Fin.ext
    simp only [σ.left_inv]
    omega
  right_inv := fun a => by
    have h : (⟨n - 1 - (n - 1 - (σ.inv a).val), by omega⟩ : Fin n) = σ.inv a := by
      apply Fin.ext; dsimp; omega
    rw [h, σ.right_inv]

theorem revPerm_isReverse {n : Nat} (σ : Perm n) : IsReverse σ (revPerm σ) := by
  intro i j hij
  dsimp [revPerm]
  congr 1
  apply Fin.ext
  dsimp
  omega

theorem isReverse_eq_revPerm {n : Nat} {σ τ : Perm n} (h : IsReverse σ τ) :
    τ = revPerm σ := by
  apply Perm.ext
  intro i
  exact h i ⟨n - 1 - i.val, by omega⟩ (by dsimp; omega)

theorem revPerm_invFun_val {n : Nat} (σ : Perm n) (a : Fin n) :
    ((revPerm σ).inv a).val + (σ.inv a).val + 1 = n := by
  dsimp [revPerm]
  have := (σ.inv a).isLt
  omega

theorem revPerm_invol {n : Nat} (σ : Perm n) : revPerm (revPerm σ) = σ := by
  apply Perm.ext
  intro i
  dsimp [revPerm]
  congr 1
  apply Fin.ext
  dsimp
  omega

theorem revPerm_inWindow {n m : Nat} {σ : Perm n} (h : InWindow n m σ) :
    InWindow n m (revPerm σ) := by
  intro x hx
  have hσ := h x hx
  have hrev := revPerm_invFun_val σ x
  omega

/-- Swap adjacent positions `k` and `k + 1` in `σ`. -/
def swapAdjPerm {n : Nat} (σ : Perm n) (k : Nat) (hk : k + 1 < n) : Perm n :=
  σ.comp (Perm.swap ⟨k, Nat.lt_trans (Nat.lt_succ_self k) hk⟩ ⟨k + 1, hk⟩)

theorem swapAdjPerm_isAdjSwap {n : Nat} (σ : Perm n) (k : Nat) (hk : k + 1 < n) :
    IsAdjSwap σ (swapAdjPerm σ k hk) := by
  refine ⟨k, hk, ?_, ?_, ?_⟩
  · dsimp [swapAdjPerm, Perm.comp, Perm.swap, swapFin]
    simp
  · dsimp [swapAdjPerm, Perm.comp, Perm.swap, swapFin]
    have hne : (⟨k + 1, hk⟩ : Fin n) ≠ ⟨k, Nat.lt_trans (Nat.lt_succ_self k) hk⟩ := by
      intro h; have := congrArg Fin.val h; dsimp at this; omega
    simp [hne]
  · intro i hik hik1
    dsimp [swapAdjPerm, Perm.comp, Perm.swap, swapFin]
    have h1 : i ≠ ⟨k, Nat.lt_trans (Nat.lt_succ_self k) hk⟩ := by
      intro h; exact hik (congrArg Fin.val h)
    have h2 : i ≠ ⟨k + 1, hk⟩ := by
      intro h; exact hik1 (congrArg Fin.val h)
    simp [h1, h2]

theorem isAdjSwap_eq_swapAdjPerm {n : Nat} {σ τ : Perm n} {k : Nat} {hk : k + 1 < n}
    (h1 : τ.toFun ⟨k, Nat.lt_trans (Nat.lt_succ_self k) hk⟩ = σ.toFun ⟨k + 1, hk⟩)
    (h2 : τ.toFun ⟨k + 1, hk⟩ = σ.toFun ⟨k, Nat.lt_trans (Nat.lt_succ_self k) hk⟩)
    (h3 : ∀ i : Fin n, i.val ≠ k → i.val ≠ k + 1 → τ.toFun i = σ.toFun i) :
    τ = swapAdjPerm σ k hk := by
  apply Perm.ext
  intro i
  dsimp [swapAdjPerm, Perm.comp, Perm.swap, swapFin]
  by_cases hik : i.val = k
  · have hi : i = ⟨k, Nat.lt_trans (Nat.lt_succ_self k) hk⟩ := Fin.ext hik
    subst hi; simp [h1]
  · by_cases hik1 : i.val = k + 1
    · have hi : i = ⟨k + 1, hk⟩ := Fin.ext hik1
      subst hi
      have hne : (⟨k + 1, hk⟩ : Fin n) ≠ ⟨k, Nat.lt_trans (Nat.lt_succ_self k) hk⟩ := by
        intro h; have := congrArg Fin.val h; dsimp at this; omega
      simp [hne, h2]
    · have ha : i ≠ ⟨k, Nat.lt_trans (Nat.lt_succ_self k) hk⟩ := fun h => hik (congrArg Fin.val h)
      have hb : i ≠ ⟨k + 1, hk⟩ := fun h => hik1 (congrArg Fin.val h)
      simp [ha, hb, h3 i hik hik1]

/-! ### `sumFin` Lemmas -/

theorem sumFin_congr {k : Nat} {f g : Fin k → Nat} (h : ∀ i : Fin k, f i = g i) :
    sumFin k f = sumFin k g := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [sumFin]
    rw [h ⟨k, Nat.lt_succ_self k⟩]
    congr 1
    exact ih (fun i => h ⟨i.val, Nat.lt_trans i.isLt (Nat.lt_succ_self k)⟩)

theorem sumFin_zero {k : Nat} : sumFin k (fun _ => 0) = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [sumFin, ih]

theorem sumFin_add {k : Nat} (f g : Fin k → Nat) :
    sumFin k (fun i => f i + g i) = sumFin k f + sumFin k g := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [sumFin]
    rw [ih]
    omega

theorem sumFin_le {k : Nat} {f g : Fin k → Nat} (h : ∀ i : Fin k, f i ≤ g i) :
    sumFin k f ≤ sumFin k g := by
  induction k with
  | zero => exact Nat.le_refl 0
  | succ k ih =>
    simp only [sumFin]
    have h1 := h ⟨k, Nat.lt_succ_self k⟩
    have h2 := ih (fun i => h ⟨i.val, Nat.lt_trans i.isLt (Nat.lt_succ_self k)⟩)
    omega

theorem sumFin_eq_zero_iff {k : Nat} {f : Fin k → Nat} :
    sumFin k f = 0 ↔ ∀ i : Fin k, f i = 0 := by
  induction k with
  | zero =>
    constructor
    · intro _ i; exact Fin.elim0 i
    · intro _; rfl
  | succ k ih =>
    simp only [sumFin]
    constructor
    · intro h i
      have htop : f ⟨k, Nat.lt_succ_self k⟩ = 0 := by omega
      have hrest : sumFin k (fun j => f ⟨j.val, Nat.lt_trans j.isLt (Nat.lt_succ_self k)⟩) = 0 := by
        omega
      by_cases hi : i.val = k
      · have : i = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext hi
        rw [this]; exact htop
      · have hlt : i.val < k := by have := i.isLt; omega
        exact (ih.mp hrest) ⟨i.val, hlt⟩
    · intro h
      have htop := h ⟨k, Nat.lt_succ_self k⟩
      have hrest : sumFin k (fun j => f ⟨j.val, Nat.lt_trans j.isLt (Nat.lt_succ_self k)⟩) = 0 :=
        ih.mpr (fun j => h ⟨j.val, Nat.lt_trans j.isLt (Nat.lt_succ_self k)⟩)
      omega

theorem sumFin_single {k : Nat} (a : Fin k) (c : Nat) :
    sumFin k (fun i => if i = a then c else 0) = c := by
  induction k with
  | zero => exact Fin.elim0 a
  | succ k ih =>
    simp only [sumFin]
    by_cases ha : a.val = k
    · have ha' : a = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext ha
      subst ha'
      simp only [ite_true]
      have hz : sumFin k (fun i => if (⟨i.val, Nat.lt_trans i.isLt (Nat.lt_succ_self k)⟩ : Fin (k + 1)) =
          ⟨k, Nat.lt_succ_self k⟩ then c else 0) = 0 := by
        apply sumFin_eq_zero_iff.mpr
        intro i
        have hne : (⟨i.val, Nat.lt_trans i.isLt (Nat.lt_succ_self k)⟩ : Fin (k + 1)) ≠
            ⟨k, Nat.lt_succ_self k⟩ := by
          intro h; have := congrArg Fin.val h; dsimp at this; have := i.isLt; omega
        simp [hne]
      omega
    · have hlt : a.val < k := by have := a.isLt; omega
      have hne : (⟨k, Nat.lt_succ_self k⟩ : Fin (k + 1)) ≠ a := by
        intro h; exact ha (congrArg Fin.val h).symm
      simp only [hne, ite_false, Nat.zero_add]
      have hcongr : sumFin k (fun i => if (⟨i.val, Nat.lt_trans i.isLt (Nat.lt_succ_self k)⟩ : Fin (k + 1)) = a
          then c else 0) = sumFin k (fun i => if i = ⟨a.val, hlt⟩ then c else 0) := by
        apply sumFin_congr
        intro i
        by_cases h : i = ⟨a.val, hlt⟩
        · subst h; simp
        · have h' : (⟨i.val, Nat.lt_trans i.isLt (Nat.lt_succ_self k)⟩ : Fin (k + 1)) ≠ a := by
            intro heq; apply h; apply Fin.ext; dsimp; exact congrArg Fin.val heq
          simp only [h', h, ite_false]
      rw [hcongr, ih ⟨a.val, hlt⟩]

theorem sumFin_update {k : Nat} (f : Fin k → Nat) (a : Fin k) (v : Nat) :
    sumFin k (fun i => if i = a then v else f i) + f a = sumFin k f + v := by
  induction k with
  | zero => exact Fin.elim0 a
  | succ k ih =>
    simp only [sumFin]
    by_cases ha : a.val = k
    · have ha' : a = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext ha
      subst ha'
      simp only [ite_true]
      have hrest : sumFin k (fun i => if (⟨i.val, Nat.lt_trans i.isLt (Nat.lt_succ_self k)⟩ : Fin (k + 1)) =
          ⟨k, Nat.lt_succ_self k⟩ then v else f ⟨i.val, Nat.lt_trans i.isLt (Nat.lt_succ_self k)⟩) =
          sumFin k (fun i => f ⟨i.val, Nat.lt_trans i.isLt (Nat.lt_succ_self k)⟩) := by
        apply sumFin_congr
        intro i
        have hne : (⟨i.val, Nat.lt_trans i.isLt (Nat.lt_succ_self k)⟩ : Fin (k + 1)) ≠
            ⟨k, Nat.lt_succ_self k⟩ := by
          intro h; have := congrArg Fin.val h; dsimp at this; have := i.isLt; omega
        simp [hne]
      rw [hrest]; omega
    · have hlt : a.val < k := by have := a.isLt; omega
      have hne : (⟨k, Nat.lt_succ_self k⟩ : Fin (k + 1)) ≠ a := by
        intro h; exact ha (congrArg Fin.val h).symm
      simp only [hne, ite_false]
      have hrest := ih (fun i => f ⟨i.val, Nat.lt_trans i.isLt (Nat.lt_succ_self k)⟩) ⟨a.val, hlt⟩
      have hcongr : sumFin k (fun i => if (⟨i.val, Nat.lt_trans i.isLt (Nat.lt_succ_self k)⟩ : Fin (k + 1)) = a
          then v else f ⟨i.val, Nat.lt_trans i.isLt (Nat.lt_succ_self k)⟩) =
          sumFin k (fun i => if i = ⟨a.val, hlt⟩ then v else
            f ⟨i.val, Nat.lt_trans i.isLt (Nat.lt_succ_self k)⟩) := by
        apply sumFin_congr
        intro i
        by_cases h : i = ⟨a.val, hlt⟩
        · subst h; simp
        · have h' : (⟨i.val, Nat.lt_trans i.isLt (Nat.lt_succ_self k)⟩ : Fin (k + 1)) ≠ a := by
            intro heq; apply h; apply Fin.ext; dsimp; exact congrArg Fin.val heq
          simp only [h', h, ite_false]
      rw [hcongr]
      have hfa : f ⟨(⟨a.val, hlt⟩ : Fin k).val, Nat.lt_trans hlt (Nat.lt_succ_self k)⟩ = f a := rfl
      omega

theorem sumFin_const {k : Nat} (c : Nat) : sumFin k (fun _ => c) = k * c := by
  induction k with
  | zero => simp [sumFin]
  | succ k ih =>
    simp only [sumFin, ih]
    rw [Nat.succ_mul]
    omega

theorem sumFin_le_of_indicator {k : Nat} (P : Fin k → Bool) :
    sumFin k (fun i => if P i then 1 else 0) ≤ k := by
  calc
    sumFin k (fun i => if P i then 1 else 0)
        ≤ sumFin k (fun _ => 1) := sumFin_le (fun i => by cases P i <;> simp)
    _ = k * 1 := sumFin_const 1
    _ = k := Nat.mul_one k

theorem sumFin_lt_of_false {k : Nat} (P : Fin k → Bool) (a : Fin k) (ha : P a = false) :
    sumFin k (fun i => if P i then 1 else 0) < k := by
  have h1 := sumFin_update (fun i => if P i then 1 else 0) a 1
  simp only [ha, Bool.false_eq_true, ite_false, Nat.add_zero] at h1
  have h2 : sumFin k (fun i => if i = a then 1 else if P i then 1 else 0) ≤ k := by
    calc
      sumFin k (fun i => if i = a then 1 else if P i then 1 else 0)
          ≤ sumFin k (fun _ => 1) := sumFin_le (fun i => by by_cases h : i = a <;> simp [h] <;> cases P i <;> simp)
      _ = k := by rw [sumFin_const, Nat.mul_one]
  omega

/-- Induction on the codomain size, skipping a preimage of its last element when present. -/
theorem pigeonhole_fin {a b : Nat} (f : Fin a → Fin b) (hf : Function.Injective f) :
    a ≤ b := by
  induction b generalizing a with
  | zero =>
    cases a with
    | zero => exact Nat.le_refl 0
    | succ a => exact Fin.elim0 (f ⟨0, Nat.zero_lt_succ a⟩)
  | succ b ih =>
    cases a with
    | zero => exact Nat.zero_le _
    | succ a =>
      let top : Fin (b + 1) := ⟨b, Nat.lt_succ_self b⟩
      by_cases hhit : ∃ i : Fin (a + 1), f i = top
      · rcases hhit with ⟨i0, hi0⟩
        -- Map Fin a -> Fin b by skipping i0
        let skip : Fin a → Fin (a + 1) := fun j =>
          if j.val < i0.val then ⟨j.val, Nat.lt_trans j.isLt (Nat.lt_succ_self a)⟩
          else ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩
        have hskip_inj : Function.Injective skip := by
          intro x y hxy
          dsimp [skip] at hxy
          by_cases hx : x.val < i0.val <;> by_cases hy : y.val < i0.val <;>
            simp [hx, hy] at hxy
          · exact Fin.ext hxy
          · omega
          · omega
          · exact Fin.ext (by omega)
        have hskip_ne : ∀ j : Fin a, skip j ≠ i0 := by
          intro j h
          dsimp [skip] at h
          by_cases hj : j.val < i0.val <;> simp [hj] at h
          · have := congrArg Fin.val h; dsimp at this; omega
          · have := congrArg Fin.val h; dsimp at this; omega
        let g : Fin a → Fin b := fun j =>
          ⟨(f (skip j)).val, by
            have hlt := (f (skip j)).isLt
            have hne : f (skip j) ≠ top := fun h => hskip_ne j (hf (h.trans hi0.symm))
            have hval : (f (skip j)).val ≠ b := fun hv => hne (Fin.ext hv)
            omega⟩
        have hg_inj : Function.Injective g := by
          intro x y hxy
          have hv : (f (skip x)).val = (f (skip y)).val := by
            simpa [g] using congrArg Fin.val hxy
          exact hskip_inj (hf (Fin.ext hv))
        exact Nat.succ_le_succ (ih g hg_inj)
      · -- No element maps to top, so f already lands in Fin b
        let g : Fin (a + 1) → Fin b := fun i =>
          ⟨(f i).val, by
            have hlt := (f i).isLt
            have hval : (f i).val ≠ b := fun hv => hhit ⟨i, Fin.ext hv⟩
            omega⟩
        have hg_inj : Function.Injective g := by
          intro x y hxy
          have hv : (f x).val = (f y).val := by simpa [g] using congrArg Fin.val hxy
          exact hf (Fin.ext hv)
        exact Nat.le_trans (ih g hg_inj) (Nat.le_succ b)

/-- A strictly increasing function `Fin n → Fin n` must be the identity. -/
theorem strictMono_fin_eq_id {n : Nat} (f : Fin n → Fin n)
    (hf : ∀ i : Nat, ∀ hi : i + 1 < n,
      (f ⟨i, Nat.lt_trans (Nat.lt_succ_self i) hi⟩).val < (f ⟨i + 1, hi⟩).val) :
    ∀ i : Fin n, f i = i := by
  have hge : ∀ k : Nat, ∀ hk : k < n, k ≤ (f ⟨k, hk⟩).val := by
    intro k
    induction k with
    | zero => intro _; exact Nat.zero_le _
    | succ k ih =>
      intro hk
      have h1 := ih (Nat.lt_trans (Nat.lt_succ_self k) hk)
      have h2 := hf k hk
      omega
  have hle : ∀ d : Nat, ∀ i : Fin n, i.val + d + 1 = n → (f i).val ≤ i.val := by
    intro d
    induction d with
    | zero =>
      intro i hi
      have := (f i).isLt
      omega
    | succ d ih =>
      intro i hi
      have hi1 : i.val + 1 < n := by omega
      have hnext := ih ⟨i.val + 1, hi1⟩ (by dsimp; omega)
      have hstep := hf i.val hi1
      have hfi : (⟨i.val, Nat.lt_trans (Nat.lt_succ_self i.val) hi1⟩ : Fin n) = i := Fin.ext rfl
      rw [hfi] at hstep
      dsimp at hnext
      omega
  intro i
  apply Fin.ext
  have h1 := hge i.val i.isLt
  have hfi : (⟨i.val, i.isLt⟩ : Fin n) = i := Fin.ext rfl
  rw [hfi] at h1
  have h2 := hle (n - 1 - i.val) i (by have := i.isLt; omega)
  omega

/-- A permutation is uniquely determined by the strict order `<` on its inverse. -/
theorem Perm.eq_of_inv_lt_iff {n : Nat} {σ τ : Perm n}
    (h : ∀ i j : Fin n, σ.inv i < σ.inv j ↔ τ.inv i < τ.inv j) :
    σ = τ := by
  have hmono : ∀ k : Nat, ∀ hk : k + 1 < n,
      (τ.inv (σ.toFun ⟨k, Nat.lt_trans (Nat.lt_succ_self k) hk⟩)).val <
      (τ.inv (σ.toFun ⟨k + 1, hk⟩)).val := by
    intro k hk
    have hlt : σ.inv (σ.toFun ⟨k, Nat.lt_trans (Nat.lt_succ_self k) hk⟩) <
        σ.inv (σ.toFun ⟨k + 1, hk⟩) := by
      rw [σ.left_inv, σ.left_inv]
      exact Nat.lt_succ_self k
    exact (h _ _).mp hlt
  have hid := strictMono_fin_eq_id (fun i => τ.inv (σ.toFun i)) hmono
  apply Perm.ext
  intro i
  have hi := hid i
  have h1 := congrArg τ.toFun hi
  rw [τ.right_inv] at h1
  exact h1

/-- Every strict total order on `Fin n` (given by a rank function `r : Fin n → Nat`
that is injective) is realized by an explicit permutation `σ : Perm n`. -/
theorem perm_of_inj_rank {n : Nat} (r : Fin n → Nat) (hr : Function.Injective r) :
    ∃ σ : Perm n, ∀ i j : Fin n, σ.inv i < σ.inv j ↔ r i < r j := by
  -- Position of i is the count of j with r j < r i.
  let pos : Fin n → Nat := fun i => sumFin n (fun j => if r j < r i then 1 else 0)
  have hpos_lt : ∀ i : Fin n, pos i < n := by
    intro i
    have h := sumFin_lt_of_false (fun j => decide (r j < r i)) i (by simp [Nat.lt_irrefl])
    simpa [pos] using h
  have hpos_mono : ∀ i j : Fin n, r i < r j → pos i < pos j := by
    intro i j hij
    have hupd := sumFin_update (fun k => if r k < r i then 1 else 0) i 1
    simp only [Nat.lt_irrefl, ite_false, Nat.add_zero] at hupd
    have hle2 : sumFin n (fun k => if k = i then 1 else if r k < r i then 1 else 0) ≤ pos j := by
      apply sumFin_le
      intro k
      by_cases hki : k = i
      · subst hki; simp [hij]
      · simp only [hki, ite_false]
        by_cases hk : r k < r i
        · simp [hk, Nat.lt_trans hk hij]
        · simp [hk]
    dsimp [pos] at hle2 ⊢
    omega
  let posFin : Fin n → Fin n := fun i => ⟨pos i, hpos_lt i⟩
  have hpos_inj : Function.Injective posFin := by
    intro i j hij
    have hv : pos i = pos j := congrArg Fin.val hij
    rcases Nat.lt_trichotomy (r i) (r j) with hlt | heq | hgt
    · exact absurd hv (Nat.ne_of_lt (hpos_mono i j hlt))
    · exact hr heq
    · exact absurd hv.symm (Nat.ne_of_lt (hpos_mono j i hgt))
  -- Any injective map Fin n → Fin n is surjective (by pigeonhole)
  have hpos_surj : ∀ p : Fin n, ∃ i : Fin n, posFin i = p := by
    intro p
    -- Classical contradiction via pigeonhole into Fin (n - 1)
    by_cases h : ∃ i : Fin n, posFin i = p
    · exact h
    · exfalso
      have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le p.val) p.isLt
      let g : Fin n → Fin (n - 1) := fun i =>
        if hlt : (posFin i).val < p.val then
          ⟨(posFin i).val, by have := p.isLt; omega⟩
        else
          ⟨(posFin i).val - 1, by
            have hne : (posFin i).val ≠ p.val := fun hv => h ⟨i, Fin.ext hv⟩
            have := (posFin i).isLt
            omega⟩
      have hg_inj : Function.Injective g := by
        intro x y hxy
        dsimp [g] at hxy
        by_cases hx : (posFin x).val < p.val <;> by_cases hy : (posFin y).val < p.val <;>
          simp [hx, hy] at hxy
        · exact hpos_inj (Fin.ext hxy)
        · have hne : (posFin y).val ≠ p.val := fun hv => h ⟨y, Fin.ext hv⟩
          omega
        · have hne : (posFin x).val ≠ p.val := fun hv => h ⟨x, Fin.ext hv⟩
          omega
        · have hnex : (posFin x).val ≠ p.val := fun hv => h ⟨x, Fin.ext hv⟩
          have hney : (posFin y).val ≠ p.val := fun hv => h ⟨y, Fin.ext hv⟩
          exact hpos_inj (Fin.ext (by omega))
      have hle := pigeonhole_fin g hg_inj
      omega
  -- Construct inverse via decidable search on Fin n
  let findPre : (k : Nat) → k ≤ n → Fin n → Option (Fin n) := fun k =>
    Nat.rec (fun _ _ => none)
      (fun m ih hm p =>
        if posFin ⟨m, hm⟩ = p then some ⟨m, hm⟩
        else ih (Nat.le_of_lt hm) p) k
  have hfind_some : ∀ (k : Nat) (hk : k ≤ n) (p i : Fin n),
      findPre k hk p = some i → posFin i = p := by
    intro k
    induction k with
    | zero => intro _ _ _ h; cases h
    | succ m ih =>
      intro hm p i h
      dsimp [findPre] at h
      by_cases heq : posFin ⟨m, hm⟩ = p
      · simp only [heq, ite_true] at h
        injection h with hi
        rw [← hi]; exact heq
      · simp only [heq, ite_false] at h
        exact ih (Nat.le_of_lt hm) p i h
  have hfind_exists : ∀ (k : Nat) (hk : k ≤ n) (p : Fin n),
      (∃ i : Fin n, i.val < k ∧ posFin i = p) → ∃ j : Fin n, findPre k hk p = some j := by
    intro k
    induction k with
    | zero =>
      intro _ _ ⟨i, hi, _⟩
      exact absurd hi (Nat.not_lt_zero _)
    | succ m ih =>
      intro hm p ⟨i, hi, hip⟩
      dsimp [findPre]
      by_cases heq : posFin ⟨m, hm⟩ = p
      · simp [heq]
      · simp only [heq, ite_false]
        apply ih (Nat.le_of_lt hm) p
        refine ⟨i, ?_, hip⟩
        have hne : i.val ≠ m := by
          intro hvm
          apply heq
          have : i = ⟨m, hm⟩ := Fin.ext hvm
          rw [← this]; exact hip
        omega
  have hfind_tot : ∀ p : Fin n, ∃ j : Fin n, findPre n (Nat.le_refl n) p = some j := by
    intro p
    rcases hpos_surj p with ⟨i, hi⟩
    exact hfind_exists n (Nat.le_refl n) p ⟨i, i.isLt, hi⟩
  let toF : Fin n → Fin n := fun p =>
    match h : findPre n (Nat.le_refl n) p with
    | some j => j
    | none => p
  have hright : ∀ p : Fin n, posFin (toF p) = p := by
    intro p
    rcases hfind_tot p with ⟨j, hj⟩
    dsimp [toF]
    rw [hj]
    exact hfind_some n (Nat.le_refl n) p j hj
  have hleft : ∀ i : Fin n, toF (posFin i) = i := by
    intro i
    exact hpos_inj (hright (posFin i))
  refine ⟨⟨toF, posFin, hright, hleft⟩, ?_⟩
  intro i j
  constructor
  · intro hlt
    rcases Nat.lt_trichotomy (r i) (r j) with h1 | h2 | h3
    · exact h1
    · have hij := hr h2
      subst hij
      exact absurd hlt (Nat.lt_irrefl _)
    · have hgt := hpos_mono j i h3
      exact absurd (Nat.lt_trans hlt hgt) (Nat.lt_irrefl _)
  · intro hij
    exact hpos_mono i j hij

theorem sumFin_eq_succ {n k : Nat} (hk : k + 1 = n) (f : Fin n → Nat) :
    sumFin n f = f ⟨k, by omega⟩ + sumFin k (fun i => f ⟨i.val, by have := i.isLt; omega⟩) := by
  subst hk
  rfl

theorem signVec_ne_zero {n : Nat} (σ : Perm n) (e : Pair n) : signVec σ e ≠ Sign.zero := by
  unfold signVec
  by_cases h : σ.inv e.fst < σ.inv e.snd <;> simp [h]

end SweepAcycloid
