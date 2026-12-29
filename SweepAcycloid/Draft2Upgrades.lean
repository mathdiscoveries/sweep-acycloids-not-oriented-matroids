/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Authors: Tyler B. Hughes
-/
module

public import SweepAcycloid.Main

/-!
# Draft 2 Pure-Kernel Hardening Upgrades (`SweepAcycloid`)

Eliminates every remaining written-only corollary from Draft 1 into pure core Lean 4
(zero Mathlib, zero `sorry`, zero `native_decide`, standard axioms only) and adds
three new structural theorems:

1. **Exact Factorial Cardinality (`claim_window_cardinality`):**
   For `1 ≤ m`, `2 * m ≤ n`, `w + 2 * m = n + 2` and `k + 1 = n`, constructs a
   `Bijection {σ : Perm n // InWindow n m σ} (Fin (w * fact k))` and proves that
   any bijection from the same domain to `Fin c` forces `c = w * fact k`
   (eliminating Draft 1 Corollary 5).
2. **Direct Formalization of Padrol–Philippe Definitions 7.5, 7.10, and 7.13
   (`claim_simple_allowable_graph_and_sweep_acycloid`, `claim_q721_direct_all_ranks_ge_4`):**
   For `4 ≤ n`, `1 ≤ m` and `2 * m ≤ n`, proves that `W(n, m)` is a simple allowable
   graph of permutations and `T_{W(n, m)}` is both a simple acycloid and a sweep
   acycloid. `IsSweepAcycloid` uses the tope reading of Definition 7.13(i).
   The extension to all covectors is cited from Padrol–Philippe §7.4 and Lemma 7.17.
   With this reading, `W(r + 2, 3)` answers Padrol–Philippe Question 7.21 in the
   negative for every rank `r ≥ 4` (eliminating Draft 1 Corollaries 2 and 7).
3. **Exact Shattered-Set Characterization, `VC(W(n, 1)) = n - 1` for `2 ≤ n`, and Failure of
   Matroid Augmentation (`claim_shattered_characterization`, `claim_vc_m1`,
   `claim_shattered_not_matroid`):**
   For `1 ≤ m` and `2 * m ≤ n`, a family `P : Fin k → Pair n` is shattered by
   `T_{W(n, m)}` if and only if `P` is a forest whose connected component containing
   letter `n - 1` has size at most `n - m + 1`. For `2 ≤ n` and `d + 1 = n`,
   `VC(T_{W(n, 1)}) = d`. For `3 ≤ m` and `2 * m ≤ n`, the shattered complex
   violates the matroid augmentation axiom.
4. **Knauer–Marc Excluded Partial-Cube Minor `Q_N^{--}(N)` (`claim_knauer_marc_minor`):**
   Proves that restricting `T_{W(n, m)}` (`3 ≤ m`, `2m ≤ n`) to star pairs and fixing
   `m - 3` coordinates to `+` and `m - 2` coordinates to `-` yields identically the
   Knauer–Marc minimal excluded partial-cube minor `Q_N^{--}(N)` with `N = n - 2m + 4 ≥ 4`.
5. **Finite-Ground-Set Tope Existence (`claim_exists_tope_fin`):**
   Proves that every oriented matroid on a finite ground set `Fin k` has at least one tope.
-/

@[expose] public section

namespace SweepAcycloid

/-! ### 1. Exact Factorial Cardinality (`|W(n, m)| = (n - 2m + 2)(n - 1)!`) -/

/-- Standard factorial function `fact k = k!`. -/
def fact : Nat → Nat
  | 0 => 1
  | k + 1 => (k + 1) * fact k

private def bijComp {α β γ : Type} (f : Bijection α β) (g : Bijection β γ) : Bijection α γ where
  toFun := fun a => g.toFun (f.toFun a)
  inv := fun c => f.inv (g.inv c)
  left_inv := fun a => by simp [g.left_inv, f.left_inv]
  right_inv := fun c => by simp [f.right_inv, g.right_inv]

private def bijSymm {α β : Type} (f : Bijection α β) : Bijection β α where
  toFun := f.inv
  inv := f.toFun
  left_inv := f.right_inv
  right_inv := f.left_inv

private def bijProd {α α' β β' : Type} (f : Bijection α α') (g : Bijection β β') :
    Bijection (α × β) (α' × β') where
  toFun := fun ⟨a, b⟩ => (f.toFun a, g.toFun b)
  inv := fun ⟨a', b'⟩ => (f.inv a', g.inv b')
  left_inv := fun ⟨a, b⟩ => by simp [f.left_inv, g.left_inv]
  right_inv := fun ⟨a', b'⟩ => by simp [f.right_inv, g.right_inv]

private def bijFinProd (a b : Nat) : Bijection (Fin a × Fin b) (Fin (a * b)) where
  toFun := fun ⟨i, j⟩ =>
    ⟨i.val * b + j.val, by
      have hi := i.isLt
      have hj := j.isLt
      have h1 : (i.val + 1) * b ≤ a * b := Nat.mul_le_mul_right b hi
      rw [Nat.add_mul, Nat.one_mul] at h1
      omega⟩
  inv := fun x =>
    have hb : 0 < b := by
      cases b with
      | zero => exact absurd (Nat.lt_of_lt_of_eq x.isLt (Nat.mul_zero a)) (Nat.not_lt_zero _)
      | succ b' => exact Nat.zero_lt_succ b'
    (⟨x.val / b, Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq x.isLt (Nat.mul_comm a b))⟩,
     ⟨x.val % b, Nat.mod_lt x.val hb⟩)
  left_inv := fun ⟨i, j⟩ => by
    have hb : 0 < b := Nat.lt_of_le_of_lt (Nat.zero_le j.val) j.isLt
    apply Prod.ext
    · apply Fin.ext
      dsimp
      rw [Nat.mul_comm i.val b, Nat.mul_add_div hb, Nat.div_eq_of_lt j.isLt, Nat.add_zero]
    · apply Fin.ext
      dsimp
      rw [Nat.mul_comm i.val b, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]
  right_inv := fun x => by
    apply Fin.ext
    dsimp
    have h := Nat.div_add_mod x.val b
    rw [Nat.mul_comm] at h
    exact h

/-- Explicit bijection between `Perm k` and `Fin (fact k)` for every `k : Nat`. -/
theorem bijection_perm_fact (k : Nat) : Nonempty (Bijection (Perm k) (Fin (fact k))) := by
  induction k with
  | zero =>
    refine ⟨⟨fun _ => ⟨0, by decide⟩, fun _ => Perm.id 0, ?_, ?_⟩⟩
    · intro σ; apply Perm.ext; intro i; exact Fin.elim0 i
    · intro x; apply Fin.ext; have := x.isLt; dsimp [fact] at this ⊢; omega
  | succ k ih =>
    cases k with
    | zero =>
      refine ⟨⟨fun _ => ⟨0, by decide⟩, fun _ => Perm.id 1, ?_, ?_⟩⟩
      · intro σ; apply Perm.ext; intro i
        have h1 := (σ.toFun i).isLt
        have h2 := i.isLt
        apply Fin.ext; dsimp [Perm.id]; omega
      · intro x; apply Fin.ext; have := x.isLt; dsimp [fact] at this ⊢; omega
    | succ k' =>
      have hm : 1 ≤ (1 : Nat) := Nat.le_refl 1
      have h2m : 2 * 1 ≤ k' + 2 := by omega
      have hw : (k' + 2) + 2 * 1 = (k' + 2) + 2 := by omega
      rcases (claim1_reversal_and_bijection (k' + 2) 1 (k' + 2) (k' + 1) hm h2m hw rfl).2 with ⟨b1⟩
      rcases ih with ⟨bk⟩
      have hall : ∀ σ : Perm (k' + 2), InWindow (k' + 2) 1 σ := by
        intro σ x _
        have := (σ.inv x).isLt
        omega
      let b0 : Bijection (Perm (k' + 2)) {σ : Perm (k' + 2) // InWindow (k' + 2) 1 σ} :=
        { toFun := fun σ => ⟨σ, hall σ⟩
          inv := fun s => s.val
          left_inv := fun _ => rfl
          right_inv := fun ⟨_, _⟩ => rfl }
      let bId : Bijection (Fin (k' + 2)) (Fin (k' + 2)) :=
        ⟨id, id, fun _ => rfl, fun _ => rfl⟩
      exact ⟨bijComp (bijComp (bijComp b0 b1) (bijProd bId bk)) (bijFinProd (k' + 2) (fact (k' + 1)))⟩

/-- Cardinality uniqueness via `pigeonhole_fin`: a bijection `Fin a ↔ Fin b` forces `a = b`. -/
theorem bijection_fin_eq {a b : Nat} (h : Nonempty (Bijection (Fin a) (Fin b))) : a = b := by
  rcases h with ⟨bij⟩
  have h1 : Function.Injective bij.toFun := fun x y hxy => by
    have := congrArg bij.inv hxy; rw [bij.left_inv, bij.left_inv] at this; exact this
  have h2 : Function.Injective bij.inv := fun x y hxy => by
    have := congrArg bij.toFun hxy; rw [bij.right_inv, bij.right_inv] at this; exact this
  have hle1 := pigeonhole_fin bij.toFun h1
  have hle2 := pigeonhole_fin bij.inv h2
  omega

/-- **Exact Window Cardinality (eliminates Draft 1 Corollary 5):**
For `1 ≤ m`, `2 * m ≤ n`, `w + 2 * m = n + 2`, `k + 1 = n`, the window set `W(n, m)`
admits an explicit bijection with `Fin (w * fact k)`, and every bijection of `W(n, m)`
with `Fin c` satisfies `c = w * fact k`. -/
theorem claim_window_cardinality (n m w k : Nat)
    (hm : 1 ≤ m) (h2m : 2 * m ≤ n) (hw : w + 2 * m = n + 2) (hk : k + 1 = n) :
    Nonempty (Bijection {σ : Perm n // InWindow n m σ} (Fin (w * fact k))) ∧
    ∀ c : Nat, Nonempty (Bijection {σ : Perm n // InWindow n m σ} (Fin c)) → c = w * fact k := by
  rcases (claim1_reversal_and_bijection n m w k hm h2m hw hk).2 with ⟨b1⟩
  rcases bijection_perm_fact k with ⟨bk⟩
  let bId : Bijection (Fin w) (Fin w) := ⟨id, id, fun _ => rfl, fun _ => rfl⟩
  let bMain : Bijection {σ : Perm n // InWindow n m σ} (Fin (w * fact k)) :=
    bijComp (bijComp b1 (bijProd bId bk)) (bijFinProd w (fact k))
  refine ⟨⟨bMain⟩, ?_⟩
  intro c ⟨bc⟩
  exact bijection_fin_eq ⟨bijComp (bijSymm bc) bMain⟩

/-! ### 2. Direct Formalization of Padrol–Philippe Definitions 7.5, 7.10, and 7.13 -/

/-- Parallelism in a sign-vector collection `T` (Padrol–Philippe §3.1 and §7.2, footnote 4):
`e` and `f` are parallel if `X e = X f` for all `X ∈ T` or `X e = -(X f)` for all `X ∈ T`. -/
def ParallelIn {E : Type} (T : (E → Sign) → Prop) (e f : E) : Prop :=
  (∀ X : E → Sign, T X → X e = X f) ∨ (∀ X : E → Sign, T X → X e = (X f).negate)

/-- Acycloid tope axioms `(T1)–(T3)` (Padrol–Philippe Definition 7.10; Handa 1993 Section 3). -/
def IsAcycloid {E : Type} (T : (E → Sign) → Prop) : Prop :=
  (∃ X : E → Sign, T X) ∧
  (∀ X Y : E → Sign, T X → T Y → ∀ e : E, X e ≠ Sign.zero ↔ Y e ≠ Sign.zero) ∧
  (∀ X : E → Sign, T X → T (fun e => (X e).negate)) ∧
  (∀ X Y : E → Sign, T X → T Y → X ≠ Y →
    ∃ f : E, ((X f = Sign.pos ∧ Y f = Sign.neg) ∨ (X f = Sign.neg ∧ Y f = Sign.pos)) ∧
      ∃ Z : E → Sign, T Z ∧
        (∀ e : E, ParallelIn T f e → Z e = (X e).negate) ∧
        (∀ e : E, ¬ ParallelIn T f e → Z e = X e))

/-- Simple acycloid: an acycloid with full support (no loops) and singleton parallelism classes. -/
def IsSimpleAcycloid {E : Type} (T : (E → Sign) → Prop) : Prop :=
  IsAcycloid T ∧
  (∀ X : E → Sign, T X → IsFullSupport X) ∧
  (∀ e f : E, ParallelIn T e f → e = f)

/-- Orthogonality of a triple `(a, b, c)` to `(+, +, -)` (Padrol–Philippe Lemma 3.8). -/
def OrthTriplePPM (a b c : Sign) : Prop :=
  (a = Sign.zero ∧ b = Sign.zero ∧ c = Sign.zero) ∨
  ((a = Sign.pos ∨ b = Sign.pos ∨ c = Sign.neg) ∧
   (a = Sign.neg ∨ b = Sign.neg ∨ c = Sign.pos))

/-- Canonical ordered pair associated to two distinct elements `a ≠ b` of `Fin n`. -/
def unorderedPair {n : Nat} (a b : Fin n) (hne : a ≠ b) : Pair n :=
  if h : a.val < b.val then ⟨a, b, h⟩
  else ⟨b, a, Nat.lt_of_le_of_ne (Nat.le_of_not_lt h) (fun heq => hne (Fin.ext heq.symm))⟩

/-- Sweep acycloid in the tope reading of Padrol–Philippe Definition 7.13 (the reading used in
the proof of Theorem 7.15): an acycloid on `Pair n` whose topes satisfy orthogonality to
`(+, +, -)` (Lemma 3.8) and whose parallelism classes satisfy `(M1')`. Extension of clause (i)
to all covectors (faces) is cited from Padrol–Philippe Section 7.4 and Lemma 7.17 rather than
formalized here. -/
def IsSweepAcycloid {n : Nat} (T : (Pair n → Sign) → Prop) : Prop :=
  IsAcycloid T ∧
  (∀ X : Pair n → Sign, T X →
    ∀ (i j k : Fin n) (hij : i.val < j.val) (hjk : j.val < k.val),
      OrthTriplePPM (X ⟨i, j, hij⟩) (X ⟨j, k, hjk⟩) (X ⟨i, k, Nat.lt_trans hij hjk⟩)) ∧
  (∀ (a b c : Fin n) (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c),
    ParallelIn T (unorderedPair a b hab) (unorderedPair b c hbc) →
    ParallelIn T (unorderedPair a b hab) (unorderedPair a c hac))

/-- Simple move `σ → μ` flipping exactly the single pair `e` (Padrol–Philippe Def. 7.1). -/
def AdjSwapFlips {n : Nat} (σ μ : Perm n) (e : Pair n) : Prop :=
  IsAdjSwap σ μ ∧ signVec σ e ≠ signVec μ e ∧ ∀ f : Pair n, f ≠ e → signVec σ f = signVec μ f

/-- Simple allowable sequence inside `S` from `σ` to `τ` tracking flipped pairs `used` so that
each pair is reversed at most once (Padrol–Philippe Definition 7.1, `(M1)` and `(M2)`). -/
inductive SimpleAllowableSeq {n : Nat} (S : Perm n → Prop) :
    (Pair n → Prop) → Perm n → Perm n → Prop where
  | nil {σ : Perm n} : S σ → SimpleAllowableSeq S (fun _ => False) σ σ
  | cons {used : Pair n → Prop} {σ μ τ : Perm n} {e : Pair n} :
      S σ → AdjSwapFlips σ μ e → ¬ used e →
      SimpleAllowableSeq S used μ τ →
      SimpleAllowableSeq S (fun f => f = e ∨ used f) σ τ

/-- Simple allowable graph of permutations (Padrol–Philippe Definition 7.5):
nonempty, reversal-closed `(P1)`, and every pair of permutations joined by a simple allowable
sequence `(P2)` (for simple moves, `(P3)` holds automatically as singleton sets are equal or disjoint). -/
def IsSimpleAllowableGraph {n : Nat} (S : Perm n → Prop) : Prop :=
  (∃ σ : Perm n, S σ) ∧
  (∀ σ : Perm n, S σ → ∃ τ : Perm n, IsReverse σ τ ∧ S τ) ∧
  (∀ σ τ : Perm n, S σ → S τ → ∃ used : Pair n → Prop, SimpleAllowableSeq S used σ τ)

private theorem adjSwap_exists_flips {n : Nat} {σ μ : Perm n} (h : IsAdjSwap σ μ) :
    ∃ e : Pair n, AdjSwapFlips σ μ e := by
  rcases h with ⟨k, hk, h1, h2, h3⟩
  have hμ : μ = swapAdjPerm σ k hk := isAdjSwap_eq_swapAdjPerm h1 h2 h3
  subst hμ
  let a := σ.toFun ⟨k, Nat.lt_trans (Nat.lt_succ_self k) hk⟩
  let b := σ.toFun ⟨k + 1, hk⟩
  have hab : a ≠ b := by
    intro heq
    have := σ.toFun_inj heq
    have := congrArg Fin.val this
    dsimp at this
    omega
  let e : Pair n := unorderedPair a b hab
  have hpe : (e.fst = a ∧ e.snd = b) ∨ (e.fst = b ∧ e.snd = a) := by
    dsimp [e, unorderedPair]
    by_cases hlt : a.val < b.val
    · left; simp [hlt]
    · right; simp [hlt]
  refine ⟨e, swapAdjPerm_isAdjSwap σ k hk, ?_, ?_⟩
  · rw [signVec_swapAdjPerm_swapped σ k hk e hpe]
    have hnz := signVec_ne_zero σ e
    cases hs : signVec σ e <;> simp [hs, Sign.negate] at hnz ⊢
  · intro f hfe
    symm
    apply signVec_swapAdjPerm_other σ k hk f
    intro hpf
    apply hfe
    have hpair_ext : ∀ p q : Pair n, p.fst = q.fst → p.snd = q.snd → p = q := by
      rintro ⟨p1, p2, _⟩ ⟨q1, q2, _⟩ rfl rfl; rfl
    rcases hpe with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hpf with ⟨h3, h4⟩ | ⟨h3, h4⟩
    · exact hpair_ext f e (h3.trans h1.symm) (h4.trans h2.symm)
    · exfalso
      have hf1 : f.fst = e.snd := h3.trans h2.symm
      have hf2 : f.snd = e.fst := h4.trans h1.symm
      have hltf := f.lt; have hlte := e.lt; rw [hf1, hf2] at hltf; omega
    · exfalso
      have hf1 : f.fst = e.snd := h3.trans h2.symm
      have hf2 : f.snd = e.fst := h4.trans h1.symm
      have hltf := f.lt; have hlte := e.lt; rw [hf1, hf2] at hltf; omega
    · exact hpair_ext f e (h3.trans h1.symm) (h4.trans h2.symm)

private theorem simpleAllowableSeq_used_iff {n : Nat} {S : Perm n → Prop}
    {used : Pair n → Prop} {σ τ : Perm n} (h : SimpleAllowableSeq S used σ τ) :
    ∀ f : Pair n, used f ↔ signVec σ f ≠ signVec τ f := by
  induction h with
  | nil _ =>
    intro f; constructor
    · intro hf; cases hf
    · intro hne; exact absurd rfl hne
  | @cons used' σ μ τ e _ hflips hnotused hseq ih =>
    intro f
    by_cases hfe : f = e
    · subst hfe
      constructor
      · intro _
        have hmt : signVec μ f = signVec τ f := by
          by_cases hne : signVec μ f ≠ signVec τ f
          · exact absurd ((ih f).mpr hne) hnotused
          · cases hs1 : signVec μ f <;> cases hs2 : signVec τ f <;> simp_all
        rw [← hmt]
        exact hflips.2.1
      · intro _; exact Or.inl rfl
    · have hsm : signVec σ f = signVec μ f := hflips.2.2 f hfe
      rw [hsm, ← ih f]
      constructor
      · rintro (rfl | hu); exact absurd rfl hfe; exact hu
      · intro hu; exact Or.inr hu

private theorem invDist_adjSwapFlips_drop {n : Nat} {σ μ τ : Perm n} {e : Pair n}
    (hflips : AdjSwapFlips σ μ e) (hdrop : invDist σ τ = invDist μ τ + 1) :
    signVec σ e ≠ signVec τ e ∧ signVec μ e = signVec τ e := by
  -- Compare invDist σ τ and invDist μ τ term-by-term; they agree everywhere except at e
  have hdiff : ∀ (a b : Fin n) (hab : a.val < b.val),
      (⟨a, b, hab⟩ : Pair n) ≠ e →
      (if signVec σ ⟨a, b, hab⟩ ≠ signVec τ ⟨a, b, hab⟩ then (1 : Nat) else 0) =
      (if signVec μ ⟨a, b, hab⟩ ≠ signVec τ ⟨a, b, hab⟩ then 1 else 0) := by
    intro a b hab hne
    rw [hflips.2.2 ⟨a, b, hab⟩ hne]
  have hpair_eq : ∀ (f : Pair n → Nat) (g : Pair n → Nat),
      (∀ p : Pair n, p ≠ e → f p = g p) →
      sumFin n (fun i => sumFin n (fun j => if h : i.val < j.val then f ⟨i, j, h⟩ else 0)) + g e =
      sumFin n (fun i => sumFin n (fun j => if h : i.val < j.val then g ⟨i, j, h⟩ else 0)) + f e := by
    intro f g hfg
    let rowF : Fin n → Nat := fun i => sumFin n (fun j => if h : i.val < j.val then f ⟨i, j, h⟩ else 0)
    let rowG : Fin n → Nat := fun i => sumFin n (fun j => if h : i.val < j.val then g ⟨i, j, h⟩ else 0)
    have hrow_other : ∀ i : Fin n, i ≠ e.fst → rowF i = rowG i := by
      intro i hi
      apply sumFin_congr; intro j
      by_cases hij : i.val < j.val
      · simp only [hij, dite_true]
        exact hfg ⟨i, j, hij⟩ (fun hp => hi (congrArg Pair.fst hp))
      · simp [hij]
    have hrow_e : rowF e.fst + g e = rowG e.fst + f e := by
      let colF : Fin n → Nat := fun j => if h : e.fst.val < j.val then f ⟨e.fst, j, h⟩ else 0
      let colG : Fin n → Nat := fun j => if h : e.fst.val < j.val then g ⟨e.fst, j, h⟩ else 0
      have hupd := sumFin_update colG e.snd (colF e.snd)
      have hcongr : sumFin n (fun j => if j = e.snd then colF e.snd else colG j) = rowF e.fst := by
        apply sumFin_congr; intro j
        by_cases hj : j = e.snd
        · subst hj; simp [colF]
        · simp only [hj, ite_false]
          dsimp [colG, colF]
          by_cases hlt : e.fst.val < j.val
          · simp only [hlt, dite_true]
            exact (hfg ⟨e.fst, j, hlt⟩ (fun hp => hj (congrArg Pair.snd hp))).symm
          · simp [hlt]
      rw [hcongr] at hupd
      have hcF : colF e.snd = f e := by
        dsimp [colF]; simp only [e.lt, dite_true]
      have hcG : colG e.snd = g e := by
        dsimp [colG]; simp only [e.lt, dite_true]
      rw [hcF, hcG] at hupd
      exact hupd
    have hupd_out := sumFin_update rowG e.fst (rowF e.fst)
    have hcongr_out : sumFin n (fun i => if i = e.fst then rowF e.fst else rowG i) = sumFin n rowF := by
      apply sumFin_congr; intro i
      by_cases hi : i = e.fst
      · subst hi; simp
      · simp only [hi, ite_false]; exact (hrow_other i hi).symm
    rw [hcongr_out] at hupd_out
    change sumFin n rowF + g e = sumFin n rowG + f e
    omega
  have hrel := hpair_eq
    (fun p => if signVec σ p ≠ signVec τ p then 1 else 0)
    (fun p => if signVec μ p ≠ signVec τ p then 1 else 0)
    (fun p hp => hdiff p.fst p.snd p.lt hp)
  change invDist σ τ + (if signVec μ e ≠ signVec τ e then 1 else 0) =
    invDist μ τ + (if signVec σ e ≠ signVec τ e then 1 else 0) at hrel
  have hst : signVec σ e ≠ signVec τ e := by
    by_cases h : signVec σ e ≠ signVec τ e
    · exact h
    · have hs0 : (if signVec σ e ≠ signVec τ e then (1 : Nat) else 0) = 0 := by simp [h]
      rw [hs0] at hrel; split at hrel <;> omega
  have hmt : signVec μ e = signVec τ e := by
    by_cases h : signVec μ e ≠ signVec τ e
    · have hm1 : (if signVec μ e ≠ signVec τ e then (1 : Nat) else 0) = 1 := by simp [h]
      have hs1 : (if signVec σ e ≠ signVec τ e then (1 : Nat) else 0) = 1 := by simp [hst]
      rw [hm1, hs1] at hrel; omega
    · cases hs1 : signVec μ e <;> cases hs2 : signVec τ e <;> simp_all
  exact ⟨hst, hmt⟩

private theorem walk_to_simpleAllowableSeq {n : Nat} {S : Perm n → Prop}
    {L : Nat} {σ τ : Perm n} (hw : WalkIn S L σ τ) (hL : L = invDist σ τ) :
    ∃ used : Pair n → Prop, SimpleAllowableSeq S used σ τ := by
  induction hw with
  | nil hσ =>
    exact ⟨fun _ => False, SimpleAllowableSeq.nil hσ⟩
  | @cons L' σ μ τ hσ hadj hw' ih =>
    have hge := walk_length_ge_invDist hw'
    have hstep := invDist_le_of_adjSwap hadj τ
    have hL' : L' = invDist μ τ := by omega
    rcases ih hL' with ⟨used, hseq⟩
    rcases adjSwap_exists_flips hadj with ⟨e, hflips⟩
    have hdrop : invDist σ τ = invDist μ τ + 1 := by omega
    have ⟨_, hmt⟩ := invDist_adjSwapFlips_drop hflips hdrop
    have hnotused : ¬ used e := by
      intro hu
      exact (simpleAllowableSeq_used_iff hseq e).mp hu hmt
    exact ⟨fun f => f = e ∨ used f, SimpleAllowableSeq.cons hσ hflips hnotused hseq⟩

/-- **Simple Allowable Graph and Simple Sweep Acycloid (eliminates Draft 1 Corollary 7):**
For `4 ≤ n`, `1 ≤ m`, `2 * m ≤ n`, `W(n, m)` is a simple allowable graph of permutations
(Padrol–Philippe Definition 7.5) and `T_{W(n, m)}` is a simple sweep acycloid
(Padrol–Philippe Definitions 7.10 and 7.13). -/
theorem claim_simple_allowable_graph_and_sweep_acycloid (n m : Nat)
    (hn : 4 ≤ n) (hm : 1 ≤ m) (h2m : 2 * m ≤ n) :
    IsSimpleAllowableGraph (InWindow n m) ∧
    IsSimpleAcycloid (TopeSet (InWindow n m)) ∧
    IsSweepAcycloid (TopeSet (InWindow n m)) := by
  have h1 := claim1_reversal_and_bijection n m (n + 2 - 2 * m) (n - 1) hm h2m (by omega) (by omega)
  have h2 := claim2_isometric_simple_sweep_acycloid n m hn hm h2m
  -- Nonemptiness of InWindow n m
  have hne_win : ∃ σ : Perm n, InWindow n m σ := by
    let e0 : Pair n := ⟨⟨0, by omega⟩, ⟨1, by omega⟩, Nat.zero_lt_one⟩
    rcases h2.2.2.1 e0 with ⟨σ, _, hσ, _⟩
    exact ⟨σ, hσ⟩
  -- Part 1: IsSimpleAllowableGraph
  have hgraph : IsSimpleAllowableGraph (InWindow n m) := by
    refine ⟨hne_win, h1.1, ?_⟩
    intro σ τ hσ hτ
    exact walk_to_simpleAllowableSeq (h2.1 σ τ hσ hτ) rfl
  -- Helper: singleton parallelism classes in TopeSet (InWindow n m)
  have hpar : ∀ e f : Pair n, ParallelIn (TopeSet (InWindow n m)) e f → e = f := by
    intro e f hpf
    by_cases hef : e = f
    · exact hef
    · exfalso
      rcases h2.2.2.1 e with ⟨σ, τ, hσ, hτ, _, hflip_e, hfix_other⟩
      have hfix_f : signVec σ f = signVec τ f := hfix_other f (fun h => hef h.symm)
      rcases hpf with hsame | hopp
      · have hs1 := hsame (signVec σ) ⟨σ, hσ, rfl⟩
        have hs2 := hsame (signVec τ) ⟨τ, hτ, rfl⟩
        rw [hs1, hfix_f, ← hs2] at hflip_e
        exact hflip_e rfl
      · have hs1 := hopp (signVec σ) ⟨σ, hσ, rfl⟩
        have hs2 := hopp (signVec τ) ⟨τ, hτ, rfl⟩
        rw [hs1, hfix_f, ← hs2] at hflip_e
        exact hflip_e rfl
  -- Helper: full support of TopeSet (InWindow n m)
  have hfull : ∀ X : Pair n → Sign, TopeSet (InWindow n m) X → IsFullSupport X := by
    rintro X ⟨σ, _, rfl⟩ e
    exact signVec_ne_zero σ e
  -- Helper: signVec of reversal is negation
  have hrev_sign : ∀ (σ τ : Perm n), IsReverse σ τ →
      signVec τ = fun e => (signVec σ e).negate := by
    intro σ τ hrev
    have hτ : τ = revPerm σ := isReverse_eq_revPerm hrev
    subst hτ
    funext e
    unfold signVec
    have h1 := revPerm_invFun_val σ e.fst
    have h2' := revPerm_invFun_val σ e.snd
    have hne : (σ.inv e.fst).val ≠ (σ.inv e.snd).val := by
      intro hv
      have := σ.inv_inj (Fin.ext hv)
      have := congrArg Fin.val this
      have := e.lt
      omega
    by_cases hlt : σ.inv e.fst < σ.inv e.snd
    · have hlt' : (σ.inv e.fst).val < (σ.inv e.snd).val := hlt
      have hnot : ¬ ((revPerm σ).inv e.fst < (revPerm σ).inv e.snd) := by
        change ¬ (((revPerm σ).inv e.fst).val < ((revPerm σ).inv e.snd).val); omega
      simp [hlt, hnot, Sign.negate]
    · have hlt' : ¬ ((σ.inv e.fst).val < (σ.inv e.snd).val) := hlt
      have hyes : (revPerm σ).inv e.fst < (revPerm σ).inv e.snd := by
        change ((revPerm σ).inv e.fst).val < ((revPerm σ).inv e.snd).val; omega
      simp [hlt, hyes, Sign.negate]
  -- Part 2: IsAcycloid
  have hacyc : IsAcycloid (TopeSet (InWindow n m)) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · rcases hne_win with ⟨σ, hσ⟩
      exact ⟨signVec σ, σ, hσ, rfl⟩
    · intro X Y hX hY e
      have hfx := hfull X hX e
      have hfy := hfull Y hY e
      exact ⟨fun _ => hfy, fun _ => hfx⟩
    · rintro X ⟨σ, hσ, rfl⟩
      rcases h1.1 σ hσ with ⟨τ, hrev, hτ⟩
      exact ⟨τ, hτ, (hrev_sign σ τ hrev).symm⟩
    · rintro X Y ⟨σ, hσ, rfl⟩ ⟨τ, hτ, rfl⟩ hXY
      rcases hgraph.2.2 σ τ hσ hτ with ⟨used, hseq⟩
      cases hseq with
      | nil _ => exact absurd rfl hXY
      | @cons used' _ μ _ f _ hflips hnotused hseq' =>
        have hst : signVec σ f ≠ signVec τ f :=
          (simpleAllowableSeq_used_iff (SimpleAllowableSeq.cons hσ hflips hnotused hseq') f).mp
            (Or.inl rfl)
        have hsep : (signVec σ f = Sign.pos ∧ signVec τ f = Sign.neg) ∨
            (signVec σ f = Sign.neg ∧ signVec τ f = Sign.pos) := by
          have hnz1 := signVec_ne_zero σ f
          have hnz2 := signVec_ne_zero τ f
          cases hs1 : signVec σ f <;> cases hs2 : signVec τ f <;> simp_all
        have hμ_win : InWindow n m μ := by
          cases hseq' with
          | nil h => exact h
          | cons h _ _ _ => exact h
        refine ⟨f, hsep, signVec μ, ⟨μ, hμ_win, rfl⟩, ?_, ?_⟩
        · intro e hef
          have heq : f = e := hpar f e hef
          subst heq
          have hnz1 := signVec_ne_zero σ f
          have hnz2 := signVec_ne_zero μ f
          have hne := hflips.2.1
          cases hs1 : signVec σ f <;> cases hs2 : signVec μ f <;> simp_all [Sign.negate]
        · intro e hnef
          have hne : e ≠ f := fun h => by
            subst h; exact hnef (Or.inl (fun _ _ => rfl))
          exact (hflips.2.2 e hne).symm
  -- Part 3: IsSweepAcycloid
  have hsweep : IsSweepAcycloid (TopeSet (InWindow n m)) := by
    refine ⟨hacyc, ?_, ?_⟩
    · rintro X ⟨σ, _, rfl⟩ i j k hij hjk
      have htr := h2.2.2.2 σ i j k hij hjk
      have hnz1 := signVec_ne_zero σ ⟨i, j, hij⟩
      have hnz2 := signVec_ne_zero σ ⟨j, k, hjk⟩
      have hnz3 := signVec_ne_zero σ ⟨i, k, Nat.lt_trans hij hjk⟩
      right
      cases h1' : signVec σ ⟨i, j, hij⟩ <;>
        cases h2' : signVec σ ⟨j, k, hjk⟩ <;>
        cases h3' : signVec σ ⟨i, k, Nat.lt_trans hij hjk⟩ <;>
        simp_all
    · intro a b c hab hbc hac hpar_ab_bc
      have heq := hpar _ _ hpar_ab_bc
      exfalso
      -- unorderedPair a b hab = unorderedPair b c hbc implies {a, b} = {b, c}, contradicting a ≠ c
      dsimp [unorderedPair] at heq
      by_cases h1' : a.val < b.val <;> by_cases h2' : b.val < c.val <;>
        simp only [h1', h2', dite_true, dite_false] at heq
      · have hfst := congrArg Pair.fst heq; dsimp at hfst; exact hab hfst
      · have hfst := congrArg Pair.fst heq; dsimp at hfst; exact hac hfst
      · have hsnd := congrArg Pair.snd heq; dsimp at hsnd; exact hac hsnd
      · have hsnd := congrArg Pair.snd heq; dsimp at hsnd; exact hab hsnd
  exact ⟨hgraph, ⟨hacyc, hfull, hpar⟩, hsweep⟩

/-- **Direct Master Theorem Answering Padrol–Philippe Question 7.21 (eliminates Draft 1 Corollary 2):**
For every rank `r ≥ 4`, `W(r + 2, 3)` is a simple allowable graph of permutations (Def. 7.5),
`T_{W(r + 2, 3)}` is a simple sweep acycloid (Defs. 7.10 & 7.13) of VC dimension exactly `r`,
and `T_{W(r + 2, 3)}` is not the tope set of any oriented matroid on `Pair (r + 2)`. -/
theorem claim_q721_direct_all_ranks_ge_4 (r : Nat) (hr : 4 ≤ r) :
    IsSimpleAllowableGraph (InWindow (r + 2) 3) ∧
    IsSimpleAcycloid (TopeSet (InWindow (r + 2) 3)) ∧
    IsSweepAcycloid (TopeSet (InWindow (r + 2) 3)) ∧
    (∃ P : Fin r → Pair (r + 2), Function.Injective P ∧ IsShattered (InWindow (r + 2) 3) P) ∧
    (∀ P : Fin (r + 1) → Pair (r + 2), Function.Injective P →
      ¬ IsShattered (InWindow (r + 2) 3) P) ∧
    (¬ ∃ L : (Pair (r + 2) → Sign) → Prop,
      IsOrientedMatroid L ∧
      ∀ T : Pair (r + 2) → Sign, IsTope L T ↔ TopeSet (InWindow (r + 2) 3) T) := by
  have hs := claim_simple_allowable_graph_and_sweep_acycloid (r + 2) 3 (by omega) (by omega) (by omega)
  have h9 := claim9_padrol_philippe_q721_all_ranks_ge_4 r hr
  exact ⟨hs.1, hs.2.1, hs.2.2, h9.2.2.2.1, h9.2.2.2.2.1, h9.2.2.2.2.2⟩

/-! ### 3. Exact Shattered-Set Characterization, `VC(W(n, 1))`, and Matroid Obstruction -/

/-- Decidable existential quantifier over `Fin k`. -/
def existsFinBool : (k : Nat) → (Fin k → Bool) → Bool
  | 0, _ => false
  | k + 1, f =>
      f ⟨k, Nat.lt_succ_self k⟩ ||
        existsFinBool k (fun i => f ⟨i.val, Nat.lt_trans i.isLt (Nat.lt_succ_self k)⟩)

/-- Boolean adjacency in the undirected graph on `Fin n` with edge family `P : Fin k → Pair n`. -/
def graphAdjBool {n k : Nat} (P : Fin k → Pair n) (u v : Fin n) : Bool :=
  existsFinBool k (fun r =>
    ((P r).fst == u && (P r).snd == v) || ((P r).fst == v && (P r).snd == u))

/-- Reachability within `s` edges in the graph defined by `P : Fin k → Pair n`. -/
def graphReachSteps {n k : Nat} (P : Fin k → Pair n) : Nat → Fin n → Fin n → Bool
  | 0, u, v => u == v
  | s + 1, u, v =>
      graphReachSteps P s u v ||
        existsFinBool n (fun w => graphReachSteps P s u w && graphAdjBool P w v)

/-- Connected-component size of vertex `x` in the graph `P : Fin k → Pair n`. -/
def compSize {n k : Nat} (P : Fin k → Pair n) (x : Fin n) : Nat :=
  sumFin n (fun v => if graphReachSteps P n x v = true then 1 else 0)

/-- Undirected reachability in `P` avoiding edge index `forbid`. -/
inductive GraphPathAvoid {n k : Nat} (P : Fin k → Pair n) (forbid : Fin k) :
    Fin n → Fin n → Prop where
  | refl (u : Fin n) : GraphPathAvoid P forbid u u
  | step {u w v : Fin n} (r : Fin k) :
      r ≠ forbid →
      (((P r).fst = u ∧ (P r).snd = w) ∨ ((P r).fst = w ∧ (P r).snd = u)) →
      GraphPathAvoid P forbid w v →
      GraphPathAvoid P forbid u v

/-- `P : Fin k → Pair n` is a forest (acyclic): removing any edge disconnects its endpoints. -/
def IsForest {n k : Nat} (P : Fin k → Pair n) : Prop :=
  ∀ r : Fin k, ¬ GraphPathAvoid P r (P r).fst (P r).snd

/-- Append one pair `e` to a family `A : Fin a → Pair n`. -/
def appendPair {n a : Nat} (A : Fin a → Pair n) (e : Pair n) : Fin (a + 1) → Pair n :=
  fun i => if h : i.val < a then A ⟨i.val, h⟩ else e

-- Private helpers for GraphPath and forest structure
private theorem existsFinBool_iff {k : Nat} (f : Fin k → Bool) :
    existsFinBool k f = true ↔ ∃ i : Fin k, f i = true := by
  induction k with
  | zero =>
    constructor
    · intro h; cases h
    · rintro ⟨i, _⟩; exact Fin.elim0 i
  | succ k ih =>
    simp only [existsFinBool, Bool.or_eq_true]
    constructor
    · rintro (htop | hrest)
      · exact ⟨⟨k, Nat.lt_succ_self k⟩, htop⟩
      · rcases (ih _).mp hrest with ⟨i, hi⟩
        exact ⟨⟨i.val, Nat.lt_trans i.isLt (Nat.lt_succ_self k)⟩, hi⟩
    · rintro ⟨i, hi⟩
      by_cases h : i.val = k
      · left
        have heq : i = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext h
        rw [← heq]; exact hi
      · right
        have hlt : i.val < k := by have := i.isLt; omega
        exact (ih _).mpr ⟨⟨i.val, hlt⟩, by simpa using hi⟩

private def GraphAdjP {n k : Nat} (P : Fin k → Pair n) (u v : Fin n) : Prop :=
  ∃ r : Fin k, ((P r).fst = u ∧ (P r).snd = v) ∨ ((P r).fst = v ∧ (P r).snd = u)

private theorem graphAdjBool_iff {n k : Nat} (P : Fin k → Pair n) (u v : Fin n) :
    graphAdjBool P u v = true ↔ GraphAdjP P u v := by
  unfold graphAdjBool GraphAdjP
  rw [existsFinBool_iff]
  constructor
  · rintro ⟨r, hr⟩
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hr
    exact ⟨r, hr⟩
  · rintro ⟨r, hr⟩
    refine ⟨r, ?_⟩
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq]
    exact hr

private inductive WalkLen {n k : Nat} (P : Fin k → Pair n) : Nat → Fin n → Fin n → Prop where
  | nil (u : Fin n) : WalkLen P 0 u u
  | cons {L : Nat} {u w v : Fin n} : GraphAdjP P u w → WalkLen P L w v → WalkLen P (L + 1) u v

private theorem walkLen_trans {n k : Nat} {P : Fin k → Pair n} {L1 L2 : Nat} {u w v : Fin n}
    (h1 : WalkLen P L1 u w) (h2 : WalkLen P L2 w v) : WalkLen P (L1 + L2) u v := by
  induction h1 with
  | nil _ => simpa using h2
  | cons hadj _ ih =>
    have := WalkLen.cons hadj (ih h2)
    simpa [Nat.succ_add] using this

private theorem walkLen_symm {n k : Nat} {P : Fin k → Pair n} {L : Nat} {u v : Fin n}
    (h : WalkLen P L u v) : WalkLen P L v u := by
  induction h with
  | nil u => exact WalkLen.nil u
  | @cons L' u w v hadj _ ih =>
    have hadj' : GraphAdjP P w u := by
      rcases hadj with ⟨r, h1 | h2⟩
      · exact ⟨r, Or.inr h1⟩
      · exact ⟨r, Or.inl h2⟩
    exact walkLen_trans ih (WalkLen.cons hadj' (WalkLen.nil u))

private theorem graphReachSteps_iff_walk {n k : Nat} (P : Fin k → Pair n) (s : Nat) (u v : Fin n) :
    graphReachSteps P s u v = true ↔ ∃ L : Nat, L ≤ s ∧ WalkLen P L u v := by
  induction s generalizing v with
  | zero =>
    simp only [graphReachSteps, beq_iff_eq]
    constructor
    · intro h; subst h; exact ⟨0, Nat.le_refl 0, WalkLen.nil u⟩
    · rintro ⟨L, hL, hw⟩
      have h0 : L = 0 := by omega
      subst h0
      cases hw; rfl
  | succ s ih =>
    simp only [graphReachSteps, Bool.or_eq_true, existsFinBool_iff, Bool.and_eq_true]
    constructor
    · rintro (hprev | ⟨w, hw, hadj⟩)
      · rcases (ih v).mp hprev with ⟨L, hL, hwalk⟩
        exact ⟨L, Nat.le_succ_of_le hL, hwalk⟩
      · rcases (ih w).mp hw with ⟨L, hL, hwalk⟩
        have hadj' := (graphAdjBool_iff P w v).mp hadj
        exact ⟨L + 1, Nat.succ_le_succ hL, walkLen_trans hwalk (WalkLen.cons hadj' (WalkLen.nil v))⟩
    · rintro ⟨L, hL, hwalk⟩
      by_cases hLs : L ≤ s
      · left; exact (ih v).mpr ⟨L, hLs, hwalk⟩
      · right
        have hLeq : L = s + 1 := by omega
        subst hLeq
        have hrev := walkLen_symm hwalk
        cases hrev with
        | @cons _ _ w _ hadj hw_rest =>
          have hadj' : GraphAdjP P w v := by
            rcases hadj with ⟨r, h1 | h2⟩
            · exact ⟨r, Or.inr h1⟩
            · exact ⟨r, Or.inl h2⟩
          exact ⟨w, (ih w).mpr ⟨s, Nat.le_refl s, walkLen_symm hw_rest⟩,
            (graphAdjBool_iff P w v).mpr hadj'⟩

private theorem walk_nth {n k : Nat} {P : Fin k → Pair n} {L : Nat} {u v : Fin n}
    (hw : WalkLen P L u v) :
    ∃ f : Fin (L + 1) → Fin n, f ⟨0, Nat.zero_lt_succ L⟩ = u ∧ f ⟨L, Nat.lt_succ_self L⟩ = v ∧
      ∀ i : Nat, ∀ hi : i < L, GraphAdjP P (f ⟨i, Nat.lt_succ_of_lt hi⟩) (f ⟨i + 1, Nat.succ_lt_succ hi⟩) := by
  induction hw with
  | nil u =>
    exact ⟨fun _ => u, rfl, rfl, fun _ hi => absurd hi (Nat.not_lt_zero _)⟩
  | @cons L' u w v hadj _ ih =>
    rcases ih with ⟨f, hf0, hfL, hfadj⟩
    let g : Fin (L' + 2) → Fin n := fun i =>
      if h : i.val = 0 then u else f ⟨i.val - 1, by have := i.isLt; omega⟩
    refine ⟨g, rfl, ?_, ?_⟩
    · dsimp [g]; exact hfL
    · intro i hi
      cases i with
      | zero =>
        dsimp [g]
        change GraphAdjP P u (f ⟨0, Nat.zero_lt_succ L'⟩)
        rw [hf0]
        exact hadj
      | succ i' =>
        dsimp [g]
        exact hfadj i' (by omega)

private theorem walk_of_seq {n k : Nat} {P : Fin k → Pair n} {L : Nat} (f : Fin (L + 1) → Fin n)
    (hf : ∀ i : Nat, ∀ hi : i < L, GraphAdjP P (f ⟨i, Nat.lt_succ_of_lt hi⟩) (f ⟨i + 1, Nat.succ_lt_succ hi⟩)) :
    ∀ (a b : Nat) (ha : a ≤ b) (hb : b ≤ L),
      WalkLen P (b - a) (f ⟨a, by omega⟩) (f ⟨b, by omega⟩) := by
  intro a b ha hb
  have hgen : ∀ (d : Nat) (a0 : Nat) (had : a0 + d ≤ L),
      WalkLen P d (f ⟨a0, by omega⟩) (f ⟨a0 + d, by omega⟩) := by
    intro d
    induction d with
    | zero => intro a0 _; exact WalkLen.nil _
    | succ d ih =>
      intro a0 had
      have h1 := hf a0 (by omega)
      have h2 := ih (a0 + 1) (by omega)
      have hfin : (⟨a0 + 1 + d, by omega⟩ : Fin (L + 1)) = ⟨a0 + (d + 1), by omega⟩ :=
        Fin.ext (by dsimp; omega)
      rw [hfin] at h2
      exact WalkLen.cons h1 h2
  have h := hgen (b - a) a (by omega)
  have hfin : (⟨a + (b - a), by omega⟩ : Fin (L + 1)) = ⟨b, by omega⟩ := Fin.ext (by dsimp; omega)
  rw [hfin] at h
  exact h

private theorem exists_min_nat_up (Q : Nat → Prop) (h : ∃ m : Nat, Q m) :
    ∃ m : Nat, Q m ∧ ∀ m' : Nat, m' < m → ¬ Q m' := by
  rcases h with ⟨m0, hm0⟩
  suffices ∀ k : Nat, (∃ m : Nat, m ≤ k ∧ Q m) → ∃ m : Nat, Q m ∧ ∀ m' : Nat, m' < m → ¬ Q m' by
    exact this m0 ⟨m0, Nat.le_refl m0, hm0⟩
  intro k
  induction k with
  | zero =>
    rintro ⟨m, hm, hqm⟩
    have h0 : m = 0 := by omega
    subst h0
    exact ⟨0, hqm, fun _ hlt => absurd hlt (Nat.not_lt_zero _)⟩
  | succ k ih =>
    rintro ⟨m, hm, hqm⟩
    by_cases hex : ∃ m1 : Nat, m1 ≤ k ∧ Q m1
    · exact ih hex
    · refine ⟨m, hqm, fun m' hlt hqm' => hex ⟨m', by omega, hqm'⟩⟩

private theorem shortest_walk_lt_n {n k : Nat} {P : Fin k → Pair n} {L : Nat} {u v : Fin n}
    (hw : WalkLen P L u v) (hmin : ∀ L' : Nat, L' < L → ¬ WalkLen P L' u v) : L < n := by
  rcases walk_nth hw with ⟨f, hf0, hfL, hfadj⟩
  have hinj : Function.Injective f := by
    intro i j hij
    by_cases heq : i.val = j.val
    · exact Fin.ext heq
    · exfalso
      have hlt : i.val < j.val ∨ j.val < i.val := by omega
      rcases hlt with h | h
      · have hw1 := walk_of_seq f hfadj 0 i.val (Nat.zero_le _) (by have := i.isLt; omega)
        have hw2 := walk_of_seq f hfadj j.val L (by have := j.isLt; omega) (Nat.le_refl L)
        rw [hf0] at hw1; rw [hfL, ← hij] at hw2
        exact hmin ((i.val - 0) + (L - j.val)) (by omega) (walkLen_trans hw1 hw2)
      · have hw1 := walk_of_seq f hfadj 0 j.val (Nat.zero_le _) (by have := j.isLt; omega)
        have hw2 := walk_of_seq f hfadj i.val L (by have := i.isLt; omega) (Nat.le_refl L)
        rw [hf0] at hw1; rw [hfL, hij] at hw2
        exact hmin ((j.val - 0) + (L - i.val)) (by omega) (walkLen_trans hw1 hw2)
  have hle := pigeonhole_fin f hinj
  omega

private theorem graphReachSteps_n_iff {n k : Nat} (P : Fin k → Pair n) (u v : Fin n) :
    graphReachSteps P n u v = true ↔ ∃ L : Nat, WalkLen P L u v := by
  rw [graphReachSteps_iff_walk]
  constructor
  · rintro ⟨L, _, hw⟩; exact ⟨L, hw⟩
  · intro hex
    rcases exists_min_nat_up (fun L => WalkLen P L u v) hex with ⟨L, hw, hmin⟩
    have hlt := shortest_walk_lt_n hw hmin
    exact ⟨L, Nat.le_of_lt hlt, hw⟩

private theorem graphReachSteps_n_refl {n k : Nat} (P : Fin k → Pair n) (u : Fin n) :
    graphReachSteps P n u u = true :=
  (graphReachSteps_n_iff P u u).mpr ⟨0, WalkLen.nil u⟩

private theorem graphReachSteps_n_symm {n k : Nat} (P : Fin k → Pair n) {u v : Fin n}
    (h : graphReachSteps P n u v = true) : graphReachSteps P n v u = true := by
  rcases (graphReachSteps_n_iff P u v).mp h with ⟨L, hw⟩
  exact (graphReachSteps_n_iff P v u).mpr ⟨L, walkLen_symm hw⟩

private theorem graphReachSteps_n_trans {n k : Nat} (P : Fin k → Pair n) {u w v : Fin n}
    (h1 : graphReachSteps P n u w = true) (h2 : graphReachSteps P n w v = true) :
    graphReachSteps P n u v = true := by
  rcases (graphReachSteps_n_iff P u w).mp h1 with ⟨L1, hw1⟩
  rcases (graphReachSteps_n_iff P w v).mp h2 with ⟨L2, hw2⟩
  exact (graphReachSteps_n_iff P u v).mpr ⟨L1 + L2, walkLen_trans hw1 hw2⟩

-- Drop the last edge of Fin (k + 1) -> Pair n
private def initEdges {n k : Nat} (P : Fin (k + 1) → Pair n) : Fin k → Pair n :=
  fun r => P ⟨r.val, Nat.lt_trans r.isLt (Nat.lt_succ_self k)⟩

private theorem isForest_init {n k : Nat} {P : Fin (k + 1) → Pair n} (hf : IsForest P) :
    IsForest (initEdges P) := by
  intro r hpath
  let r' : Fin (k + 1) := ⟨r.val, Nat.lt_trans r.isLt (Nat.lt_succ_self k)⟩
  apply hf r'
  have lift : ∀ {u v : Fin n}, GraphPathAvoid (initEdges P) r u v → GraphPathAvoid P r' u v := by
    intro u v hp
    induction hp with
    | refl u => exact GraphPathAvoid.refl u
    | step s hs hadj _ ih =>
      have hs' : (⟨s.val, Nat.lt_trans s.isLt (Nat.lt_succ_self k)⟩ : Fin (k + 1)) ≠ r' := by
        intro heq; apply hs; exact Fin.ext (by simpa [r'] using congrArg Fin.val heq)
      exact GraphPathAvoid.step ⟨s.val, Nat.lt_trans s.isLt (Nat.lt_succ_self k)⟩ hs' hadj ih
  exact lift hpath

private theorem walk_init_to_avoid_last {n k : Nat} {P : Fin (k + 1) → Pair n}
    {L : Nat} {u v : Fin n} (hw : WalkLen (initEdges P) L u v) :
    GraphPathAvoid P ⟨k, Nat.lt_succ_self k⟩ u v := by
  induction hw with
  | nil u => exact GraphPathAvoid.refl u
  | cons hadj _ ih =>
    rcases hadj with ⟨r, hr⟩
    have hne : (⟨r.val, Nat.lt_trans r.isLt (Nat.lt_succ_self k)⟩ : Fin (k + 1)) ≠
        ⟨k, Nat.lt_succ_self k⟩ := by
      intro heq; have hv := congrArg Fin.val heq; have hrlt := r.isLt; dsimp at hv; omega
    exact GraphPathAvoid.step ⟨r.val, Nat.lt_trans r.isLt (Nat.lt_succ_self k)⟩ hne hr ih

-- Every forest is 2-colorable (by induction on k)
private theorem forest_two_color {n k : Nat} (P : Fin k → Pair n) (hf : IsForest P) :
    ∃ col : Fin n → Bool, ∀ r : Fin k, col (P r).fst ≠ col (P r).snd := by
  induction k with
  | zero => exact ⟨fun _ => false, fun r => Fin.elim0 r⟩
  | succ k ih =>
    rcases ih (initEdges P) (isForest_init hf) with ⟨col, hcol⟩
    let last : Fin (k + 1) := ⟨k, Nat.lt_succ_self k⟩
    let u0 := (P last).fst
    let v0 := (P last).snd
    have hnotreach : graphReachSteps (initEdges P) n v0 u0 = false := by
      by_cases h : graphReachSteps (initEdges P) n v0 u0 = true
      · exfalso
        rcases (graphReachSteps_n_iff (initEdges P) v0 u0).mp h with ⟨L, hw⟩
        exact hf last (walk_init_to_avoid_last (walkLen_symm hw))
      · cases hb : graphReachSteps (initEdges P) n v0 u0 <;> simp_all
    let col' : Fin n → Bool := fun w =>
      if col u0 == col v0 && graphReachSteps (initEdges P) n v0 w then !(col w) else col w
    refine ⟨col', ?_⟩
    intro r
    by_cases hr : r.val < k
    · let r0 : Fin k := ⟨r.val, hr⟩
      have heq : P r = initEdges P r0 := rfl
      rw [heq]
      have hsame : graphReachSteps (initEdges P) n v0 (initEdges P r0).fst =
          graphReachSteps (initEdges P) n v0 (initEdges P r0).snd := by
        have hstep : GraphAdjP (initEdges P) (initEdges P r0).fst (initEdges P r0).snd :=
          ⟨r0, Or.inl ⟨rfl, rfl⟩⟩
        have hstep' : GraphAdjP (initEdges P) (initEdges P r0).snd (initEdges P r0).fst :=
          ⟨r0, Or.inr ⟨rfl, rfl⟩⟩
        have h1 : graphReachSteps (initEdges P) n v0 (initEdges P r0).fst = true →
            graphReachSteps (initEdges P) n v0 (initEdges P r0).snd = true := fun h =>
          graphReachSteps_n_trans (initEdges P) h
            ((graphReachSteps_n_iff _ _ _).mpr ⟨1, WalkLen.cons hstep (WalkLen.nil _)⟩)
        have h2 : graphReachSteps (initEdges P) n v0 (initEdges P r0).snd = true →
            graphReachSteps (initEdges P) n v0 (initEdges P r0).fst = true := fun h =>
          graphReachSteps_n_trans (initEdges P) h
            ((graphReachSteps_n_iff _ _ _).mpr ⟨1, WalkLen.cons hstep' (WalkLen.nil _)⟩)
        cases hb1 : graphReachSteps (initEdges P) n v0 (initEdges P r0).fst <;>
          cases hb2 : graphReachSteps (initEdges P) n v0 (initEdges P r0).snd <;> simp_all
      dsimp [col']
      rw [hsame]
      have hne := hcol r0
      cases (col u0 == col v0 && graphReachSteps (initEdges P) n v0 (initEdges P r0).snd)
      · exact hne
      · intro h; apply hne
        cases h1 : col (initEdges P r0).fst <;> cases h2 : col (initEdges P r0).snd <;> simp_all
    · have hrlast : r = last := Fin.ext (by have := r.isLt; dsimp [last]; omega)
      rw [hrlast]
      dsimp [col']
      change (if col u0 == col v0 && graphReachSteps (initEdges P) n v0 u0 then !col u0 else col u0) ≠
        (if col u0 == col v0 && graphReachSteps (initEdges P) n v0 v0 then !col v0 else col v0)
      rw [hnotreach, graphReachSteps_n_refl]
      cases hc1 : col u0 <;> cases hc2 : col v0 <;> decide

private theorem walk_color_parity_up {n k : Nat} {P : Fin k → Pair n} {col : Fin n → Bool}
    (hcol : ∀ r : Fin k, col (P r).fst ≠ col (P r).snd)
    {L : Nat} {u v : Fin n} (hw : WalkLen P L u v) :
    col v = if L % 2 = 0 then col u else !(col u) := by
  induction hw with
  | nil u => simp
  | @cons L' u w v hadj _ ih =>
    have hne : col u ≠ col w := by
      rcases hadj with ⟨r, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
      · rw [← h1, ← h2]; exact hcol r
      · rw [← h1, ← h2]; exact (hcol r).symm
    have hcw : col w = !(col u) := by
      cases hu : col u <;> cases hw' : col w <;> simp_all
    rw [ih, hcw]
    by_cases hpar : L' % 2 = 0
    · have hpar' : (L' + 1) % 2 ≠ 0 := by omega
      simp [hpar, hpar']
    · have hpar' : (L' + 1) % 2 = 0 := by omega
      simp [hpar, hpar']

-- Topological sort of any oriented forest (by 1-line component shift on k)
private theorem forest_topo_sort {n k : Nat} (P : Fin k → Pair n) (hf : IsForest P)
    (pattern : Fin k → Bool) :
    ∃ rk : Fin n → Nat, Function.Injective rk ∧
      ∀ r : Fin k, rk (P r).fst < rk (P r).snd ↔ pattern r = true := by
  induction k with
  | zero =>
    exact ⟨fun i => i.val, fun a b h => Fin.ext h, fun r => Fin.elim0 r⟩
  | succ k ih =>
    let pat0 : Fin k → Bool := fun r => pattern ⟨r.val, Nat.lt_trans r.isLt (Nat.lt_succ_self k)⟩
    rcases ih (initEdges P) (isForest_init hf) pat0 with ⟨rk, hrk_inj, hrk_ord⟩
    -- Compute upper bound M > rk w for all w : Fin n
    let M : Nat := sumFin n rk + 1
    have hltM : ∀ w : Fin n, rk w < M := by
      intro w
      have h1 : rk w ≤ sumFin n rk := by
        have hsing := sumFin_single w (rk w)
        have hle := sumFin_le (f := fun i => if i = w then rk w else 0) (g := rk) (fun i => by
          by_cases h : i = w
          · subst h; simp
          · simp [h])
        omega
      omega
    let last : Fin (k + 1) := ⟨k, Nat.lt_succ_self k⟩
    let u0 := (P last).fst
    let v0 := (P last).snd
    have hnotreach : graphReachSteps (initEdges P) n v0 u0 = false := by
      by_cases h : graphReachSteps (initEdges P) n v0 u0 = true
      · exfalso
        rcases (graphReachSteps_n_iff (initEdges P) v0 u0).mp h with ⟨L, hw⟩
        exact hf last (walk_init_to_avoid_last (walkLen_symm hw))
      · cases hb : graphReachSteps (initEdges P) n v0 u0 <;> simp_all
    let target : Fin n := if pattern last = true then v0 else u0
    let rk' : Fin n → Nat := fun w =>
      if graphReachSteps (initEdges P) n target w = true then M + rk w else rk w
    refine ⟨rk', ?_, ?_⟩
    · intro a b hab
      dsimp [rk'] at hab
      by_cases ha : graphReachSteps (initEdges P) n target a = true <;>
        by_cases hb : graphReachSteps (initEdges P) n target b = true <;>
        simp only [ha, hb, ite_true] at hab
      · exact hrk_inj (by omega)
      · exfalso; have hmb := hltM b; dsimp [M] at hmb hab; omega
      · exfalso; have hma := hltM a; dsimp [M] at hma hab; omega
      · exact hrk_inj hab
    · intro r
      by_cases hr : r.val < k
      · let r0 : Fin k := ⟨r.val, hr⟩
        have heq : P r = initEdges P r0 := rfl
        have hpat : pattern r = pat0 r0 := rfl
        rw [heq, hpat]
        have hsame : graphReachSteps (initEdges P) n target (initEdges P r0).fst =
            graphReachSteps (initEdges P) n target (initEdges P r0).snd := by
          have hstep : GraphAdjP (initEdges P) (initEdges P r0).fst (initEdges P r0).snd :=
            ⟨r0, Or.inl ⟨rfl, rfl⟩⟩
          have hstep' : GraphAdjP (initEdges P) (initEdges P r0).snd (initEdges P r0).fst :=
            ⟨r0, Or.inr ⟨rfl, rfl⟩⟩
          have h1 : graphReachSteps (initEdges P) n target (initEdges P r0).fst = true →
              graphReachSteps (initEdges P) n target (initEdges P r0).snd = true := fun h =>
            graphReachSteps_n_trans (initEdges P) h
              ((graphReachSteps_n_iff _ _ _).mpr ⟨1, WalkLen.cons hstep (WalkLen.nil _)⟩)
          have h2 : graphReachSteps (initEdges P) n target (initEdges P r0).snd = true →
              graphReachSteps (initEdges P) n target (initEdges P r0).fst = true := fun h =>
            graphReachSteps_n_trans (initEdges P) h
              ((graphReachSteps_n_iff _ _ _).mpr ⟨1, WalkLen.cons hstep' (WalkLen.nil _)⟩)
          cases hb1 : graphReachSteps (initEdges P) n target (initEdges P r0).fst <;>
            cases hb2 : graphReachSteps (initEdges P) n target (initEdges P r0).snd <;> simp_all
        dsimp [rk']
        rw [hsame]
        by_cases hc : graphReachSteps (initEdges P) n target (initEdges P r0).snd = true
        · simp only [hc, ite_true]
          rw [← hrk_ord r0]; omega
        · simp only [hc]
          exact hrk_ord r0
      · have hrlast : r = last := Fin.ext (by have := r.isLt; dsimp [last]; omega)
        rw [hrlast]
        have hfst_u0 : (P last).fst = u0 := rfl
        have hsnd_v0 : (P last).snd = v0 := rfl
        rw [hfst_u0, hsnd_v0]
        dsimp [rk', target]
        by_cases hp : pattern last = true
        · simp only [hp, ite_true, hnotreach, graphReachSteps_n_refl, Bool.false_eq_true, ite_false]
          have hmu := hltM u0
          dsimp [M] at hmu ⊢
          constructor <;> intro _
          · trivial
          · omega
        · have hnotreach' : graphReachSteps (initEdges P) n u0 v0 = false := by
            by_cases h : graphReachSteps (initEdges P) n u0 v0 = true
            · have := graphReachSteps_n_symm (initEdges P) h
              rw [hnotreach] at this; cases this
            · cases hb : graphReachSteps (initEdges P) n u0 v0 <;> simp_all
          simp only [hp, ite_false, graphReachSteps_n_refl, hnotreach', ite_true, Bool.false_eq_true]
          have hmv := hltM v0
          dsimp [M] at hmv ⊢
          constructor
          · intro hlt; omega
          · intro h; cases h

-- Compressed rank within a boolean subset Q of Fin n
private theorem compressed_rank_props {n : Nat} (Q : Fin n → Bool) (rk : Fin n → Nat)
    (hrk : Function.Injective rk) :
    let rQ : Fin n → Nat := fun v => sumFin n (fun u => if Q u = true ∧ rk u < rk v then 1 else 0)
    let sz : Nat := sumFin n (fun u => if Q u = true then 1 else 0)
    (∀ v : Fin n, Q v = true → rQ v < sz) ∧
    (∀ u v : Fin n, Q u = true → Q v = true → (rQ u < rQ v ↔ rk u < rk v)) ∧
    (∀ t : Nat, t ≤ sz → sumFin n (fun v => if Q v = true ∧ rQ v < t then 1 else 0) = t) := by
  intro rQ sz
  have hlt : ∀ v : Fin n, Q v = true → rQ v < sz := by
    intro v hQv
    have hupd := sumFin_update (fun u => if Q u = true ∧ rk u < rk v then 1 else 0) v 1
    have hv0 : (if Q v = true ∧ rk v < rk v then (1 : Nat) else 0) = 0 := by simp [Nat.lt_irrefl]
    rw [hv0, Nat.add_zero] at hupd
    have hle : sumFin n (fun u => if u = v then 1 else if Q u = true ∧ rk u < rk v then 1 else 0) ≤ sz := by
      apply sumFin_le; intro u
      by_cases huv : u = v
      · subst huv; simp [hQv]
      · simp only [huv, ite_false]
        by_cases hQu : Q u = true
        · by_cases hlt' : rk u < rk v <;> simp [hQu, hlt']
        · simp [hQu]
    dsimp [rQ] at hupd ⊢
    omega
  have hmono : ∀ u v : Fin n, Q u = true → Q v = true → rk u < rk v → rQ u < rQ v := by
    intro u v hQu _ huv
    have hupd := sumFin_update (fun w => if Q w = true ∧ rk w < rk u then 1 else 0) u 1
    have hu0 : (if Q u = true ∧ rk u < rk u then (1 : Nat) else 0) = 0 := by simp [Nat.lt_irrefl]
    rw [hu0, Nat.add_zero] at hupd
    have hle : sumFin n (fun w => if w = u then 1 else if Q w = true ∧ rk w < rk u then 1 else 0) ≤ rQ v := by
      apply sumFin_le; intro w
      by_cases hwu : w = u
      · subst hwu; simp [hQu, huv]
      · simp only [hwu, ite_false]
        by_cases h1 : Q w = true ∧ rk w < rk u
        · have h2 : Q w = true ∧ rk w < rk v := ⟨h1.1, Nat.lt_trans h1.2 huv⟩
          simp [h1, h2]
        · simp [h1]
    dsimp [rQ] at hupd hle ⊢
    omega
  have hiff : ∀ u v : Fin n, Q u = true → Q v = true → (rQ u < rQ v ↔ rk u < rk v) := by
    intro u v hQu hQv
    constructor
    · intro hlt'
      rcases Nat.lt_trichotomy (rk u) (rk v) with h1 | h2 | h3
      · exact h1
      · have := hrk h2; subst this; exact absurd hlt' (Nat.lt_irrefl _)
      · exact absurd (Nat.lt_trans hlt' (hmono v u hQv hQu h3)) (Nat.lt_irrefl _)
    · exact hmono u v hQu hQv
  have hinjQ : ∀ u v : Fin n, Q u = true → Q v = true → rQ u = rQ v → u = v := by
    intro u v hQu hQv heq
    rcases Nat.lt_trichotomy (rk u) (rk v) with h1 | h2 | h3
    · exact absurd heq (Nat.ne_of_lt (hmono u v hQu hQv h1))
    · exact hrk h2
    · exact absurd heq.symm (Nat.ne_of_lt (hmono v u hQv hQu h3))
  -- Count of Q-elements with rQ v < t equals t for every t ≤ sz
  -- First show surjectivity of rQ on Q onto {0, ..., sz - 1} via pigeonhole!
  have hsurj : ∀ t : Nat, t < sz → ∃ v : Fin n, Q v = true ∧ rQ v = t := by
    intro t ht
    -- Every value in {0, ..., sz - 1} must be hit by Q; otherwise Q injects into sz - 1
    -- Even simpler: prove by induction on sz using an explicit Fin sz enumeration of Q?
    -- Direct via sumFin: sumFin n (fun v => if Q v = true then 1 else 0) = sz,
    -- and every Q-element maps to Fin sz injectively via rQ!
    -- Build injection Fin sz -> Fin n? No, we only need: if no v has Q v ∧ rQ v = t,
    -- then sum over {0..sz-1} of indicator (∃ v, Q v ∧ rQ v = s) is ≤ sz - 1, yet equals sz!
    by_cases hex : ∃ v : Fin n, Q v = true ∧ rQ v = t
    · exact hex
    · exfalso
      -- Double count: sum_{s < sz} (sum_{v : Fin n} if Q v ∧ rQ v = s then 1 else 0)
      have hdouble : ∀ m : Nat,
          sumFin m (fun s => sumFin n (fun v => if Q v = true ∧ rQ v = s.val then 1 else 0)) =
          sumFin n (fun v => if Q v = true ∧ rQ v < m then 1 else 0) := by
        intro m
        induction m with
        | zero =>
          simp only [sumFin]
          symm; apply sumFin_eq_zero_iff.mpr; intro v; simp
        | succ m ih =>
          simp only [sumFin, ih]
          rw [← sumFin_add]
          apply sumFin_congr; intro v
          by_cases hQv : Q v = true
          · by_cases hm : rQ v = m
            · simp [hQv, hm]
            · by_cases hlt' : rQ v < m
              · have hlt2 : rQ v < m + 1 := Nat.lt_trans hlt' (Nat.lt_succ_self m)
                simp [hQv, hm, hlt', hlt2]
              · have hlt2 : ¬ (rQ v < m + 1) := by omega
                simp [hQv, hm, hlt', hlt2]
          · simp [hQv]
      have htot : sumFin n (fun v => if Q v = true ∧ rQ v < sz then 1 else 0) = sz := by
        apply sumFin_congr; intro v
        by_cases hQv : Q v = true
        · simp [hQv, hlt v hQv]
        · simp [hQv]
      have hterm_le : ∀ s : Fin sz,
          sumFin n (fun v => if Q v = true ∧ rQ v = s.val then 1 else 0) ≤ 1 := by
        intro s
        by_cases hhit : ∃ v : Fin n, Q v = true ∧ rQ v = s.val
        · rcases hhit with ⟨v0, hQv0, hr0⟩
          have hcongr : sumFin n (fun v => if Q v = true ∧ rQ v = s.val then 1 else 0) =
              sumFin n (fun v => if v = v0 then 1 else 0) := by
            apply sumFin_congr; intro v
            by_cases hv : v = v0
            · subst hv; simp [hQv0, hr0]
            · simp only [hv, ite_false]
              by_cases h : Q v = true ∧ rQ v = s.val
              · exact absurd (hinjQ v v0 h.1 hQv0 (h.2.trans hr0.symm)) hv
              · simp [h]
          rw [hcongr, sumFin_single]; exact Nat.le_refl 1
        · have hz : sumFin n (fun v => if Q v = true ∧ rQ v = s.val then 1 else 0) = 0 := by
            apply sumFin_eq_zero_iff.mpr; intro v
            by_cases h : Q v = true ∧ rQ v = s.val
            · exact absurd ⟨v, h⟩ hhit
            · simp [h]
          omega
      have ht0 : sumFin n (fun v => if Q v = true ∧ rQ v = t then 1 else 0) = 0 := by
        apply sumFin_eq_zero_iff.mpr; intro v
        by_cases h : Q v = true ∧ rQ v = t
        · exact absurd ⟨v, h⟩ hex
        · simp [h]
      have hsum_lt : sumFin sz (fun s => sumFin n (fun v => if Q v = true ∧ rQ v = s.val then 1 else 0)) < sz := by
        have hupd := sumFin_update
          (fun s : Fin sz => sumFin n (fun v => if Q v = true ∧ rQ v = s.val then 1 else 0)) ⟨t, ht⟩ 1
        simp only [ht0, Nat.add_zero] at hupd
        have hle : sumFin sz (fun s : Fin sz => if s = ⟨t, ht⟩ then 1 else
            sumFin n (fun v => if Q v = true ∧ rQ v = s.val then 1 else 0)) ≤ sz := by
          calc
            _ ≤ sumFin sz (fun _ => 1) := sumFin_le (fun s => by
              by_cases h : s = ⟨t, ht⟩
              · simp [h]
              · simp [h, hterm_le s])
            _ = sz := by rw [sumFin_const, Nat.mul_one]
        omega
      rw [hdouble sz, htot] at hsum_lt
      omega
  have hcnt : ∀ t : Nat, t ≤ sz →
      sumFin n (fun v => if Q v = true ∧ rQ v < t then 1 else 0) = t := by
    intro t
    induction t with
    | zero =>
      intro _; apply sumFin_eq_zero_iff.mpr; intro v; simp
    | succ t ih =>
      intro hts
      rcases hsurj t (by omega) with ⟨vt, hQvt, hrt⟩
      have hupd := sumFin_update (fun v => if Q v = true ∧ rQ v < t then 1 else 0) vt 1
      have hvt0 : (if Q vt = true ∧ rQ vt < t then (1 : Nat) else 0) = 0 := by simp [hrt, Nat.lt_irrefl]
      have hcongr : sumFin n (fun v => if Q v = true ∧ rQ v < t + 1 then 1 else 0) =
          sumFin n (fun v => if v = vt then 1 else if Q v = true ∧ rQ v < t then 1 else 0) := by
        apply sumFin_congr; intro v
        by_cases hv : v = vt
        · subst hv; simp [hQvt, hrt]
        · simp only [hv, ite_false]
          by_cases hQv : Q v = true
          · have hne : rQ v ≠ t := fun h => hv (hinjQ v vt hQv hQvt (h.trans hrt.symm))
            by_cases hlt' : rQ v < t
            · have hlt2 : rQ v < t + 1 := Nat.lt_trans hlt' (Nat.lt_succ_self t)
              simp [hQv, hlt', hlt2]
            · have hlt2 : ¬ (rQ v < t + 1) := by omega
              simp [hQv, hlt', hlt2]
          · simp [hQv]
      rw [hcongr]
      have hprev := ih (Nat.le_of_lt hts)
      omega
  exact ⟨hlt, hiff, hcnt⟩

-- Cycle obstruction: a shattered injective family must be a forest
private theorem shattered_isForest {n m k : Nat} {P : Fin k → Pair n}
    (hshat : IsShattered (InWindow n m) P) : IsForest P := by
  intro r0 hpath
  -- Convert GraphPathAvoid P r0 u v into shortest WalkLen in P avoiding r0
  let adjA : Fin n → Fin n → Prop := fun u v =>
    ∃ r : Fin k, r ≠ r0 ∧ (((P r).fst = u ∧ (P r).snd = v) ∨ ((P r).fst = v ∧ (P r).snd = u))
  -- Build a shortest avoiding walk from (P r0).fst to (P r0).snd
  have hex_seq : ∃ L : Nat, ∃ f : Fin (L + 1) → Fin n,
      f ⟨0, Nat.zero_lt_succ L⟩ = (P r0).fst ∧ f ⟨L, Nat.lt_succ_self L⟩ = (P r0).snd ∧
      ∀ i : Nat, ∀ hi : i < L, adjA (f ⟨i, Nat.lt_succ_of_lt hi⟩) (f ⟨i + 1, Nat.succ_lt_succ hi⟩) := by
    have hbuild : ∀ {u v : Fin n}, GraphPathAvoid P r0 u v →
        ∃ L : Nat, ∃ f : Fin (L + 1) → Fin n,
          f ⟨0, Nat.zero_lt_succ L⟩ = u ∧ f ⟨L, Nat.lt_succ_self L⟩ = v ∧
          ∀ i : Nat, ∀ hi : i < L, adjA (f ⟨i, Nat.lt_succ_of_lt hi⟩) (f ⟨i + 1, Nat.succ_lt_succ hi⟩) := by
      intro u v hp
      induction hp with
      | refl u => exact ⟨0, fun _ => u, rfl, rfl, fun _ hi => absurd hi (Nat.not_lt_zero _)⟩
      | @step u w v r hr hadj _ ih =>
        rcases ih with ⟨L, f, hf0, hfL, hfa⟩
        refine ⟨L + 1, fun i => if h : i.val = 0 then u else f ⟨i.val - 1, by have := i.isLt; omega⟩,
          rfl, hfL, ?_⟩
        intro i hi
        cases i with
        | zero => dsimp; change adjA u (f ⟨0, Nat.zero_lt_succ L⟩); rw [hf0]; exact ⟨r, hr, hadj⟩
        | succ i' => dsimp; exact hfa i' (by omega)
    exact hbuild hpath
  rcases exists_min_nat_up
    (fun L => ∃ f : Fin (L + 1) → Fin n,
      f ⟨0, Nat.zero_lt_succ L⟩ = (P r0).fst ∧ f ⟨L, Nat.lt_succ_self L⟩ = (P r0).snd ∧
      ∀ i : Nat, ∀ hi : i < L, adjA (f ⟨i, Nat.lt_succ_of_lt hi⟩) (f ⟨i + 1, Nat.succ_lt_succ hi⟩))
    hex_seq with ⟨L, ⟨f, hf0, hfL, hfa⟩, hmin⟩
  have hfinj : Function.Injective f := by
    intro i j hij
    by_cases heq : i.val = j.val
    · exact Fin.ext heq
    · exfalso
      have shortcut : ∀ a b : Fin (L + 1), a.val < b.val → f a = f b → False := by
        intro a b hab hfab
        have haLt : a.val < L + 1 := a.isLt
        have hbLt : b.val < L + 1 := b.isLt
        let L' := a.val + (L - b.val)
        let g : Fin (L' + 1) → Fin n := fun t =>
          if h : t.val ≤ a.val then f ⟨t.val, by omega⟩
          else f ⟨b.val + (t.val - a.val), by have := t.isLt; dsimp [L'] at this; omega⟩
        apply hmin L' (by dsimp [L']; omega)
        refine ⟨g, ?_, ?_, ?_⟩
        · exact hf0
        · dsimp [g]
          by_cases hba : L' ≤ a.val
          · have hbL : b.val = L := by dsimp [L'] at hba; omega
            have haL : L' = a.val := by dsimp [L'] at hba ⊢; omega
            simp only [hba, dite_true]
            have h1 : (⟨L', by omega⟩ : Fin (L + 1)) = a := Fin.ext haL
            rw [h1, hfab]
            have h2 : b = ⟨L, Nat.lt_succ_self L⟩ := Fin.ext hbL
            rw [h2, hfL]
          · simp only [hba, dite_false]
            have h1 : (⟨b.val + (L' - a.val), by dsimp [L'] at hba ⊢; omega⟩ : Fin (L + 1)) =
                ⟨L, Nat.lt_succ_self L⟩ := Fin.ext (by dsimp [L'] at hba ⊢; omega)
            rw [h1, hfL]
        · intro t ht
          dsimp [g]
          by_cases h1 : t + 1 ≤ a.val
          · have h0 : t ≤ a.val := by omega
            simp only [h0, h1, dite_true]
            exact hfa t (by omega)
          · by_cases h0 : t ≤ a.val
            · have hta : t = a.val := by omega
              simp only [h0, h1, dite_true, dite_false]
              have hfa' : (⟨t, by omega⟩ : Fin (L + 1)) = a := Fin.ext hta
              have hbL : b.val < L := by dsimp [L'] at ht; omega
              have hfb' : (⟨b.val + (t + 1 - a.val), by dsimp [L'] at ht; omega⟩ : Fin (L + 1)) =
                  ⟨b.val + 1, by omega⟩ := Fin.ext (by dsimp; omega)
              rw [hfa', hfab, hfb']
              exact hfa b.val hbL
            · simp only [h0, h1, dite_false]
              have hstep := hfa (b.val + (t - a.val)) (by dsimp [L'] at ht; omega)
              have h2 : (⟨b.val + (t + 1 - a.val), by dsimp [L'] at ht; omega⟩ : Fin (L + 1)) =
                  ⟨b.val + (t - a.val) + 1, by dsimp [L'] at ht; omega⟩ := Fin.ext (by dsimp; omega)
              rw [h2]; exact hstep
      rcases (by omega : i.val < j.val ∨ j.val < i.val) with h | h
      · exact shortcut i j h hij
      · exact shortcut j i h hij.symm
  -- Build pattern orienting each step f i -> f (i+1) forward and edge r0 backward (snd -> fst)
  let pattern : Fin k → Bool := fun r =>
    if r = r0 then false
    else if existsFinBool L (fun i =>
      f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ == (P r).fst &&
      f ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ == (P r).snd) then true
    else false
  rcases hshat pattern with ⟨σ, _, hmatch⟩
  -- Each step along f increases σ.inv
  have hstep_lt : ∀ i : Nat, ∀ hi : i < L,
      (σ.inv (f ⟨i, Nat.lt_succ_of_lt hi⟩)).val < (σ.inv (f ⟨i + 1, Nat.succ_lt_succ hi⟩)).val := by
    intro i hi
    rcases hfa i hi with ⟨r, hrne, ⟨hf1, hf2⟩ | ⟨hf1, hf2⟩⟩
    · have hpat : pattern r = true := by
        dsimp [pattern]; simp only [hrne, ite_false]
        have hex : existsFinBool L (fun j =>
            f ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ == (P r).fst &&
            f ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩ == (P r).snd) = true :=
          (existsFinBool_iff _).mpr ⟨⟨i, hi⟩, by simp [hf1, hf2]⟩
        simp [hex]
      have hpos := (hmatch r).mpr hpat
      unfold signVec at hpos; rw [hf1, hf2] at hpos
      by_cases h : σ.inv (f ⟨i, Nat.lt_succ_of_lt hi⟩) < σ.inv (f ⟨i + 1, Nat.succ_lt_succ hi⟩)
      · exact h
      · simp [h] at hpos
    · have hnotfwd : existsFinBool L (fun j =>
          f ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ == (P r).fst &&
          f ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩ == (P r).snd) = false := by
        by_cases h : existsFinBool L (fun j =>
            f ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ == (P r).fst &&
            f ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩ == (P r).snd) = true
        · exfalso
          rcases (existsFinBool_iff _).mp h with ⟨j, hj⟩
          simp only [Bool.and_eq_true, beq_iff_eq] at hj
          have h1 := hfinj (hj.1.trans hf1)
          have h2 := hfinj (hj.2.trans hf2)
          have hv1 := congrArg Fin.val h1
          have hv2 := congrArg Fin.val h2
          dsimp at hv1 hv2; omega
        · cases hb : existsFinBool L (fun j =>
              f ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ == (P r).fst &&
              f ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩ == (P r).snd) <;> simp_all
      have hpat : pattern r = false := by
        dsimp [pattern]; simp [hrne, hnotfwd]
      have hnotpos : signVec σ (P r) ≠ Sign.pos := fun h => by
        have := (hmatch r).mp h; rw [hpat] at this; cases this
      unfold signVec at hnotpos; rw [hf1, hf2] at hnotpos
      by_cases h : σ.inv (f ⟨i + 1, Nat.succ_lt_succ hi⟩) < σ.inv (f ⟨i, Nat.lt_succ_of_lt hi⟩)
      · simp [h] at hnotpos
      · have hne : σ.inv (f ⟨i + 1, Nat.succ_lt_succ hi⟩) ≠ σ.inv (f ⟨i, Nat.lt_succ_of_lt hi⟩) := by
          intro heq; have := hfinj (σ.inv_inj heq); have := congrArg Fin.val this; dsimp at this; omega
        have hnev : (σ.inv (f ⟨i + 1, Nat.succ_lt_succ hi⟩)).val ≠ (σ.inv (f ⟨i, Nat.lt_succ_of_lt hi⟩)).val :=
          fun hv => hne (Fin.ext hv)
        change ¬ ((σ.inv (f ⟨i + 1, Nat.succ_lt_succ hi⟩)).val < (σ.inv (f ⟨i, Nat.lt_succ_of_lt hi⟩)).val) at h
        omega
  -- Hence σ.inv (f 0) < σ.inv (f L) when L > 0 (and L = 0 impossible since fst < snd)
  have hLpos : 0 < L := by
    cases L with
    | zero =>
      have := hf0.symm.trans hfL
      have := congrArg Fin.val this
      have := (P r0).lt; omega
    | succ _ => exact Nat.zero_lt_succ _
  have hchain : ∀ t : Nat, ∀ ht : t ≤ L, t > 0 →
      (σ.inv (f ⟨0, Nat.zero_lt_succ L⟩)).val < (σ.inv (f ⟨t, Nat.lt_succ_of_le ht⟩)).val := by
    intro t
    induction t with
    | zero => intro _ h0; omega
    | succ t ih =>
      intro ht _
      cases t with
      | zero => exact hstep_lt 0 (by omega)
      | succ t' =>
        exact Nat.lt_trans (ih (by omega) (Nat.zero_lt_succ t')) (hstep_lt (t' + 1) (by omega))
  have hlt0L := hchain L (Nat.le_refl L) hLpos
  rw [hf0, hfL] at hlt0L
  -- Yet pattern r0 = false forces signVec σ (P r0) ≠ Sign.pos!
  have hpat0 : pattern r0 = false := by dsimp [pattern]; simp
  have hnotpos0 : signVec σ (P r0) ≠ Sign.pos := fun h => by
    have := (hmatch r0).mp h; rw [hpat0] at this; cases this
  unfold signVec at hnotpos0
  have hlt' : σ.inv (P r0).fst < σ.inv (P r0).snd := hlt0L
  simp [hlt'] at hnotpos0

/-- **Exact Characterization of Shattered Sets of `T_{W(n, m)}`:**
For `1 ≤ m`, `2 * m ≤ n`, distinguished letter `x : Fin n` with `x.val + 1 = n`,
and any family `P : Fin k → Pair n`, `P` is shattered by `T_{W(n, m)}` if and only if
`P` is a forest whose connected component containing `x` satisfies `|C_P(x)| + m ≤ n + 1`. -/
theorem claim_shattered_characterization (n m k : Nat)
    (hm : 1 ≤ m) (h2m : 2 * m ≤ n) (x : Fin n) (hx : x.val + 1 = n)
    (P : Fin k → Pair n) :
    IsShattered (InWindow n m) P ↔
      IsForest P ∧ compSize P x + m ≤ n + 1 := by
  constructor
  · intro hshat
    have hfor : IsForest P := shattered_isForest hshat
    refine ⟨hfor, ?_⟩
    -- Orient every edge in x's component away from x using forest 2-coloring + shortest distance
    rcases forest_two_color P hfor with ⟨col, hcol⟩
    have hdist_ex : ∀ v : Fin n, graphReachSteps P n x v = true →
        ∃ L : Nat, WalkLen P L x v ∧ ∀ L' : Nat, L' < L → ¬ WalkLen P L' x v := fun v hv =>
      exists_min_nat_up (fun L => WalkLen P L x v) ((graphReachSteps_n_iff P x v).mp hv)
    let dist : Fin n → Nat := fun v =>
      if h : graphReachSteps P n x v = true then Classical.choose (hdist_ex v h) else 0
    have hdist_walk : ∀ v : Fin n, (h : graphReachSteps P n x v = true) → WalkLen P (dist v) x v := by
      intro v h; dsimp [dist]; simp only [h, dite_true]; exact (Classical.choose_spec (hdist_ex v h)).1
    have hdist_min : ∀ v : Fin n, (h : graphReachSteps P n x v = true) →
        ∀ L' : Nat, L' < dist v → ¬ WalkLen P L' x v := by
      intro v h; dsimp [dist]; simp only [h, dite_true]; exact (Classical.choose_spec (hdist_ex v h)).2
    have hdist_ne : ∀ r : Fin k, graphReachSteps P n x (P r).fst = true →
        graphReachSteps P n x (P r).snd = true → dist (P r).fst ≠ dist (P r).snd := by
      intro r h1 h2 heq
      have hc1 := walk_color_parity_up hcol (hdist_walk (P r).fst h1)
      have hc2 := walk_color_parity_up hcol (hdist_walk (P r).snd h2)
      rw [heq] at hc1
      exact hcol r (hc1.trans hc2.symm)
    let pattern : Fin k → Bool := fun r => decide (dist (P r).fst < dist (P r).snd)
    rcases hshat pattern with ⟨σ, hσ_win, hmatch⟩
    have hedge_ord : ∀ (r : Fin k) (u v : Fin n),
        graphReachSteps P n x u = true → graphReachSteps P n x v = true →
        (((P r).fst = u ∧ (P r).snd = v) ∨ ((P r).fst = v ∧ (P r).snd = u)) →
        dist u < dist v → (σ.inv u).val < (σ.inv v).val := by
      intro r u v _ _ hp hlt
      have hm' := hmatch r
      rcases hp with ⟨hf, hs⟩ | ⟨hf, hs⟩
      · have ht : pattern r = true := by dsimp [pattern]; rw [hf, hs]; simp [hlt]
        have hpos := hm'.mpr ht
        unfold signVec at hpos; rw [hf, hs] at hpos
        by_cases h : σ.inv u < σ.inv v
        · exact h
        · simp [h] at hpos
      · have hnot : ¬ (dist (P r).fst < dist (P r).snd) := by rw [hf, hs]; omega
        have hfls : pattern r = false := by dsimp [pattern]; simp [hnot]
        rw [hfls] at hm'
        have hnotpos : signVec σ (P r) ≠ Sign.pos := fun h => by
          have := hm'.mp h; cases this
        unfold signVec at hnotpos; rw [hf, hs] at hnotpos
        by_cases h : σ.inv v < σ.inv u
        · simp [h] at hnotpos
        · have hne : σ.inv v ≠ σ.inv u := fun heq => by
            have := σ.inv_inj heq; rw [← hf, ← hs] at this
            have := congrArg Fin.val this; have := (P r).lt; omega
          have hnev : (σ.inv v).val ≠ (σ.inv u).val := fun hv => hne (Fin.ext hv)
          change ¬ ((σ.inv v).val < (σ.inv u).val) at h; omega
    -- Every v ≠ x in C_P(x) satisfies (σ.inv x).val < (σ.inv v).val
    have hx_before : ∀ (L : Nat) (v : Fin n), (hv : graphReachSteps P n x v = true) →
        dist v = L → v ≠ x → (σ.inv x).val < (σ.inv v).val := by
      intro L
      induction L using Nat.strongRecOn with
      | ind L ih =>
        intro v hv hdv hne
        have hw := hdist_walk v hv
        rw [hdv] at hw
        have hw_rev := walkLen_symm hw
        cases hw_rev with
        | nil _ => exact absurd rfl hne
        | @cons L' _ w _ hadj hw_rest =>
          have hwx : WalkLen P L' x w := walkLen_symm hw_rest
          have hreach_w : graphReachSteps P n x w = true :=
            (graphReachSteps_n_iff P x w).mpr ⟨L', hwx⟩
          have hdw_le : dist w ≤ L' := by
            by_cases h : dist w ≤ L'
            · exact h
            · exact absurd hwx (hdist_min w hreach_w L' (by omega))
          rcases hadj with ⟨r, hp⟩
          have hstep : (σ.inv w).val < (σ.inv v).val :=
            hedge_ord r w v hreach_w hv
              (by rcases hp with ⟨a, b⟩ | ⟨a, b⟩; exact Or.inr ⟨a, b⟩; exact Or.inl ⟨a, b⟩)
              (by omega)
          by_cases hwx_eq : w = x
          · rw [hwx_eq] at hstep; exact hstep
          · exact Nat.lt_trans (ih (dist w) (by omega) w hreach_w rfl hwx_eq) hstep
    -- Therefore compSize P x ≤ |{v : (σ.inv x).val ≤ (σ.inv v).val}| = n - (σ.inv x).val
    have hcount_ge : sumFin n (fun v => if (σ.inv x).val ≤ (σ.inv v).val then 1 else 0) +
        (σ.inv x).val = n := by
      have hlt_cnt : ∀ a : Nat, a ≤ n →
          sumFin n (fun j : Fin n => if (σ.inv j).val < a then 1 else 0) = a := by
        intro a
        induction a with
        | zero => intro _; apply sumFin_eq_zero_iff.mpr; intro j; simp
        | succ a ih =>
          intro ha
          let ja := σ.toFun ⟨a, ha⟩
          have hupd := sumFin_update (fun j => if (σ.inv j).val < a then 1 else 0) ja 1
          have hja : (if (σ.inv ja).val < a then (1 : Nat) else 0) = 0 := by
            dsimp [ja]; rw [σ.left_inv]; simp [Nat.lt_irrefl]
          have hcongr : sumFin n (fun j => if (σ.inv j).val < a + 1 then 1 else 0) =
              sumFin n (fun j => if j = ja then 1 else if (σ.inv j).val < a then 1 else 0) := by
            apply sumFin_congr; intro j
            by_cases hj : j = ja
            · subst hj; dsimp [ja]; rw [σ.left_inv]; simp
            · simp only [hj, ite_false]
              have hne : (σ.inv j).val ≠ a := fun hv => hj (by
                have h1 := congrArg σ.toFun (Fin.ext hv : σ.inv j = ⟨a, ha⟩)
                rw [σ.right_inv] at h1; exact h1)
              by_cases hlt' : (σ.inv j).val < a
              · simp [hlt', Nat.lt_trans hlt' (Nat.lt_succ_self a)]
              · have hlt2 : ¬ ((σ.inv j).val < a + 1) := by omega
                simp [hlt', hlt2]
          rw [hcongr]; have := ih (Nat.le_of_lt ha); omega
      have hsplit : sumFin n (fun v => if (σ.inv x).val ≤ (σ.inv v).val then 1 else 0) +
          sumFin n (fun v => if (σ.inv v).val < (σ.inv x).val then 1 else 0) = n := by
        rw [← sumFin_add]
        have hcongr : sumFin n (fun v =>
            (if (σ.inv x).val ≤ (σ.inv v).val then 1 else 0) +
            (if (σ.inv v).val < (σ.inv x).val then 1 else 0)) = sumFin n (fun _ => 1) := by
          apply sumFin_congr; intro v
          by_cases h : (σ.inv x).val ≤ (σ.inv v).val
          · have h2 : ¬ ((σ.inv v).val < (σ.inv x).val) := by omega
            simp [h, h2]
          · have h2 : (σ.inv v).val < (σ.inv x).val := by omega
            simp [h, h2]
        rw [hcongr, sumFin_const, Nat.mul_one]
      have hl := hlt_cnt (σ.inv x).val (Nat.le_of_lt (σ.inv x).isLt)
      omega
    have hcomp_le : compSize P x ≤ sumFin n (fun v => if (σ.inv x).val ≤ (σ.inv v).val then 1 else 0) := by
      unfold compSize
      apply sumFin_le; intro v
      by_cases hv : graphReachSteps P n x v = true
      · simp only [hv, ite_true]
        by_cases hvx : v = x
        · subst hvx; simp
        · have := hx_before (dist v) v hv rfl hvx
          have hle : (σ.inv x).val ≤ (σ.inv v).val := by omega
          simp [hle]
      · simp [hv]
    have hwin := hσ_win x hx
    change compSize P x + m ≤ n + 1
    omega
  · rintro ⟨hfor, hcomp⟩
    intro pattern
    rcases forest_topo_sort P hfor pattern with ⟨rk, hrk_inj, hrk_ord⟩
    let Q : Fin n → Bool := fun v => graphReachSteps P n x v
    let Q' : Fin n → Bool := fun v => !(Q v)
    have hQ := compressed_rank_props Q rk hrk_inj
    have hQ' := compressed_rank_props Q' rk hrk_inj
    let rIn : Fin n → Nat := fun v => sumFin n (fun u => if Q u = true ∧ rk u < rk v then 1 else 0)
    let rOut : Fin n → Nat := fun v => sumFin n (fun u => if Q' u = true ∧ rk u < rk v then 1 else 0)
    let c : Nat := sumFin n (fun u => if Q u = true then 1 else 0)
    let cOut : Nat := sumFin n (fun u => if Q' u = true then 1 else 0)
    have hcomp_c : c + m ≤ n + 1 := hcomp
    have hc_sum : c + cOut = n := by
      dsimp [c, cOut, Q', Q]
      rw [← sumFin_add]
      have hcongr : sumFin n (fun u =>
          (if graphReachSteps P n x u = true then 1 else 0) +
          (if (!graphReachSteps P n x u) = true then 1 else 0)) = sumFin n (fun _ => 1) := by
        apply sumFin_congr; intro u
        cases graphReachSteps P n x u <;> simp
      rw [hcongr, sumFin_const, Nat.mul_one]
    have hQx : Q x = true := graphReachSteps_n_refl P x
    let a : Nat := rIn x
    have ha_lt : a < c := hQ.1 x hQx
    let pLeft : Nat := if m - 1 ≤ a then 0 else m - 1 - a
    have hpLeft_le : pLeft ≤ cOut := by
      dsimp [pLeft]
      by_cases hma : m - 1 ≤ a <;> simp only [hma, ite_true, ite_false] <;> omega
    let rkFin : Fin n → Nat := fun v =>
      if Q v = true then pLeft + rIn v
      else if rOut v < pLeft then rOut v
      else c + rOut v
    have hrkFin_eq : ∀ v : Fin n, rkFin v =
        if Q v = true then pLeft + rIn v
        else if rOut v < pLeft then rOut v
        else c + rOut v := fun _ => rfl
    have hrkFin_inj : Function.Injective rkFin := by
      intro u v huv
      rw [hrkFin_eq, hrkFin_eq] at huv
      by_cases hu : Q u = true <;> by_cases hv : Q v = true
      · simp only [hu, hv, ite_true] at huv
        have heq : rIn u = rIn v := by omega
        rcases Nat.lt_trichotomy (rk u) (rk v) with h1 | h2 | h3
        · exact absurd heq (Nat.ne_of_lt ((hQ.2.1 u v hu hv).mpr h1))
        · exact hrk_inj h2
        · exact absurd heq.symm (Nat.ne_of_lt ((hQ.2.1 v u hv hu).mpr h3))
      · have hltU : rIn u < c := hQ.1 u hu
        simp only [hu, hv, ite_true, Bool.false_eq_true, ite_false] at huv
        by_cases hrv : rOut v < pLeft
        · simp only [hrv, ite_true] at huv; omega
        · simp only [hrv, ite_false] at huv; omega
      · have hltV : rIn v < c := hQ.1 v hv
        simp only [hu, hv, ite_true, Bool.false_eq_true, ite_false] at huv
        by_cases hru : rOut u < pLeft
        · simp only [hru, ite_true] at huv; omega
        · simp only [hru, ite_false] at huv; omega
      · have hQuF : Q u = false := by cases h : Q u <;> simp_all
        have hQvF : Q v = false := by cases h : Q v <;> simp_all
        have hQ'u : Q' u = true := by dsimp [Q']; rw [hQuF]; rfl
        have hQ'v : Q' v = true := by dsimp [Q']; rw [hQvF]; rfl
        simp only [hu, hv, Bool.false_eq_true, ite_false] at huv
        have heq : rOut u = rOut v := by
          by_cases hru : rOut u < pLeft <;> by_cases hrv : rOut v < pLeft
          · simp only [hru, hrv, ite_true] at huv; exact huv
          · simp only [hru, hrv, ite_true, ite_false] at huv; omega
          · simp only [hru, hrv, ite_true, ite_false] at huv; omega
          · simp only [hru, hrv, ite_false] at huv; omega
        rcases Nat.lt_trichotomy (rk u) (rk v) with h1 | h2 | h3
        · exact absurd heq (Nat.ne_of_lt ((hQ'.2.1 u v hQ'u hQ'v).mpr h1))
        · exact hrk_inj h2
        · exact absurd heq.symm (Nat.ne_of_lt ((hQ'.2.1 v u hQ'v hQ'u).mpr h3))
    rcases perm_of_inj_rank rkFin hrkFin_inj with ⟨σ, hσ_ord⟩
    -- Count how many v have rkFin v < rkFin x (= pLeft + a)
    have hpos_x : (σ.inv x).val = pLeft + a := by
      have hlt_cnt : sumFin n (fun v => if (σ.inv v).val < (σ.inv x).val then 1 else 0) = (σ.inv x).val := by
        have hbij : ∀ (t : Nat), t ≤ n →
            sumFin n (fun j : Fin n => if (σ.inv j).val < t then 1 else 0) = t := by
          intro t
          induction t with
          | zero => intro _; apply sumFin_eq_zero_iff.mpr; intro j; simp
          | succ t ih =>
            intro ht
            let jt := σ.toFun ⟨t, ht⟩
            have hupd := sumFin_update (fun j => if (σ.inv j).val < t then 1 else 0) jt 1
            have hjt : (if (σ.inv jt).val < t then (1 : Nat) else 0) = 0 := by
              dsimp [jt]; rw [σ.left_inv]; simp [Nat.lt_irrefl]
            have hcongr : sumFin n (fun j => if (σ.inv j).val < t + 1 then 1 else 0) =
                sumFin n (fun j => if j = jt then 1 else if (σ.inv j).val < t then 1 else 0) := by
              apply sumFin_congr; intro j
              by_cases hj : j = jt
              · subst hj; dsimp [jt]; rw [σ.left_inv]; simp
              · simp only [hj, ite_false]
                have hne : (σ.inv j).val ≠ t := fun hv => hj (by
                  have h1 := congrArg σ.toFun (Fin.ext hv : σ.inv j = ⟨t, ht⟩)
                  rw [σ.right_inv] at h1; exact h1)
                by_cases hlt' : (σ.inv j).val < t
                · simp [hlt', Nat.lt_trans hlt' (Nat.lt_succ_self t)]
                · have hlt2 : ¬ ((σ.inv j).val < t + 1) := by omega
                  simp [hlt', hlt2]
            rw [hcongr]; have := ih (Nat.le_of_lt ht); omega
        exact hbij (σ.inv x).val (Nat.le_of_lt (σ.inv x).isLt)
      have hrk_cnt : sumFin n (fun v => if rkFin v < rkFin x then 1 else 0) = pLeft + a := by
        have hrx : rkFin x = pLeft + a := by rw [hrkFin_eq]; simp [hQx, a]
        have hsplit : sumFin n (fun v => if rkFin v < rkFin x then 1 else 0) =
            sumFin n (fun v => if Q v = true ∧ rIn v < a then 1 else 0) +
            sumFin n (fun v => if Q' v = true ∧ rOut v < pLeft then 1 else 0) := by
          rw [← sumFin_add]
          apply sumFin_congr; intro v
          rw [hrx, hrkFin_eq]
          by_cases hQv : Q v = true
          · have hQ'vF : Q' v = false := by dsimp [Q']; rw [hQv]; rfl
            simp only [hQv, hQ'vF, ite_true, true_and, Bool.false_eq_true, false_and, ite_false, Nat.add_zero]
            by_cases h1 : pLeft + rIn v < pLeft + a
            · have h2 : rIn v < a := by omega
              simp only [h1, h2, ite_true]
            · have h2 : ¬ (rIn v < a) := by omega
              simp only [h1, h2, ite_false]
          · have hQvF : Q v = false := by cases h : Q v <;> simp_all
            have hQ'vT : Q' v = true := by dsimp [Q']; rw [hQvF]; rfl
            simp only [hQv, hQ'vT, Bool.false_eq_true, ite_false, true_and, false_and, Nat.zero_add]
            by_cases hro : rOut v < pLeft
            · have hlt' : rOut v < pLeft + a := by omega
              simp only [hro, hlt', ite_true]
            · have hnot : ¬ (c + rOut v < pLeft + a) := by omega
              simp only [hro, hnot, ite_false]
        rw [hsplit, hQ.2.2 a (Nat.le_of_lt ha_lt), hQ'.2.2 pLeft hpLeft_le]
        omega
      rw [← hlt_cnt, ← hrk_cnt]
      apply sumFin_congr; intro v
      have hiff := hσ_ord v x
      by_cases h : (σ.inv v).val < (σ.inv x).val
      · have h' : rkFin v < rkFin x := hiff.mp h
        simp [h, h']
      · have h' : ¬ (rkFin v < rkFin x) := fun hr => h (hiff.mpr hr)
        simp [h, h']
    refine ⟨σ, ?_, ?_⟩
    · intro y hy
      have hyx : y = x := Fin.ext (by omega)
      subst hyx
      rw [hpos_x]
      dsimp [pLeft]
      by_cases hma : m - 1 ≤ a <;> simp only [hma, ite_true, ite_false] <;> omega
    · intro r
      unfold signVec
      have hsameQ : Q (P r).fst = Q (P r).snd := by
        have hstep : GraphAdjP P (P r).fst (P r).snd := ⟨r, Or.inl ⟨rfl, rfl⟩⟩
        have hstep' : GraphAdjP P (P r).snd (P r).fst := ⟨r, Or.inr ⟨rfl, rfl⟩⟩
        have h1 : Q (P r).fst = true → Q (P r).snd = true := fun h =>
          graphReachSteps_n_trans P h ((graphReachSteps_n_iff P _ _).mpr ⟨1, WalkLen.cons hstep (WalkLen.nil _)⟩)
        have h2 : Q (P r).snd = true → Q (P r).fst = true := fun h =>
          graphReachSteps_n_trans P h ((graphReachSteps_n_iff P _ _).mpr ⟨1, WalkLen.cons hstep' (WalkLen.nil _)⟩)
        cases hb1 : Q (P r).fst <;> cases hb2 : Q (P r).snd <;> simp_all
      have hord_fin : rkFin (P r).fst < rkFin (P r).snd ↔ rk (P r).fst < rk (P r).snd := by
        rw [hrkFin_eq, hrkFin_eq, hsameQ]
        by_cases hq : Q (P r).snd = true
        · have hq1 : Q (P r).fst = true := by rw [hsameQ]; exact hq
          simp only [hq, ite_true]
          have hord_in : rIn (P r).fst < rIn (P r).snd ↔ rk (P r).fst < rk (P r).snd :=
            hQ.2.1 (P r).fst (P r).snd hq1 hq
          rw [← hord_in]
          constructor <;> intro h' <;> omega
        · have hq2F : Q (P r).snd = false := by cases h : Q (P r).snd <;> simp_all
          have hq1F : Q (P r).fst = false := by rw [hsameQ]; exact hq2F
          have hq1 : Q' (P r).fst = true := by dsimp [Q']; rw [hq1F]; rfl
          have hq2 : Q' (P r).snd = true := by dsimp [Q']; rw [hq2F]; rfl
          simp only [hq, Bool.false_eq_true, ite_false]
          have hord_out : rOut (P r).fst < rOut (P r).snd ↔ rk (P r).fst < rk (P r).snd :=
            hQ'.2.1 (P r).fst (P r).snd hq1 hq2
          rw [← hord_out]
          by_cases h1 : rOut (P r).fst < pLeft <;> by_cases h2 : rOut (P r).snd < pLeft
          · simp only [h1, h2, ite_true]
          · simp only [h1, h2, ite_true, ite_false]; constructor <;> intro _ <;> omega
          · simp only [h1, h2, ite_true, ite_false]; constructor <;> intro _ <;> omega
          · simp only [h1, h2, ite_false]; constructor <;> intro _ <;> omega
      by_cases h : σ.inv (P r).fst < σ.inv (P r).snd
      · simp only [h, ite_true]
        have h1 := (hrk_ord r).mp (hord_fin.mp ((hσ_ord _ _).mp h))
        exact ⟨fun _ => h1, fun _ => trivial⟩
      · simp only [h, ite_false]
        have hnot : ¬ (pattern r = true) := fun hp =>
          h ((hσ_ord _ _).mpr (hord_fin.mpr ((hrk_ord r).mpr hp)))
        constructor
        · intro hc; cases hc
        · intro hp; exact absurd hp hnot

/-- **VC Dimension for `m = 1` (`W(n, 1) = S_n`):**
For `2 ≤ n` and `d + 1 = n`, the VC dimension of `T_{W(n, 1)}` is exactly `n - 1`. -/
theorem claim_vc_m1 (n d : Nat) (hn : 2 ≤ n) (hd : d + 1 = n) :
    (∃ P : Fin d → Pair n, Function.Injective P ∧ IsShattered (InWindow n 1) P) ∧
    (∀ P : Fin (d + 1) → Pair n, Function.Injective P → ¬ IsShattered (InWindow n 1) P) := by
  constructor
  · -- Path (0, 1), (1, 2), ..., (d - 1, d) is a forest and compSize ≤ n = n - 1 + 1
    let P : Fin d → Pair n := fun r =>
      ⟨⟨r.val, by have := r.isLt; omega⟩, ⟨r.val + 1, by have := r.isLt; omega⟩, Nat.lt_succ_self r.val⟩
    have hPinj : Function.Injective P := fun r1 r2 hr =>
      Fin.ext (by simpa [P] using congrArg (fun p : Pair n => p.fst.val) hr)
    refine ⟨P, hPinj, (claim_shattered_characterization n 1 d (Nat.le_refl 1) (by omega) ⟨n - 1, by omega⟩ (by dsimp; omega) P).mpr ?_⟩
    refine ⟨?_, ?_⟩
    · -- Path has no avoiding path from r to r + 1: vertices ≤ r cannot reach > r without edge r
      intro r hpath
      have hstay : ∀ {u v : Fin n}, GraphPathAvoid P r u v → u.val ≤ r.val → v.val ≤ r.val := by
        intro u v hp
        induction hp with
        | refl _ => exact id
        | step s hs hadj _ ih =>
          intro hu
          apply ih
          have hne : s.val ≠ r.val := fun hv => hs (Fin.ext hv)
          dsimp [P] at hadj
          rcases hadj with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · have h1v := congrArg Fin.val h1; have h2v := congrArg Fin.val h2; dsimp at h1v h2v; omega
          · have h1v := congrArg Fin.val h1; have h2v := congrArg Fin.val h2; dsimp at h1v h2v; omega
      have hbad := hstay hpath (Nat.le_refl r.val)
      dsimp [P] at hbad; omega
    · have hle := sumFin_le_of_indicator (fun v : Fin n => graphReachSteps P n ⟨n - 1, by omega⟩ v)
      unfold compSize; omega
  · -- Any d + 1 = n edges on n vertices cannot be a forest (by component count!)
    intro P hPinj hshat
    have hfor : IsForest P :=
      ((claim_shattered_characterization n 1 (d + 1) (Nat.le_refl 1) (by omega) ⟨n - 1, by omega⟩ (by dsimp; omega) P).mp hshat).1
    -- Every forest on n vertices with k edges has at most n - 1 edges: prove via induction on k!
    -- Specifically, adding each forest edge strictly decreases the number of connected components.
    have forest_edges_lt_n : ∀ {k : Nat} (Q : Fin k → Pair n), IsForest Q → k < n := by
      -- Count components via minimum vertex in each component
      let isRep : ∀ {k : Nat}, (Fin k → Pair n) → Fin n → Bool := fun Q v =>
        !(existsFinBool n (fun u => decide (u.val < v.val) && graphReachSteps Q n u v))
      let nComp : ∀ {k : Nat}, (Fin k → Pair n) → Nat := fun Q =>
        sumFin n (fun v => if isRep Q v = true then 1 else 0)
      have hcomp_eq : ∀ {k : Nat} (Q : Fin k → Pair n), IsForest Q → nComp Q + k = n := by
        intro k
        induction k with
        | zero =>
          intro Q _
          dsimp [nComp, isRep]
          have hall : ∀ v : Fin n,
              existsFinBool n (fun u => decide (u.val < v.val) && graphReachSteps Q n u v) = false := by
            intro v
            by_cases h : existsFinBool n (fun u => decide (u.val < v.val) && graphReachSteps Q n u v) = true
            · exfalso
              rcases (existsFinBool_iff _).mp h with ⟨u, hu⟩
              simp only [Bool.and_eq_true, decide_eq_true_eq] at hu
              rcases (graphReachSteps_n_iff Q u v).mp hu.2 with ⟨L, hw⟩
              cases hw with
              | nil _ => exact Nat.lt_irrefl _ hu.1
              | cons hadj _ => rcases hadj with ⟨r, _⟩; exact Fin.elim0 r
            · cases hb : existsFinBool n (fun u => decide (u.val < v.val) && graphReachSteps Q n u v) <;> simp_all
          have hcongr : sumFin n (fun v =>
              if (!(existsFinBool n (fun u => decide (u.val < v.val) && graphReachSteps Q n u v))) = true
              then 1 else 0) = sumFin n (fun _ => 1) := by
            apply sumFin_congr; intro v; rw [hall v]; rfl
          rw [hcongr, sumFin_const, Nat.mul_one]
        | succ k ih =>
          intro Q hQf
          have hprev := ih (initEdges Q) (isForest_init hQf)
          let last : Fin (k + 1) := ⟨k, Nat.lt_succ_self k⟩
          let u0 := (Q last).fst
          let v0 := (Q last).snd
          -- Find minimum vertex in component of u0 and component of v0 in initEdges Q
          have hex_min : ∀ a : Fin n, ∃ m : Fin n, graphReachSteps (initEdges Q) n a m = true ∧
              isRep (initEdges Q) m = true := by
            intro a
            have hex : ∃ t : Nat, ∃ m : Fin n, m.val = t ∧ graphReachSteps (initEdges Q) n a m = true :=
              ⟨a.val, a, rfl, graphReachSteps_n_refl _ a⟩
            rcases exists_min_nat_up
              (fun t => ∃ m : Fin n, m.val = t ∧ graphReachSteps (initEdges Q) n a m = true) hex
              with ⟨t, ⟨m, hmt, hrm⟩, hmin⟩
            refine ⟨m, hrm, ?_⟩
            dsimp [isRep]
            by_cases h : existsFinBool n (fun u => decide (u.val < m.val) && graphReachSteps (initEdges Q) n u m) = true
            · exfalso
              rcases (existsFinBool_iff _).mp h with ⟨u, hu⟩
              simp only [Bool.and_eq_true, decide_eq_true_eq] at hu
              have hra := graphReachSteps_n_trans (initEdges Q) hrm (graphReachSteps_n_symm _ hu.2)
              exact hmin u.val (by omega) ⟨u, rfl, hra⟩
            · cases hb : existsFinBool n (fun u => decide (u.val < m.val) && graphReachSteps (initEdges Q) n u m) <;> simp_all
          rcases hex_min u0 with ⟨mu, hru, hrepu⟩
          rcases hex_min v0 with ⟨mv, hrv, hrepv⟩
          have hdisj : graphReachSteps (initEdges Q) n u0 v0 = false := by
            by_cases h : graphReachSteps (initEdges Q) n u0 v0 = true
            · exfalso
              rcases (graphReachSteps_n_iff (initEdges Q) u0 v0).mp h with ⟨L, hw⟩
              exact hQf last (walk_init_to_avoid_last hw)
            · cases hb : graphReachSteps (initEdges Q) n u0 v0 <;> simp_all
          have hne_m : mu ≠ mv := by
            intro heq; subst heq
            have := graphReachSteps_n_trans (initEdges Q) hru (graphReachSteps_n_symm _ hrv)
            rw [hdisj] at this; cases this
          -- Pick the larger of mu, mv; it is the UNIQUE vertex that stops being a rep in Q!
          let hi := if mu.val < mv.val then mv else mu
          let lo := if mu.val < mv.val then mu else mv
          have hlo_lt_hi : lo.val < hi.val := by
            have hnev : mu.val ≠ mv.val := fun hv => hne_m (Fin.ext hv)
            dsimp [lo, hi]; by_cases h : mu.val < mv.val <;> simp [h] <;> omega
          have hrep_hi_old : isRep (initEdges Q) hi = true := by
            dsimp [hi]; by_cases h : mu.val < mv.val <;> simp [h, hrepu, hrepv]
          -- Reachability in Q vs initEdges Q
          have hreach_mono : ∀ a b : Fin n, graphReachSteps (initEdges Q) n a b = true →
              graphReachSteps Q n a b = true := by
            intro a b h
            rcases (graphReachSteps_n_iff (initEdges Q) a b).mp h with ⟨L, hw⟩
            have liftW : ∀ {L : Nat} {a b : Fin n}, WalkLen (initEdges Q) L a b → WalkLen Q L a b := by
              intro L a b hw; induction hw with
              | nil u => exact WalkLen.nil u
              | cons hadj _ ih =>
                rcases hadj with ⟨r, hr⟩
                exact WalkLen.cons ⟨⟨r.val, Nat.lt_trans r.isLt (Nat.lt_succ_self k)⟩, hr⟩ ih
            exact (graphReachSteps_n_iff Q a b).mpr ⟨L, liftW hw⟩
          have hreach_Q_iff : ∀ a b : Fin n, graphReachSteps Q n a b = true ↔
              graphReachSteps (initEdges Q) n a b = true ∨
              (graphReachSteps (initEdges Q) n a u0 = true ∧ graphReachSteps (initEdges Q) n v0 b = true) ∨
              (graphReachSteps (initEdges Q) n a v0 = true ∧ graphReachSteps (initEdges Q) n u0 b = true) := by
            intro a b
            constructor
            · intro h
              rcases (graphReachSteps_n_iff Q a b).mp h with ⟨L, hw⟩
              clear h
              induction hw with
              | nil u => left; exact graphReachSteps_n_refl _ u
              | @cons L' u w v hadj _ ih =>
                rcases hadj with ⟨r, hr⟩
                by_cases hrl : r.val < k
                · have hstep0 : graphReachSteps (initEdges Q) n u w = true :=
                    (graphReachSteps_n_iff _ _ _).mpr ⟨1, WalkLen.cons ⟨⟨r.val, hrl⟩, hr⟩ (WalkLen.nil _)⟩
                  rcases ih with h1 | ⟨h1, h2⟩ | ⟨h1, h2⟩
                  · left; exact graphReachSteps_n_trans _ hstep0 h1
                  · right; left; exact ⟨graphReachSteps_n_trans _ hstep0 h1, h2⟩
                  · right; right; exact ⟨graphReachSteps_n_trans _ hstep0 h1, h2⟩
                · have hreq : r = last := Fin.ext (by have := r.isLt; dsimp [last]; omega)
                  subst hreq
                  have h1u : (Q last).fst = u0 := rfl
                  have h2v : (Q last).snd = v0 := rfl
                  rw [h1u, h2v] at hr
                  rcases hr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                  · rcases ih with h1 | ⟨h1, h2⟩ | ⟨h1, h2⟩
                    · right; left; exact ⟨graphReachSteps_n_refl _ _, h1⟩
                    · right; left; exact ⟨graphReachSteps_n_refl _ _, h2⟩
                    · left; exact h2
                  · rcases ih with h1 | ⟨h1, h2⟩ | ⟨h1, h2⟩
                    · right; right; exact ⟨graphReachSteps_n_refl _ _, h1⟩
                    · left; exact h2
                    · right; right; exact ⟨graphReachSteps_n_refl _ _, h2⟩
            · rintro (h1 | ⟨h1, h2⟩ | ⟨h1, h2⟩)
              · exact hreach_mono a b h1
              · have hedge : graphReachSteps Q n u0 v0 = true :=
                  (graphReachSteps_n_iff Q u0 v0).mpr ⟨1, WalkLen.cons ⟨last, Or.inl ⟨rfl, rfl⟩⟩ (WalkLen.nil _)⟩
                exact graphReachSteps_n_trans Q (graphReachSteps_n_trans Q (hreach_mono _ _ h1) hedge) (hreach_mono _ _ h2)
              · have hedge : graphReachSteps Q n v0 u0 = true :=
                  (graphReachSteps_n_iff Q v0 u0).mpr ⟨1, WalkLen.cons ⟨last, Or.inr ⟨rfl, rfl⟩⟩ (WalkLen.nil _)⟩
                exact graphReachSteps_n_trans Q (graphReachSteps_n_trans Q (hreach_mono _ _ h1) hedge) (hreach_mono _ _ h2)
          have hlo_hi : graphReachSteps Q n lo hi = true := by
            apply (hreach_Q_iff lo hi).mpr
            dsimp [lo, hi]
            by_cases h : mu.val < mv.val
            · simp only [h, ite_true]; right; left
              exact ⟨graphReachSteps_n_symm _ hru, hrv⟩
            · simp only [h, ite_false]; right; right
              exact ⟨graphReachSteps_n_symm _ hrv, hru⟩
          have hrep_hi_new : isRep Q hi = false := by
            dsimp [isRep]
            have hex : existsFinBool n (fun u => decide (u.val < hi.val) && graphReachSteps Q n u hi) = true :=
              (existsFinBool_iff _).mpr ⟨lo, by simp [hlo_lt_hi, hlo_hi]⟩
            rw [hex]; rfl
          have hrep_other : ∀ w : Fin n, w ≠ hi → isRep Q w = isRep (initEdges Q) w := by
            intro w hwhi
            have hiff_ex : (∃ u : Fin n, u.val < w.val ∧ graphReachSteps Q n u w = true) ↔
                (∃ u : Fin n, u.val < w.val ∧ graphReachSteps (initEdges Q) n u w = true) := by
              constructor
              · rintro ⟨u, huw, hruw⟩
                rcases (hreach_Q_iff u w).mp hruw with h1 | ⟨hu0, hv0w⟩ | ⟨hv0, hu0w⟩
                · exact ⟨u, huw, h1⟩
                · -- w is in v0's component (min mv), u is in u0's component (min mu)
                  have hmu_le : mu.val ≤ u.val := by
                    by_cases h : mu.val ≤ u.val
                    · exact h
                    · exfalso
                      have hrum := graphReachSteps_n_trans (initEdges Q) hu0 hru
                      have hbad : existsFinBool n (fun z => decide (z.val < mu.val) &&
                          graphReachSteps (initEdges Q) n z mu) = true :=
                        (existsFinBool_iff _).mpr ⟨u, by simp [show u.val < mu.val by omega, hrum]⟩
                      dsimp [isRep] at hrepu; rw [hbad] at hrepu; cases hrepu
                  have hmv_w : graphReachSteps (initEdges Q) n mv w = true :=
                    graphReachSteps_n_trans (initEdges Q) (graphReachSteps_n_symm _ hrv) hv0w
                  by_cases hmv_lt : mv.val < w.val
                  · exact ⟨mv, hmv_lt, hmv_w⟩
                  · -- mv.val ≥ w.val; since w in mv's component, w.val ≥ mv.val, so w = mv
                    have hw_ge : mv.val ≤ w.val := by
                      by_cases h : mv.val ≤ w.val
                      · exact h
                      · exfalso
                        have hbad : existsFinBool n (fun z => decide (z.val < mv.val) &&
                            graphReachSteps (initEdges Q) n z mv) = true :=
                          (existsFinBool_iff _).mpr ⟨w, by simp [show w.val < mv.val by omega,
                            graphReachSteps_n_symm _ hmv_w]⟩
                        dsimp [isRep] at hrepv; rw [hbad] at hrepv; cases hrepv
                    have hwmv : w = mv := Fin.ext (by omega)
                    have hmu_lt_mv : mu.val < mv.val := by omega
                    have hhi_mv : hi = mv := by dsimp [hi]; simp [hmu_lt_mv]
                    exact absurd (hwmv.trans hhi_mv.symm) hwhi
                · -- symmetric: w in u0's component (min mu), u in v0's component (min mv)
                  have hmv_le : mv.val ≤ u.val := by
                    by_cases h : mv.val ≤ u.val
                    · exact h
                    · exfalso
                      have hrvm := graphReachSteps_n_trans (initEdges Q) hv0 hrv
                      have hbad : existsFinBool n (fun z => decide (z.val < mv.val) &&
                          graphReachSteps (initEdges Q) n z mv) = true :=
                        (existsFinBool_iff _).mpr ⟨u, by simp [show u.val < mv.val by omega, hrvm]⟩
                      dsimp [isRep] at hrepv; rw [hbad] at hrepv; cases hrepv
                  have hmu_w : graphReachSteps (initEdges Q) n mu w = true :=
                    graphReachSteps_n_trans (initEdges Q) (graphReachSteps_n_symm _ hru) hu0w
                  by_cases hmu_lt : mu.val < w.val
                  · exact ⟨mu, hmu_lt, hmu_w⟩
                  · have hw_ge : mu.val ≤ w.val := by
                      by_cases h : mu.val ≤ w.val
                      · exact h
                      · exfalso
                        have hbad : existsFinBool n (fun z => decide (z.val < mu.val) &&
                            graphReachSteps (initEdges Q) n z mu) = true :=
                          (existsFinBool_iff _).mpr ⟨w, by simp [show w.val < mu.val by omega,
                            graphReachSteps_n_symm _ hmu_w]⟩
                        dsimp [isRep] at hrepu; rw [hbad] at hrepu; cases hrepu
                    have hwmu : w = mu := Fin.ext (by omega)
                    have hmv_lt_mu : mv.val < mu.val := by omega
                    have hhi_mu : hi = mu := by
                      dsimp [hi]
                      by_cases hlt' : mu.val < mv.val
                      · omega
                      · simp only [hlt', ite_false]
                    exact absurd (hwmu.trans hhi_mu.symm) hwhi
              · rintro ⟨u, huw, hruw⟩
                exact ⟨u, huw, hreach_mono u w hruw⟩
            dsimp [isRep]
            have hbool_eq : existsFinBool n (fun u => decide (u.val < w.val) && graphReachSteps Q n u w) =
                existsFinBool n (fun u => decide (u.val < w.val) && graphReachSteps (initEdges Q) n u w) := by
              have hl : existsFinBool n (fun u => decide (u.val < w.val) && graphReachSteps Q n u w) = true ↔
                  existsFinBool n (fun u => decide (u.val < w.val) && graphReachSteps (initEdges Q) n u w) = true := by
                rw [existsFinBool_iff, existsFinBool_iff]
                simp only [Bool.and_eq_true, decide_eq_true_eq]
                exact hiff_ex
              cases b1 : existsFinBool n (fun u => decide (u.val < w.val) && graphReachSteps Q n u w) <;>
                cases b2 : existsFinBool n (fun u => decide (u.val < w.val) && graphReachSteps (initEdges Q) n u w) <;>
                simp_all
            rw [hbool_eq]
          have hupd := sumFin_update (fun v => if isRep (initEdges Q) v = true then 1 else 0) hi 0
          have hcongr : sumFin n (fun v => if v = hi then 0 else if isRep (initEdges Q) v = true then 1 else 0) =
              nComp Q := by
            dsimp [nComp]
            apply sumFin_congr; intro v
            by_cases hv : v = hi
            · subst hv; simp [hrep_hi_new]
            · simp [hv, hrep_other v hv]
          rw [hcongr] at hupd
          simp only [hrep_hi_old, ite_true, Nat.add_zero] at hupd
          change nComp Q + 1 = nComp (initEdges Q) at hupd
          omega
      intro k Q hQf
      have hce := hcomp_eq Q hQf
      have hrep0 : isRep Q ⟨0, by omega⟩ = true := by
        dsimp [isRep]
        have hz : existsFinBool n (fun u => decide (u.val < 0) && graphReachSteps Q n u ⟨0, by omega⟩) = false := by
          by_cases h : existsFinBool n (fun u => decide (u.val < 0) && graphReachSteps Q n u ⟨0, by omega⟩) = true
          · exfalso; rcases (existsFinBool_iff _).mp h with ⟨u, hu⟩
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hu; omega
          · cases hb : existsFinBool n (fun u => decide (u.val < 0) && graphReachSteps Q n u ⟨0, by omega⟩) <;> simp_all
        rw [hz]; rfl
      have hge1 : 1 ≤ nComp Q := by
        dsimp [nComp]
        have hsing := sumFin_single (⟨0, by omega⟩ : Fin n) 1
        have hle := sumFin_le (f := fun v => if v = ⟨0, by omega⟩ then 1 else 0)
          (g := fun v => if isRep Q v = true then 1 else 0) (fun v => by
            by_cases h : v = ⟨0, by omega⟩
            · subst h; simp [hrep0]
            · simp [h])
        omega
      omega
    have := forest_edges_lt_n P hfor
    omega

/-- **Failure of the Matroid Augmentation Axiom on the Shattered Complex:**
For every `3 ≤ m` and `2 * m ≤ n`, with `a = n - m` and `b = a + 1`, there exist shattered
injective families `A : Fin a → Pair n` and `B : Fin b → Pair n` such that appending any pair
of `B` outside `A` to `A` yields a family that is not shattered by `T_{W(n, m)}`. -/
theorem claim_shattered_not_matroid (n m a b : Nat)
    (hm : 3 ≤ m) (h2m : 2 * m ≤ n) (ha : a + m = n) (hb : b = a + 1) :
    ∃ (A : Fin a → Pair n) (B : Fin b → Pair n),
      Function.Injective A ∧ Function.Injective B ∧
      IsShattered (InWindow n m) A ∧ IsShattered (InWindow n m) B ∧
      ∀ j : Fin b, (∀ i : Fin a, B j ≠ A i) →
        ¬ IsShattered (InWindow n m) (appendPair A (B j)) := by
  let x : Fin n := ⟨n - 1, by omega⟩
  -- A: star from x = n - 1 to 0, ..., a - 1 (a = n - m edges, component of x has size a + 1 = n - m + 1)
  let A : Fin a → Pair n := fun i =>
    ⟨⟨i.val, by have := i.isLt; omega⟩, x, by have := i.isLt; dsimp [x]; omega⟩
  -- B: path (0, 1), ..., (a - 2, a - 1) [a - 1 edges], plus (0, a) and (0, a + 1) [total a + 1 = b edges]
  let B : Fin b → Pair n := fun j =>
    if h1 : j.val + 1 < a then
      ⟨⟨j.val, by omega⟩, ⟨j.val + 1, by omega⟩, Nat.lt_succ_self j.val⟩
    else if h2 : j.val + 1 = a then
      ⟨⟨0, by omega⟩, ⟨a, by omega⟩, by dsimp; omega⟩
    else
      ⟨⟨0, by omega⟩, ⟨a + 1, by omega⟩, by dsimp; omega⟩
  have hB_lt : ∀ (j : Fin b) (h : j.val + 1 < a),
      B j = ⟨⟨j.val, by omega⟩, ⟨j.val + 1, by omega⟩, Nat.lt_succ_self j.val⟩ :=
    fun j h => by dsimp [B]; simp only [h, dite_true]
  have hB_eq : ∀ (j : Fin b) (h1 : ¬ (j.val + 1 < a)) (h2 : j.val + 1 = a),
      B j = ⟨⟨0, by omega⟩, ⟨a, by omega⟩, by dsimp; omega⟩ :=
    fun j h1 h2 => by dsimp [B]; simp only [h1, dite_false]; simp only [h2, dite_true]
  have hB_gt : ∀ (j : Fin b) (h1 : ¬ (j.val + 1 < a)) (h2 : ¬ (j.val + 1 = a)),
      B j = ⟨⟨0, by omega⟩, ⟨a + 1, by omega⟩, by dsimp; omega⟩ :=
    fun j h1 h2 => by dsimp [B]; simp only [h1, dite_false]; simp only [h2, dite_false]
  have hAinj : Function.Injective A := fun i1 i2 h =>
    Fin.ext (by simpa [A] using congrArg (fun p : Pair n => p.fst.val) h)
  have hBinj : Function.Injective B := by
    intro j1 j2 h
    have hsnd := congrArg (fun p : Pair n => p.snd.val) h
    by_cases h11 : j1.val + 1 < a <;> by_cases h21 : j2.val + 1 < a
    · rw [hB_lt j1 h11, hB_lt j2 h21] at hsnd; dsimp at hsnd; exact Fin.ext (by omega)
    · by_cases h22 : j2.val + 1 = a
      · rw [hB_lt j1 h11, hB_eq j2 h21 h22] at hsnd; dsimp at hsnd; omega
      · rw [hB_lt j1 h11, hB_gt j2 h21 h22] at hsnd; dsimp at hsnd; omega
    · by_cases h12 : j1.val + 1 = a
      · rw [hB_eq j1 h11 h12, hB_lt j2 h21] at hsnd; dsimp at hsnd; omega
      · rw [hB_gt j1 h11 h12, hB_lt j2 h21] at hsnd; dsimp at hsnd; omega
    · by_cases h12 : j1.val + 1 = a <;> by_cases h22 : j2.val + 1 = a
      · exact Fin.ext (by omega)
      · rw [hB_eq j1 h11 h12, hB_gt j2 h21 h22] at hsnd; dsimp at hsnd; omega
      · rw [hB_gt j1 h11 h12, hB_eq j2 h21 h22] at hsnd; dsimp at hsnd; omega
      · have := j1.isLt; have := j2.isLt; exact Fin.ext (by omega)
  -- A is shattered (forest + compSize P x = a + 1)
  have hAshat : IsShattered (InWindow n m) A := by
    apply (claim_shattered_characterization n m a (by omega) h2m x (by dsimp [x]; omega) A).mpr
    refine ⟨?_, ?_⟩
    · intro r hpath
      have hiso : ∀ {u v : Fin n}, GraphPathAvoid A r u v → u = (A r).fst → v = (A r).fst := by
        intro u v hp
        induction hp with
        | refl _ => exact id
        | step s hs hadj _ ih =>
          intro hu
          exfalso
          have hne : s.val ≠ r.val := fun hv => hs (Fin.ext hv)
          dsimp [A] at hadj hu
          rcases hadj with ⟨h1, _⟩ | ⟨_, h2⟩
          · have := congrArg Fin.val (h1.trans hu); dsimp at this; exact hne this
          · have := congrArg Fin.val (h2.trans hu); dsimp [x] at this; have := r.isLt; omega
      have hbad := hiso hpath rfl
      have := congrArg Fin.val hbad; dsimp [A, x] at this; have := r.isLt; omega
    · -- Only vertices with val < a or val = n - 1 are reachable from x in A
      have hreach_sub : ∀ v : Fin n, graphReachSteps A n x v = true → v.val < a ∨ v = x := by
        intro v hv
        rcases (graphReachSteps_n_iff A x v).mp hv with ⟨L, hw⟩
        have hinv : ∀ {L : Nat} {u v : Fin n}, WalkLen A L u v → (u.val < a ∨ u = x) → (v.val < a ∨ v = x) := by
          intro L u v hw
          induction hw with
          | nil _ => exact id
          | cons hadj _ ih =>
            intro _
            apply ih
            rcases hadj with ⟨r, ⟨_, h2⟩ | ⟨h1, _⟩⟩
            · right; exact h2.symm
            · left; rw [← h1]; exact r.isLt
        exact hinv hw (Or.inr rfl)
      have hle : compSize A x ≤ a + 1 := by
        unfold compSize
        have h1 : sumFin n (fun v => if graphReachSteps A n x v = true then 1 else 0) ≤
            sumFin n (fun v => if v.val < a ∨ v = x then 1 else 0) := by
          apply sumFin_le; intro v
          by_cases h : graphReachSteps A n x v = true
          · simp [h, hreach_sub v h]
          · simp [h]
        have h2 : sumFin n (fun v => if v.val < a ∨ v = x then 1 else 0) = a + 1 := by
          have hupd := sumFin_update (fun v : Fin n => if v.val < a then 1 else 0) x 1
          have hx0 : (if x.val < a then (1 : Nat) else 0) = 0 := by dsimp [x]; simp [show ¬ (n - 1 < a) by omega]
          have hcongr : sumFin n (fun v => if v.val < a ∨ v = x then 1 else 0) =
              sumFin n (fun v => if v = x then 1 else if v.val < a then 1 else 0) := by
            apply sumFin_congr; intro v
            by_cases hv : v = x
            · subst hv; simp
            · simp [hv]
          have hcnt : ∀ t : Nat, t ≤ n → sumFin n (fun v : Fin n => if v.val < t then 1 else 0) = t := by
            intro t
            induction t with
            | zero => intro _; apply sumFin_eq_zero_iff.mpr; intro v; simp
            | succ t ih =>
              intro ht
              have hu := sumFin_update (fun v : Fin n => if v.val < t then 1 else 0) ⟨t, ht⟩ 1
              have hc : sumFin n (fun v : Fin n => if v.val < t + 1 then 1 else 0) =
                  sumFin n (fun v : Fin n => if v = ⟨t, ht⟩ then 1 else if v.val < t then 1 else 0) := by
                apply sumFin_congr; intro v
                by_cases hv : v = ⟨t, ht⟩
                · subst hv; simp
                · simp only [hv, ite_false]
                  have hne : v.val ≠ t := fun h => hv (Fin.ext h)
                  by_cases hlt' : v.val < t
                  · simp [hlt', Nat.lt_trans hlt' (Nat.lt_succ_self t)]
                  · have hlt2 : ¬ (v.val < t + 1) := by omega
                    simp [hlt', hlt2]
              rw [hc]; simp only [Nat.lt_irrefl, ite_false, Nat.add_zero] at hu
              have := ih (Nat.le_of_lt ht); omega
          rw [hcongr]
          have := hcnt a (by omega)
          omega
        omega
      change compSize A x + m ≤ n + 1
      omega
  -- B is shattered (tree on {0..a+1}, completely disjoint from x = n - 1 since a + 1 < n - 1)
  have hBshat : IsShattered (InWindow n m) B := by
    apply (claim_shattered_characterization n m b (by omega) h2m x (by dsimp [x]; omega) B).mpr
    refine ⟨?_, ?_⟩
    · intro r hpath
      by_cases h1 : r.val + 1 < a
      · -- Edge (r, r + 1): vertices > r and < a cannot reach ≤ r or ≥ a without edge r
        have hstay : ∀ {u v : Fin n}, GraphPathAvoid B r u v →
            (r.val + 1 ≤ u.val ∧ u.val < a) → (r.val + 1 ≤ v.val ∧ v.val < a) := by
          intro u v hp
          induction hp with
          | refl _ => exact id
          | step s hs hadj _ ih =>
            intro hu
            apply ih
            have hne : s.val ≠ r.val := fun hv => hs (Fin.ext hv)
            by_cases hs1 : s.val + 1 < a
            · rw [hB_lt s hs1] at hadj
              rcases hadj with ⟨e1, e2⟩ | ⟨e1, e2⟩
              · have := congrArg Fin.val e1; have := congrArg Fin.val e2; dsimp at *; omega
              · have := congrArg Fin.val e1; have := congrArg Fin.val e2; dsimp at *; omega
            · by_cases hs2 : s.val + 1 = a
              · rw [hB_eq s hs1 hs2] at hadj
                rcases hadj with ⟨e1, e2⟩ | ⟨e1, e2⟩
                · have := congrArg Fin.val e1; dsimp at *; omega
                · have := congrArg Fin.val e2; dsimp at *; omega
              · rw [hB_gt s hs1 hs2] at hadj
                rcases hadj with ⟨e1, e2⟩ | ⟨e1, e2⟩
                · have := congrArg Fin.val e1; dsimp at *; omega
                · have := congrArg Fin.val e2; dsimp at *; omega
        have hrev : GraphPathAvoid B r (B r).snd (B r).fst := by
          have sym : ∀ {u v : Fin n}, GraphPathAvoid B r u v → GraphPathAvoid B r v u := by
            intro u v hp
            have app : ∀ {u w v : Fin n}, GraphPathAvoid B r u w → GraphPathAvoid B r w v →
                GraphPathAvoid B r u v := by
              intro u w v hp1 hp2; induction hp1 with
              | refl _ => exact hp2
              | step s hs hadj _ ih => exact GraphPathAvoid.step s hs hadj (ih hp2)
            induction hp with
            | refl u => exact GraphPathAvoid.refl u
            | step s hs hadj _ ih =>
              exact app ih (GraphPathAvoid.step s hs
                (by rcases hadj with h | h; exact Or.inr h; exact Or.inl h) (GraphPathAvoid.refl _))
          exact sym hpath
        have hbad := hstay hrev (by rw [hB_lt r h1]; dsimp; omega)
        rw [hB_lt r h1] at hbad; dsimp at hbad; omega
      · -- Edge (0, a) or (0, a + 1): leaf vertex a (resp. a + 1) has degree 1 in B!
        have hleaf : ∀ {u v : Fin n}, GraphPathAvoid B r u v → u = (B r).snd → v = (B r).snd := by
          intro u v hp
          induction hp with
          | refl _ => exact id
          | step s hs hadj _ ih =>
            intro hu
            exfalso
            have hne : s.val ≠ r.val := fun hv => hs (Fin.ext hv)
            have hr_snd : (B r).snd.val = if r.val + 1 = a then a else a + 1 := by
              by_cases h2 : r.val + 1 = a
              · rw [hB_eq r h1 h2]; simp [h2]
              · rw [hB_gt r h1 h2]; simp [h2]
            by_cases hs1 : s.val + 1 < a
            · rw [hB_lt s hs1] at hadj
              rcases hadj with ⟨e1, _⟩ | ⟨_, e2⟩
              · have := congrArg Fin.val (e1.trans hu); dsimp at this; split at hr_snd <;> omega
              · have := congrArg Fin.val (e2.trans hu); dsimp at this; split at hr_snd <;> omega
            · by_cases hs2 : s.val + 1 = a
              · rw [hB_eq s hs1 hs2] at hadj
                rcases hadj with ⟨e1, _⟩ | ⟨_, e2⟩
                · have hv := congrArg Fin.val (e1.trans hu); dsimp at hv; split at hr_snd <;> omega
                · have hv := congrArg Fin.val (e2.trans hu); dsimp at hv
                  by_cases hr2 : r.val + 1 = a
                  · exact hne (by omega)
                  · simp only [hr2, ite_false] at hr_snd; omega
              · rw [hB_gt s hs1 hs2] at hadj
                rcases hadj with ⟨e1, _⟩ | ⟨_, e2⟩
                · have hv := congrArg Fin.val (e1.trans hu); dsimp at hv; split at hr_snd <;> omega
                · have hv := congrArg Fin.val (e2.trans hu); dsimp at hv
                  by_cases hr2 : r.val + 1 = a
                  · simp only [hr2, ite_true] at hr_snd; omega
                  · have := s.isLt; have := r.isLt; exact hne (by omega)
        have hrev : GraphPathAvoid B r (B r).snd (B r).fst := by
          have sym : ∀ {u v : Fin n}, GraphPathAvoid B r u v → GraphPathAvoid B r v u := by
            intro u v hp
            have app : ∀ {u w v : Fin n}, GraphPathAvoid B r u w → GraphPathAvoid B r w v →
                GraphPathAvoid B r u v := by
              intro u w v hp1 hp2; induction hp1 with
              | refl _ => exact hp2
              | step s hs hadj _ ih => exact GraphPathAvoid.step s hs hadj (ih hp2)
            induction hp with
            | refl u => exact GraphPathAvoid.refl u
            | step s hs hadj _ ih =>
              exact app ih (GraphPathAvoid.step s hs
                (by rcases hadj with h | h; exact Or.inr h; exact Or.inl h) (GraphPathAvoid.refl _))
          exact sym hpath
        have hbad := hleaf hrev rfl
        have := congrArg Fin.val hbad; have := (B r).lt; omega
    · -- No edge of B touches x = n - 1, so compSize B x = 1!
      have hno_x : ∀ v : Fin n, graphReachSteps B n x v = true → v = x := by
        intro v hv
        rcases (graphReachSteps_n_iff B x v).mp hv with ⟨L, hw⟩
        cases hw with
        | nil _ => rfl
        | cons hadj _ =>
          exfalso
          rcases hadj with ⟨r, ⟨e1, _⟩ | ⟨_, e2⟩⟩
          · have h1 := congrArg Fin.val e1
            by_cases h1' : r.val + 1 < a
            · rw [hB_lt r h1'] at h1; dsimp [x] at h1; omega
            · by_cases h2' : r.val + 1 = a
              · rw [hB_eq r h1' h2'] at h1; dsimp [x] at h1; omega
              · rw [hB_gt r h1' h2'] at h1; dsimp [x] at h1; omega
          · have h2 := congrArg Fin.val e2
            by_cases h1' : r.val + 1 < a
            · rw [hB_lt r h1'] at h2; dsimp [x] at h2; omega
            · by_cases h2' : r.val + 1 = a
              · rw [hB_eq r h1' h2'] at h2; dsimp [x] at h2; omega
              · rw [hB_gt r h1' h2'] at h2; dsimp [x] at h2; omega
      have hle : compSize B x ≤ 1 := by
        unfold compSize
        have h1 : sumFin n (fun v => if graphReachSteps B n x v = true then 1 else 0) ≤
            sumFin n (fun v => if v = x then 1 else 0) := by
          apply sumFin_le; intro v
          by_cases h : graphReachSteps B n x v = true
          · have hvx := hno_x v h; subst hvx; simp [h]
          · simp [h]
        rw [sumFin_single] at h1; exact h1
      change compSize B x + m ≤ n + 1
      omega
  refine ⟨A, B, hAinj, hBinj, hAshat, hBshat, ?_⟩
  -- Adding any B j to A is NOT shattered!
  intro j hnotA hshat'
  let P' := appendPair A (B j)
  have hP'inj : Function.Injective P' := by
    intro i1 i2 heq
    dsimp [P', appendPair] at heq
    by_cases h1 : i1.val < a <;> by_cases h2 : i2.val < a <;>
      simp only [h1, h2, dite_true, dite_false] at heq
    · have hv := congrArg Fin.val (hAinj heq); exact Fin.ext hv
    · exact absurd heq.symm (hnotA ⟨i1.val, h1⟩)
    · exact absurd heq (hnotA ⟨i2.val, h2⟩)
    · have := i1.isLt; have := i2.isLt; exact Fin.ext (by omega)
  have hchar := (claim_shattered_characterization n m (a + 1) (by omega) h2m x (by dsimp [x]; omega) P').mp hshat'
  by_cases hj1 : j.val + 1 < a
  · -- B j = (j, j + 1) forms a triangle with (j, x) and (j + 1, x) in A -> not a forest!
    apply hchar.1 ⟨a, Nat.lt_succ_self a⟩
    have hBj : P' ⟨a, Nat.lt_succ_self a⟩ = ⟨⟨j.val, by omega⟩, ⟨j.val + 1, by omega⟩, Nat.lt_succ_self j.val⟩ := by
      dsimp [P', appendPair, B]; simp [hj1]
    rw [hBj]
    have hstep1 : P' ⟨j.val, by omega⟩ = ⟨⟨j.val, by omega⟩, x, by dsimp [x]; omega⟩ := by
      dsimp [P', appendPair, A]; simp [show j.val < a by omega]
    have hstep2 : P' ⟨j.val + 1, by omega⟩ = ⟨⟨j.val + 1, by omega⟩, x, by dsimp [x]; omega⟩ := by
      dsimp [P', appendPair, A]; simp [hj1]
    exact GraphPathAvoid.step ⟨j.val, by omega⟩
      (fun h => by have := congrArg Fin.val h; dsimp at this; omega)
      (Or.inl ⟨by rw [hstep1], by rw [hstep1]⟩)
      (GraphPathAvoid.step ⟨j.val + 1, by omega⟩
        (fun h => by have := congrArg Fin.val h; dsimp at this; omega)
        (Or.inr ⟨by rw [hstep2], by rw [hstep2]⟩)
        (GraphPathAvoid.refl _))
  · -- B j = (0, w) with w = a or a + 1 attaches w to C_A(x), making compSize ≥ a + 2 > n - m + 1!
    let w : Fin n := if j.val + 1 = a then ⟨a, by omega⟩ else ⟨a + 1, by omega⟩
    have hBj : P' ⟨a, Nat.lt_succ_self a⟩ = ⟨⟨0, by omega⟩, w, by
        dsimp [w]; by_cases h2 : j.val + 1 = a <;> simp [h2] <;> omega⟩ := by
      dsimp [P', appendPair, B, w]
      by_cases h2 : j.val + 1 = a <;> simp [hj1, h2]
    have hreach_all : ∀ v : Fin n, (v.val < a ∨ v = x ∨ v = w) → graphReachSteps P' n x v = true := by
      intro v hv
      rcases hv with hlt | rfl | rfl
      · have hA0 : P' ⟨v.val, by omega⟩ = ⟨v, x, by dsimp [x]; omega⟩ := by
          dsimp [P', appendPair, A]; simp [hlt]
        exact (graphReachSteps_n_iff P' x v).mpr
          ⟨1, WalkLen.cons ⟨⟨v.val, by omega⟩, Or.inr ⟨by rw [hA0], by rw [hA0]⟩⟩ (WalkLen.nil v)⟩
      · exact graphReachSteps_n_refl P' x
      · have hA0 : P' ⟨0, by omega⟩ = ⟨⟨0, by omega⟩, x, by dsimp [x]; omega⟩ := by
          dsimp [P', appendPair, A]; simp [show 0 < a by omega]
        exact (graphReachSteps_n_iff P' x w).mpr
          ⟨2, WalkLen.cons ⟨⟨0, by omega⟩, Or.inr ⟨by rw [hA0], by rw [hA0]⟩⟩
            (WalkLen.cons ⟨⟨a, Nat.lt_succ_self a⟩, Or.inl ⟨by rw [hBj], by rw [hBj]⟩⟩ (WalkLen.nil w))⟩
    have hge : a + 2 ≤ compSize P' x := by
      unfold compSize
      have h1 : sumFin n (fun v => if v.val < a ∨ v = x ∨ v = w then 1 else 0) ≤
          sumFin n (fun v => if graphReachSteps P' n x v = true then 1 else 0) := by
        apply sumFin_le; intro v
        by_cases h : v.val < a ∨ v = x ∨ v = w
        · simp [h, hreach_all v h]
        · simp [h]
      have hwx : w ≠ x := by
        intro heq; have := congrArg Fin.val heq; dsimp [w, x] at this
        by_cases h2 : j.val + 1 = a <;> simp [h2] at this <;> omega
      have hwa : ¬ (w.val < a) := by
        dsimp [w]; by_cases h2 : j.val + 1 = a <;> simp [h2] <;> omega
      have hxa : ¬ (x.val < a) := by dsimp [x]; omega
      have hcnt : ∀ t : Nat, t ≤ n → sumFin n (fun v : Fin n => if v.val < t then 1 else 0) = t := by
        intro t
        induction t with
        | zero => intro _; apply sumFin_eq_zero_iff.mpr; intro v; simp
        | succ t ih =>
          intro ht
          have hu := sumFin_update (fun v : Fin n => if v.val < t then 1 else 0) ⟨t, ht⟩ 1
          have hc : sumFin n (fun v : Fin n => if v.val < t + 1 then 1 else 0) =
              sumFin n (fun v : Fin n => if v = ⟨t, ht⟩ then 1 else if v.val < t then 1 else 0) := by
            apply sumFin_congr; intro v
            by_cases hv : v = ⟨t, ht⟩
            · subst hv; simp
            · simp only [hv, ite_false]
              have hne : v.val ≠ t := fun h => hv (Fin.ext h)
              by_cases hlt' : v.val < t
              · simp [hlt', Nat.lt_trans hlt' (Nat.lt_succ_self t)]
              · have hlt2 : ¬ (v.val < t + 1) := by omega
                simp [hlt', hlt2]
          rw [hc]; simp only [Nat.lt_irrefl, ite_false, Nat.add_zero] at hu
          have := ih (Nat.le_of_lt ht); omega
      have hupd1 := sumFin_update (fun v : Fin n => if v.val < a then 1 else 0) x 1
      have hupd2 := sumFin_update (fun v : Fin n => if v = x then 1 else if v.val < a then 1 else 0) w 1
      have hcongr : sumFin n (fun v => if v.val < a ∨ v = x ∨ v = w then 1 else 0) =
          sumFin n (fun v => if v = w then 1 else if v = x then 1 else if v.val < a then 1 else 0) := by
        apply sumFin_congr; intro v
        by_cases hvw : v = w
        · subst hvw; simp
        · by_cases hvx : v = x
          · subst hvx; simp [hvw]
          · simp [hvw, hvx]
      rw [hcongr] at h1
      simp only [hxa, ite_false, Nat.add_zero] at hupd1
      simp only [hwx, hwa, ite_false, Nat.add_zero] at hupd2
      have := hcnt a (by omega)
      omega
    have hchar2 : compSize P' x + m ≤ n + 1 := hchar.2
    omega

/-! ### 4. Knauer–Marc Excluded Partial-Cube Minor `Q_N^{--}(N)` -/

/-- The vertex set of Knauer–Marc's minimal excluded partial-cube minor `Q_N^{--}(N)`
(Knauer–Marc 2020, Section 5, p. 21): full sign vectors on `Fin N` with between `2`
and `N - 1` plus signs (i.e., `Q_N` minus all-minus, its `N` weight-1 neighbors, and all-plus). -/
def IsKnauerMarcQmm (N : Nat) (v : Fin N → Sign) : Prop :=
  IsFullSupport v ∧
  2 ≤ sumFin N (fun i => if v i = Sign.pos then 1 else 0) ∧
  sumFin N (fun i => if v i = Sign.pos then 1 else 0) + 1 ≤ N

/-- **Knauer–Marc Excluded Partial-Cube Minor Theorem:**
For every `3 ≤ m` and `2 * m ≤ n`, letting `kp = m - 3`, `kn = m - 2`, and `N = n - 2m + 4 ≥ 4`,
restricting `T_{W(n, m)}` to the star pairs `(i, kp + kn + N)` and taking the `2m - 5` halfspace
restrictions fixing the first `kp` coordinates to `+` and the next `kn` coordinates to `-`
produces identically the Knauer–Marc minimal excluded partial-cube minor `Q_N^{--}(N)`. -/
theorem claim_knauer_marc_minor (n m N kp kn : Nat)
    (hm : 3 ≤ m) (h2m : 2 * m ≤ n) (hkp : kp + 3 = m) (hkn : kn + 2 = m)
    (hN : kp + kn + N + 1 = n) :
    4 ≤ N ∧
    ∀ v : Fin N → Sign,
      (∃ σ : Perm n, InWindow n m σ ∧
        (∀ j : Fin kp, signVec σ ⟨⟨j.val, Nat.lt_trans (Nat.lt_of_lt_of_le j.isLt (Nat.le_trans (Nat.le_add_right kp kn) (Nat.le_add_right (kp + kn) N))) (Nat.lt_of_lt_of_eq (Nat.lt_succ_self _) hN)⟩, ⟨kp + kn + N, Nat.lt_of_lt_of_eq (Nat.lt_succ_self _) hN⟩, Nat.lt_of_lt_of_le j.isLt (Nat.le_trans (Nat.le_add_right kp kn) (Nat.le_add_right (kp + kn) N))⟩ = Sign.pos) ∧
        (∀ j : Fin kn, signVec σ ⟨⟨kp + j.val, Nat.lt_trans (Nat.lt_of_lt_of_le (Nat.add_lt_add_left j.isLt kp) (Nat.le_add_right (kp + kn) N)) (Nat.lt_of_lt_of_eq (Nat.lt_succ_self _) hN)⟩, ⟨kp + kn + N, Nat.lt_of_lt_of_eq (Nat.lt_succ_self _) hN⟩, Nat.lt_of_lt_of_le (Nat.add_lt_add_left j.isLt kp) (Nat.le_add_right (kp + kn) N)⟩ = Sign.neg) ∧
        (∀ i : Fin N, v i = signVec σ ⟨⟨kp + kn + i.val, Nat.lt_trans (Nat.add_lt_add_left i.isLt (kp + kn)) (Nat.lt_of_lt_of_eq (Nat.lt_succ_self _) hN)⟩, ⟨kp + kn + N, Nat.lt_of_lt_of_eq (Nat.lt_succ_self _) hN⟩, Nat.add_lt_add_left i.isLt (kp + kn)⟩)) ↔
      IsKnauerMarcQmm N v := by
  refine ⟨by omega, ?_⟩
  intro v
  have hk_eq : n - 1 = kp + kn + N := by omega
  let star : Fin (n - 1) → Pair n := fun i =>
    ⟨⟨i.val, by have := i.isLt; omega⟩, ⟨n - 1, by omega⟩, i.isLt⟩
  have hmkPair : ∀ (a b : Fin n) (ha : a.val < (⟨n - 1, by omega⟩ : Fin n).val)
      (hb : b.val < (⟨kp + kn + N, by omega⟩ : Fin n).val), a = b →
      (⟨a, ⟨n - 1, by omega⟩, ha⟩ : Pair n) = ⟨b, ⟨kp + kn + N, by omega⟩, hb⟩ := by
    have hpair_ext : ∀ p q : Pair n, p.fst = q.fst → p.snd = q.snd → p = q := by
      rintro ⟨p1, p2, _⟩ ⟨q1, q2, _⟩ rfl rfl; rfl
    intro a b ha hb hab
    exact hpair_ext _ _ hab (Fin.ext (by dsimp; omega))
  -- Helper: split sumFin (a + b) into sumFin a + sumFin b
  have sumFin_split : ∀ (a b : Nat) (f : Fin (a + b) → Nat),
      sumFin (a + b) f =
        sumFin a (fun i => f ⟨i.val, by have := i.isLt; omega⟩) +
        sumFin b (fun j => f ⟨a + j.val, by have := j.isLt; omega⟩) := by
    intro a b
    induction b with
    | zero => intro f; simp [sumFin]
    | succ b ih =>
      intro f
      have h1 : sumFin (a + (b + 1)) f =
          f ⟨a + b, by omega⟩ + sumFin (a + b) (fun i => f ⟨i.val, by have := i.isLt; omega⟩) := rfl
      have h2 : sumFin (b + 1) (fun j => f ⟨a + j.val, by have := j.isLt; omega⟩) =
          f ⟨a + b, by omega⟩ + sumFin b (fun j => f ⟨a + j.val, by have := j.isLt; omega⟩) := rfl
      have hih := ih (fun i => f ⟨i.val, by have := i.isLt; omega⟩)
      dsimp at hih
      rw [h1, h2, hih]
      omega
  have sumFin_eq_cast : ∀ (m1 m2 : Nat) (heq : m1 = m2) (f1 : Fin m1 → Nat) (f2 : Fin m2 → Nat),
      (∀ i : Nat, ∀ hi : i < m1, f1 ⟨i, hi⟩ = f2 ⟨i, heq ▸ hi⟩) →
      sumFin m1 f1 = sumFin m2 f2 := by
    intro m1 m2 heq
    subst heq
    intro f1 f2 h
    apply sumFin_congr
    intro i
    exact h i.val i.isLt
  -- Assemble the full star vector Y_v on Fin (n - 1) from (+)^kp, (-)^kn, v
  let Yv : Fin (n - 1) → Sign := fun i =>
    if h1 : i.val < kp then Sign.pos
    else if h2 : i.val < kp + kn then Sign.neg
    else v ⟨i.val - (kp + kn), by have := i.isLt; omega⟩
  have hplus_Yv : plusCount (n - 1) Yv = kp + sumFin N (fun i => if v i = Sign.pos then 1 else 0) := by
    unfold plusCount
    let g : Fin (kp + kn + N) → Nat := fun i => if Yv ⟨i.val, by have := i.isLt; omega⟩ = Sign.pos then 1 else 0
    have hcongr0 : sumFin (n - 1) (fun i => if Yv i = Sign.pos then 1 else 0) = sumFin (kp + kn + N) g := by
      apply sumFin_eq_cast (n - 1) (kp + kn + N) hk_eq
      intro i hi
      rfl
    rw [hcongr0, sumFin_split (kp + kn) N g, sumFin_split kp kn (fun i => g ⟨i.val, by have := i.isLt; omega⟩)]
    have h1 : sumFin kp (fun i => g ⟨i.val, by have := i.isLt; omega⟩) = kp := by
      have hc : sumFin kp (fun i => g ⟨i.val, by have := i.isLt; omega⟩) = sumFin kp (fun _ => 1) := by
        apply sumFin_congr; intro i; dsimp [g, Yv]; simp [i.isLt]
      rw [hc, sumFin_const, Nat.mul_one]
    have h2 : sumFin kn (fun j => g ⟨kp + j.val, by have := j.isLt; omega⟩) = 0 := by
      apply sumFin_eq_zero_iff.mpr; intro j; dsimp [g, Yv]
      have ha : ¬ (kp + j.val < kp) := by omega
      have hb : kp + j.val < kp + kn := by have := j.isLt; omega
      simp [ha, hb]
    have h3 : sumFin N (fun i => g ⟨kp + kn + i.val, by have := i.isLt; omega⟩) =
        sumFin N (fun i => if v i = Sign.pos then 1 else 0) := by
      apply sumFin_congr; intro i; dsimp [g, Yv]
      have ha : ¬ (kp + kn + i.val < kp) := by omega
      have hb : ¬ (kp + kn + i.val < kp + kn) := by omega
      have hfin : (⟨kp + kn + i.val - (kp + kn), by have := i.isLt; omega⟩ : Fin N) = i :=
        Fin.ext (by dsimp; omega)
      simp only [ha, hb, dite_false, ite_false, hfin]
    rw [h1, h2, h3]; omega
  constructor
  · rintro ⟨σ, hσ, hpos, hneg, hv⟩
    have hYσ : ∀ i : Fin (n - 1), Yv i = signVec σ (star i) := by
      intro i
      dsimp [Yv, star]
      by_cases h1 : i.val < kp
      · simp only [h1]
        have hp := hmkPair ⟨i.val, by have := i.isLt; omega⟩ ⟨i.val, by have := i.isLt; omega⟩ i.isLt (by dsimp; omega) rfl
        rw [hp]; exact (hpos ⟨i.val, h1⟩).symm
      · by_cases h2 : i.val < kp + kn
        · simp only [h1, h2, dite_true]
          have hp := hmkPair ⟨i.val, by have := i.isLt; omega⟩ ⟨kp + (i.val - kp), by omega⟩ i.isLt (by dsimp; omega) (Fin.ext (by dsimp; omega))
          rw [hp]; exact (hneg ⟨i.val - kp, by omega⟩).symm
        · simp only [h1, h2, dite_false]
          have hp := hmkPair ⟨i.val, by have := i.isLt; omega⟩ ⟨kp + kn + (i.val - (kp + kn)), by have := i.isLt; omega⟩ i.isLt (by have := i.isLt; dsimp; omega) (Fin.ext (by dsimp; omega))
          rw [hp]; exact hv ⟨i.val - (kp + kn), by have := i.isLt; omega⟩
    have hband := (star_restriction_eq_band n m (by omega) h2m Yv).mp ⟨σ, hσ, hYσ⟩
    refine ⟨?_, ?_, ?_⟩
    · intro i
      have hfull := hband.1 ⟨kp + kn + i.val, by have := i.isLt; omega⟩
      dsimp [Yv] at hfull
      have ha : ¬ (kp + kn + i.val < kp) := by omega
      have hb : ¬ (kp + kn + i.val < kp + kn) := by omega
      simp only [ha, hb, dite_false] at hfull
      have hfin : (⟨kp + kn + i.val - (kp + kn), by have := i.isLt; omega⟩ : Fin N) = i :=
        Fin.ext (by dsimp; omega)
      rw [hfin] at hfull; exact hfull
    · have hlo := hband.2.1; rw [hplus_Yv] at hlo; omega
    · have hhi := hband.2.2; rw [hplus_Yv] at hhi; omega
  · rintro ⟨hvfull, hvlo, hvhi⟩
    have hYvfull : IsFullSupport Yv := by
      intro i; dsimp [Yv]
      by_cases h1 : i.val < kp
      · simp [h1]
      · by_cases h2 : i.val < kp + kn
        · simp [h1, h2]
        · simp only [h1, h2, dite_false]; exact hvfull _
    have hband : IsBand (n - 1) (m - 1) (n - m) Yv := by
      refine ⟨hYvfull, ?_, ?_⟩
      · rw [hplus_Yv]; omega
      · rw [hplus_Yv]; omega
    rcases (star_restriction_eq_band n m (by omega) h2m Yv).mpr hband with ⟨σ, hσ, hYσ⟩
    refine ⟨σ, hσ, ?_, ?_, ?_⟩
    · intro j
      have h := (hYσ ⟨j.val, by have := j.isLt; omega⟩).symm
      dsimp [Yv, star] at h; simp only [j.isLt] at h
      have hp := hmkPair ⟨j.val, by have := j.isLt; omega⟩ ⟨j.val, by have := j.isLt; omega⟩ (by have := j.isLt; dsimp; omega) (by have := j.isLt; dsimp; omega) rfl
      rw [← hp]; exact h
    · intro j
      have h := (hYσ ⟨kp + j.val, by have := j.isLt; omega⟩).symm
      dsimp [Yv, star] at h
      have ha : ¬ (kp + j.val < kp) := by omega
      have hb : kp + j.val < kp + kn := by have := j.isLt; omega
      simp only [ha, hb, dite_true] at h
      have hp := hmkPair ⟨kp + j.val, by have := j.isLt; omega⟩ ⟨kp + j.val, by have := j.isLt; omega⟩ (by have := j.isLt; dsimp; omega) (by have := j.isLt; dsimp; omega) rfl
      rw [← hp]; exact h
    · intro i
      have h := hYσ ⟨kp + kn + i.val, by have := i.isLt; omega⟩
      dsimp [Yv, star] at h
      have ha : ¬ (kp + kn + i.val < kp) := by omega
      have hb : ¬ (kp + kn + i.val < kp + kn) := by omega
      simp only [ha, hb, dite_false] at h
      have hfin : (⟨kp + kn + i.val - (kp + kn), by have := i.isLt; omega⟩ : Fin N) = i :=
        Fin.ext (by dsimp; omega)
      rw [hfin] at h
      have hp := hmkPair ⟨kp + kn + i.val, by have := i.isLt; omega⟩ ⟨kp + kn + i.val, by have := i.isLt; omega⟩ (by have := i.isLt; dsimp; omega) (by have := i.isLt; dsimp; omega) rfl
      rw [← hp]; exact h

/-! ### 5. Finite-Ground-Set Tope Existence (closes Claim 4(a) finiteness premise) -/

/-- **Finite-Ground-Set Tope Existence:**
Every oriented matroid `L` on a finite ground set `Fin k` possesses at least one tope. -/
theorem claim_exists_tope_fin (k : Nat) (L : (Fin k → Sign) → Prop)
    (hL : IsOrientedMatroid L) :
    ∃ T : Fin k → Sign, IsTope L T := by
  let suppSize : (Fin k → Sign) → Nat := fun X =>
    sumFin k (fun i => if X i = Sign.zero then 0 else 1)
  have hle_k : ∀ X : Fin k → Sign, suppSize X ≤ k := by
    intro X
    calc
      suppSize X ≤ sumFin k (fun _ => 1) := sumFin_le (fun i => by
        by_cases h : X i = Sign.zero <;> simp [h])
      _ = k := by rw [sumFin_const, Nat.mul_one]
  -- Find maximum support size among covectors of L (bounded above by k, nonempty via 0 ∈ L)
  have hex_max : ∀ m : Nat, (∀ X, L X → suppSize X ≤ m) → (∃ X, L X) →
      ∃ T : Fin k → Sign, L T ∧ ∀ U : Fin k → Sign, L U → suppSize U ≤ suppSize T := by
    intro m
    induction m with
    | zero =>
      intro hbound ⟨X, hX⟩
      exact ⟨X, hX, fun U hU => by have := hbound U hU; omega⟩
    | succ m ih =>
      intro hbound hne
      by_cases hhit : ∃ T : Fin k → Sign, L T ∧ suppSize T = m + 1
      · rcases hhit with ⟨T, hT, hTm⟩
        exact ⟨T, hT, fun U hU => by have := hbound U hU; omega⟩
      · apply ih (fun X hX => by
          have h1 := hbound X hX
          have hne' : suppSize X ≠ m + 1 := fun heq => hhit ⟨X, hX, heq⟩
          omega) hne
  rcases hex_max k (fun X _ => hle_k X) ⟨fun _ => Sign.zero, hL.1⟩ with ⟨T, hT, hTmax⟩
  refine ⟨T, hT, ?_⟩
  intro U hU hconf
  funext i
  by_cases hUi : U i = T i
  · exact hUi
  · exfalso
    -- Conforms T U and U i ≠ T i forces T i = zero and U i ≠ zero
    have hTi0 : T i = Sign.zero := by
      rcases hconf i with h0 | heq
      · exact h0
      · exact absurd heq.symm hUi
    have hUi_nz : U i ≠ Sign.zero := by rw [← hTi0]; exact hUi
    -- Then suppSize T < suppSize U, contradicting maximality of T!
    have hupd := sumFin_update (fun j => if T j = Sign.zero then 0 else 1) i 1
    simp only [hTi0, ite_true, Nat.add_zero] at hupd
    have hle : sumFin k (fun j => if j = i then 1 else if T j = Sign.zero then 0 else 1) ≤ suppSize U := by
      apply sumFin_le; intro j
      by_cases hji : j = i
      · subst hji; simp [hUi_nz]
      · simp only [hji, ite_false]
        rcases hconf j with h0 | heq
        · simp [h0]
        · rw [heq]; exact Nat.le_refl _
    have hmax := hTmax U hU
    rw [hupd] at hle
    change suppSize T + 1 ≤ suppSize U at hle
    omega

end SweepAcycloid
