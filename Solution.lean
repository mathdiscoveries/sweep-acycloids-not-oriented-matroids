/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Authors: Tyler B. Hughes
-/
module

public import SweepAcycloid

/-!
# Palomar Solution Module for `SweepAcycloid`

Declares and proves all 16 compared theorems of `Challenge.lean` in `namespace SweepAcycloid`,
delegating directly to the proved pure-kernel `SweepAcycloid` library (zero Mathlib imports,
zero `sorry`, zero `native_decide`, standard axioms `propext`, `Classical.choice`, `Quot.sound` only).
-/

@[expose] public section

namespace SweepAcycloid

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
      ∀ T : Pair (r + 2) → Sign, IsTope L T ↔ TopeSet (InWindow (r + 2) 3) T) :=
  claim_q721_direct_all_ranks_ge_4_impl r hr

/-- **Claim 1:** `W(n, m)` is closed under reversal (P1) and admits an explicit bijection
with `Fin w × Perm k` where `w = n - 2m + 2` and `k = n - 1`. -/
theorem claim1_reversal_and_bijection (n m w k : Nat)
    (hm : 1 ≤ m) (h2m : 2 * m ≤ n) (hw : w + 2 * m = n + 2) (hk : k + 1 = n) :
    (∀ σ : Perm n, InWindow n m σ → ∃ τ : Perm n, IsReverse σ τ ∧ InWindow n m τ) ∧
    Nonempty (Bijection {σ : Perm n // InWindow n m σ} (Fin w × Perm k)) :=
  claim1_reversal_and_bijection_impl n m w k hm h2m hw hk

/-- **Exact Window Cardinality (eliminates Draft 1 Corollary 5):**
For `1 ≤ m`, `2 * m ≤ n`, `w + 2 * m = n + 2`, `k + 1 = n`, the window set `W(n, m)`
admits an explicit bijection with `Fin (w * fact k)`, and every bijection of `W(n, m)`
with `Fin c` satisfies `c = w * fact k`. -/
theorem claim_window_cardinality (n m w k : Nat)
    (hm : 1 ≤ m) (h2m : 2 * m ≤ n) (hw : w + 2 * m = n + 2) (hk : k + 1 = n) :
    Nonempty (Bijection {σ : Perm n // InWindow n m σ} (Fin (w * fact k))) ∧
    ∀ c : Nat, Nonempty (Bijection {σ : Perm n // InWindow n m σ} (Fin c)) → c = w * fact k :=
  claim_window_cardinality_impl n m w k hm h2m hw hk

/-- **Claim 2:** For `n ≥ 4`, `1 ≤ m`, `2 * m ≤ n`, `W(n, m)` has isometric simple-swap walks
(exact distance `invDist`), every pair is flipped by an edge inside `W(n, m)` (no loops,
no parallel or antiparallel pairs), and `signVec` satisfies transitivity. -/
theorem claim2_isometric_simple_sweep_acycloid (n m : Nat)
    (hn : 4 ≤ n) (hm : 1 ≤ m) (h2m : 2 * m ≤ n) :
    (∀ σ τ : Perm n, InWindow n m σ → InWindow n m τ →
      WalkIn (InWindow n m) (invDist σ τ) σ τ) ∧
    (∀ L : Nat, ∀ σ τ : Perm n, WalkIn (InWindow n m) L σ τ → invDist σ τ ≤ L) ∧
    (∀ e : Pair n, ∃ σ τ : Perm n, InWindow n m σ ∧ InWindow n m τ ∧
      IsAdjSwap σ τ ∧ signVec σ e ≠ signVec τ e ∧
      ∀ f : Pair n, f ≠ e → signVec σ f = signVec τ f) ∧
    (∀ σ : Perm n, ∀ i j k : Fin n, ∀ hij : i.val < j.val, ∀ hjk : j.val < k.val,
      signVec σ ⟨i, j, hij⟩ = signVec σ ⟨j, k, hjk⟩ →
      signVec σ ⟨i, k, Nat.lt_trans hij hjk⟩ = signVec σ ⟨i, j, hij⟩) :=
  claim2_isometric_simple_sweep_acycloid_impl n m hn hm h2m

/-- **Simple Allowable Graph and Simple Sweep Acycloid (eliminates Draft 1 Corollary 7):**
For `4 ≤ n`, `1 ≤ m`, `2 * m ≤ n`, `W(n, m)` is a simple allowable graph of permutations
(Padrol–Philippe Definition 7.5) and `T_{W(n, m)}` is a simple sweep acycloid
(Padrol–Philippe Definitions 7.10 and 7.13). -/
theorem claim_simple_allowable_graph_and_sweep_acycloid (n m : Nat)
    (hn : 4 ≤ n) (hm : 1 ≤ m) (h2m : 2 * m ≤ n) :
    IsSimpleAllowableGraph (InWindow n m) ∧
    IsSimpleAcycloid (TopeSet (InWindow n m)) ∧
    IsSweepAcycloid (TopeSet (InWindow n m)) :=
  claim_simple_allowable_graph_and_sweep_acycloid_impl n m hn hm h2m

/-- **Exact Characterization of Shattered Sets of `T_{W(n, m)}`:**
For `1 ≤ m`, `2 * m ≤ n`, distinguished letter `x : Fin n` with `x.val + 1 = n`,
and any family `P : Fin k → Pair n`, `P` is shattered by `T_{W(n, m)}` if and only if
`P` is a forest whose connected component containing `x` satisfies `|C_P(x)| + m ≤ n + 1`. -/
theorem claim_shattered_characterization (n m k : Nat)
    (hm : 1 ≤ m) (h2m : 2 * m ≤ n) (x : Fin n) (hx : x.val + 1 = n)
    (P : Fin k → Pair n) :
    IsShattered (InWindow n m) P ↔
      IsForest P ∧ compSize P x + m ≤ n + 1 :=
  claim_shattered_characterization_impl n m k hm h2m x hx P

/-- **Claim 3:** For `n ≥ 4`, `2 ≤ m`, `2 * m ≤ n`, the VC dimension of `T_{W(n, m)}`
is exactly `d = n - 2`: some `d` pairs are shattered, and no `d + 1` distinct pairs are. -/
theorem claim3_vc_dimension_eq (n m d : Nat)
    (hn : 4 ≤ n) (hm : 2 ≤ m) (h2m : 2 * m ≤ n) (hd : d + 2 = n) :
    (∃ P : Fin d → Pair n, Function.Injective P ∧ IsShattered (InWindow n m) P) ∧
    (∀ P : Fin (d + 1) → Pair n, Function.Injective P → ¬ IsShattered (InWindow n m) P) :=
  claim3_vc_dimension_eq_impl n m d hn hm h2m hd

/-- **VC Dimension for `m = 1` (`W(n, 1) = S_n`):**
For `2 ≤ n` and `d + 1 = n`, the VC dimension of `T_{W(n, 1)}` is exactly `n - 1`. -/
theorem claim_vc_m1 (n d : Nat) (hn : 2 ≤ n) (hd : d + 1 = n) :
    (∃ P : Fin d → Pair n, Function.Injective P ∧ IsShattered (InWindow n 1) P) ∧
    (∀ P : Fin (d + 1) → Pair n, Function.Injective P → ¬ IsShattered (InWindow n 1) P) :=
  claim_vc_m1_impl n d hn hd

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
        ¬ IsShattered (InWindow n m) (appendPair A (B j)) :=
  claim_shattered_not_matroid_impl n m a b hm h2m ha hb

/-- **Claim 4:** Oriented-matroid restriction and repaired contraction tope rules,
together with the 2-element parallel counterexample to the unrepaired contraction rule. -/
theorem claim4_restriction_and_repaired_contraction :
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
      IsTope (ContractOM parallelOM2 ⟨1, Nat.lt_succ_self 1⟩) (fun _ => Sign.zero)) :=
  claim4_restriction_and_repaired_contraction_impl

/-- **Finite-Ground-Set Tope Existence:**
Every oriented matroid `L` on a finite ground set `Fin k` possesses at least one tope. -/
theorem claim_exists_tope_fin (k : Nat) (L : (Fin k → Sign) → Prop)
    (hL : IsOrientedMatroid L) :
    ∃ T : Fin k → Sign, IsTope L T :=
  claim_exists_tope_fin_impl k L hL

/-- **Claim 5:** For every `n, m` with `3 ≤ m` and `2 * m ≤ n`, `T_{W(n, m)}` is not
the tope set of any oriented matroid on `Pair n`. -/
theorem claim5_not_oriented_matroid (n m : Nat) (hm : 3 ≤ m) (h2m : 2 * m ≤ n) :
    ¬ ∃ L : (Pair n → Sign) → Prop,
      IsOrientedMatroid L ∧ ∀ T : Pair n → Sign, IsTope L T ↔ TopeSet (InWindow n m) T :=
  claim5_not_oriented_matroid_impl n m hm h2m

/-- **Claim 6:** For every `n, m` with `3 ≤ m` and `2 * m ≤ n`, `I_0 = ({0}, {2..n-1}, {1})`
is a potential sweep of `W(n, m)` that is not a sweep of `W(n, m)`. -/
theorem claim6_dasilva_potential_not_sweep (n m : Nat) (hm : 3 ≤ m) (h2m : 2 * m ≤ n) :
    IsPotentialSweep (InWindow n m) (@daSilvaBlock n) ∧
    ¬ IsSweep (InWindow n m) (@daSilvaBlock n) :=
  claim6_dasilva_potential_not_sweep_impl n m hm h2m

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
      IsKnauerMarcQmm N v :=
  claim_knauer_marc_minor_impl n m N kp kn hm h2m hkp hkn hN

/-- **Claim 7:** For `(n, m) = (6, 3)`, the restriction of `T_{W(6, 3)}` to the five star
pairs `(i, 5)` equals the band `[2, 3]` on `Fin 5` and equals Tamura's `C_0` topes
after reorienting coordinate `2`. -/
theorem claim7_tamura_c0_band63 :
    ∀ v : Fin 5 → Sign,
      ((∃ σ : Perm 6, InWindow 6 3 σ ∧ ∀ i : Fin 5, v i = signVec σ (starPair6 i)) ↔
        (IsFullSupport v ∧
          (sumFin 5 (fun i => if v i = Sign.pos then 1 else 0) = 2 ∨
           sumFin 5 (fun i => if v i = Sign.pos then 1 else 0) = 3))) ∧
      ((∃ σ : Perm 6, InWindow 6 3 σ ∧ ∀ i : Fin 5, v i = signVec σ (starPair6 i)) ↔
        IsTamuraC0Tope (reorientAt2 v)) :=
  claim7_tamura_c0_band63_impl

/-- **Claim 8:** For every `n ≥ 4` and every linearly ordered commutative ring `R` with `0 < 1`,
both `W(n, 1)` (in `R^(n-1)`) and `W(n, 2)` (in `R^(n-2)`) are realizable as exact sweep
permutation sets of point configurations. -/
theorem claim8_realizable_m1_m2 (n d1 d2 : Nat)
    (hn : 4 ≤ n) (hd1 : d1 + 1 = n) (hd2 : d2 + 2 = n)
    (R : Type) (ord : LinearOrderedCommRing R) :
    (∃ P : Fin n → Fin d1 → R,
      ∀ σ : Perm n, InWindow n 1 σ ↔ ∃ u : Fin d1 → R, IsSweepOrder ord P u σ) ∧
    (∃ P : Fin n → Fin d2 → R,
      ∀ σ : Perm n, InWindow n 2 σ ↔ ∃ u : Fin d2 → R, IsSweepOrder ord P u σ) :=
  claim8_realizable_m1_m2_impl n d1 d2 hn hd1 hd2 R ord

end SweepAcycloid
