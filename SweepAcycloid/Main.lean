/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Authors: Tyler B. Hughes
-/
module

public import SweepAcycloid.PermWalks
public import SweepAcycloid.VCDim
public import SweepAcycloid.OrientedMatroid
public import SweepAcycloid.DaSilva
public import SweepAcycloid.TamuraC0
public import SweepAcycloid.Realizability

/-!
# Master Theorem: Negative Answer to Padrol–Philippe Question 7.21 in Every Rank `r ≥ 4` (Claim 9)

Combines Claims 1, 2, 3, and 5 at `(n, m) = (r + 2, 3)` for every `r ≥ 4`.
-/

@[expose] public section

namespace SweepAcycloid

/-- **Claim 9:** For `r ≥ 4`, `W(r + 2, 3)` is closed under reversal. Any two members `σ`, `τ`
are joined within the window by an adjacent-swap walk of length `invDist σ τ`.
For each pair, some adjacent swap within the window flips its sign alone.
The sign-vector set has VC dimension `r` and is not the tope set of any oriented
matroid on `Pair (r + 2)`. The graph and acycloid conclusions are stated in
`claim_q721_direct_all_ranks_ge_4`. -/
theorem claim9_padrol_philippe_q721_all_ranks_ge_4 (r : Nat) (hr : 4 ≤ r) :
    (∀ σ : Perm (r + 2), InWindow (r + 2) 3 σ →
      ∃ τ : Perm (r + 2), IsReverse σ τ ∧ InWindow (r + 2) 3 τ) ∧
    (∀ σ τ : Perm (r + 2), InWindow (r + 2) 3 σ → InWindow (r + 2) 3 τ →
      WalkIn (InWindow (r + 2) 3) (invDist σ τ) σ τ) ∧
    (∀ e : Pair (r + 2), ∃ σ τ : Perm (r + 2),
      InWindow (r + 2) 3 σ ∧ InWindow (r + 2) 3 τ ∧
      IsAdjSwap σ τ ∧ signVec σ e ≠ signVec τ e ∧
      ∀ f : Pair (r + 2), f ≠ e → signVec σ f = signVec τ f) ∧
    (∃ P : Fin r → Pair (r + 2), Function.Injective P ∧ IsShattered (InWindow (r + 2) 3) P) ∧
    (∀ P : Fin (r + 1) → Pair (r + 2), Function.Injective P →
      ¬ IsShattered (InWindow (r + 2) 3) P) ∧
    (¬ ∃ L : (Pair (r + 2) → Sign) → Prop,
      IsOrientedMatroid L ∧
      ∀ T : Pair (r + 2) → Sign, IsTope L T ↔ TopeSet (InWindow (r + 2) 3) T) := by
  have h1 := claim1_reversal_and_bijection (r + 2) 3 (r - 2) (r + 1)
    (by omega) (by omega) (by omega) rfl
  have h2 := claim2_isometric_simple_sweep_acycloid (r + 2) 3 (by omega) (by omega) (by omega)
  have h3 := claim3_vc_dimension_eq (r + 2) 3 r (by omega) (by omega) (by omega) rfl
  have h5 := claim5_not_oriented_matroid (r + 2) 3 (by omega) (by omega)
  exact ⟨h1.1, h2.1, h2.2.2.1, h3.1, h3.2, h5⟩

end SweepAcycloid
