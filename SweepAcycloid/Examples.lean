/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Authors: Tyler B. Hughes
-/
module

public import SweepAcycloid.Defs
public import SweepAcycloid.PermBase
public import SweepAcycloid.PermWalks
public import SweepAcycloid.Draft2Upgrades

/-!
# Concrete Sanity Examples for Section 2 (`SweepAcycloid`)

Closed kernel-checked equalities and a discriminating Tamura conformity example
illustrating core Section 2 definitions on concrete arguments (selected examples
only, not global identity proofs).
-/

@[expose] public section

namespace SweepAcycloid

theorem example_signVec_id3 :
    signVec (Perm.id 3) ⟨⟨0, by decide⟩, ⟨1, by decide⟩, by decide⟩ = Sign.pos := rfl

theorem example_invDist_id3 :
    invDist (Perm.id 3) (Perm.id 3) = 0 :=
  invDist_self (Perm.id 3)

theorem example_invDist_rev3 :
    invDist (Perm.id 3) (revPerm (Perm.id 3)) = 3 := by
  decide

theorem example_tamuraC0Circuit_0_2 :
    tamuraC0Circuit ⟨0, by decide⟩ ⟨2, by decide⟩ = Sign.neg := rfl

theorem example_reorientAt2_pos :
    reorientAt2 (fun _ => Sign.pos) ⟨2, by decide⟩ = Sign.neg := rfl

theorem example_daSilvaBlock_1 :
    daSilvaBlock (⟨1, by decide⟩ : Fin 4) = 2 := rfl

theorem example_tamura_allpos_not_tope :
    ¬ IsTamuraC0Tope (fun _ => Sign.pos) := by
  intro h
  apply (h.2 ⟨2, by decide⟩).1
  intro ⟨k, hk⟩
  match k, hk with
  | 0, _ => right; rfl
  | 1, _ => right; rfl
  | 2, _ => left; rfl
  | 3, _ => right; rfl
  | 4, _ => right; rfl

theorem example_fact_5 : fact 5 = 120 := rfl

theorem example_orthTriplePPM_bad :
    ¬ OrthTriplePPM Sign.pos Sign.pos Sign.neg := by
  rintro (⟨h, _, _⟩ | ⟨_, h | h | h⟩) <;> cases h

theorem example_isKnauerMarcQmm_allpos_false :
    ¬ IsKnauerMarcQmm 4 (fun _ => Sign.pos) := by
  rintro ⟨_, _, hhi⟩
  exact absurd hhi (by decide)

theorem example_isKnauerMarcQmm_balanced_true :
    IsKnauerMarcQmm 4 (fun i : Fin 4 => if i.val < 2 then Sign.pos else Sign.neg) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i; by_cases h : i.val < 2 <;> simp [h]
  · decide
  · decide

end SweepAcycloid
