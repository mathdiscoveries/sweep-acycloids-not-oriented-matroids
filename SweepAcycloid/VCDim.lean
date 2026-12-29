/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Authors: Tyler B. Hughes
-/
module

public import SweepAcycloid.PermBase

/-!
# VC-Dimension Rank of `T_{W(n, m)}` Equals `n - 2` (Claim 3)

For `4 ≤ n`, `2 ≤ m`, `2 * m ≤ n` and `d + 2 = n`, the proof of
`claim3_vc_dimension_eq` in pure core Lean 4 has two parts.
- Lower bound: the path `{(r, r + 1) : r < d}` (`d = n - 2`) is shattered by `W(n, m)`.
- Upper bound: any injective family `P : Fin (d + 1) → Pair n` either contains a cycle
  whose cyclic orientation cannot be realized by any permutation or forms a spanning tree.
  In the tree, every edge connects vertices at distinct distances from `x = n - 1`.
  Orienting away from `x` forces `σ⁻¹(x) = 0`, outside the window for `m ≥ 2`.
-/

@[expose] public section

namespace SweepAcycloid

/-! ### Part 1: Lower Bound (Path of Length `d = n - 2` Shattered) -/

private def pathRank {d : Nat} (pattern : Fin d → Bool) : Fin (d + 1) → Nat := fun i =>
  match i with
  | ⟨0, _⟩ => d
  | ⟨r + 1, hr⟩ =>
    if pattern ⟨r, Nat.lt_of_succ_lt_succ hr⟩ = true then d + 1 + r
    else d - (r + 1)

private theorem pathRank_succ {d : Nat} (pattern : Fin d → Bool) (r : Nat) (hr : r < d) :
    pathRank pattern ⟨r + 1, Nat.succ_lt_succ hr⟩ =
      if pattern ⟨r, hr⟩ = true then d + 1 + r else d - (r + 1) := rfl

private theorem pathRank_bounds {d : Nat} (pattern : Fin d → Bool) (i : Fin (d + 1)) :
    d - i.val ≤ pathRank pattern i ∧ pathRank pattern i ≤ d + i.val := by
  cases i with
  | mk v hv =>
    cases v with
    | zero => dsimp only [pathRank]; dsimp; omega
    | succ r =>
      rw [pathRank_succ pattern r (Nat.lt_of_succ_lt_succ hv)]
      dsimp
      by_cases h : pattern ⟨r, Nat.lt_of_succ_lt_succ hv⟩ = true
      · simp [h]; omega
      · simp [h]; omega

private theorem pathRank_inj {d : Nat} (pattern : Fin d → Bool) :
    Function.Injective (pathRank pattern) := by
  intro a b hab
  by_cases heq : a.val = b.val
  · exact Fin.ext heq
  · exfalso
    have hlt : a.val < b.val ∨ b.val < a.val := by omega
    have hstep : ∀ (x y : Fin (d + 1)), x.val < y.val → pathRank pattern x ≠ pathRank pattern y := by
      intro x y hxy
      have hxb := pathRank_bounds pattern x
      cases y with
      | mk yv hyv =>
        cases yv with
        | zero => dsimp at hxy; omega
        | succ r =>
          rw [pathRank_succ pattern r (Nat.lt_of_succ_lt_succ hyv)]
          dsimp at hxy
          by_cases h : pattern ⟨r, Nat.lt_of_succ_lt_succ hyv⟩ = true
          · simp [h]; omega
          · simp [h]; omega
    rcases hlt with h | h
    · exact hstep a b h hab
    · exact hstep b a h hab.symm

private theorem pathRank_step_iff {d : Nat} (pattern : Fin d → Bool) (r : Fin d) :
    (pathRank pattern ⟨r.val, Nat.lt_trans r.isLt (Nat.lt_succ_self d)⟩ <
      pathRank pattern ⟨r.val + 1, Nat.succ_lt_succ r.isLt⟩) ↔ pattern r = true := by
  have hb := pathRank_bounds pattern ⟨r.val, Nat.lt_trans r.isLt (Nat.lt_succ_self d)⟩
  dsimp at hb
  rw [pathRank_succ pattern r.val r.isLt]
  have hr := r.isLt
  by_cases h : pattern r = true
  · simp [h]; omega
  · simp [h]; omega

private theorem vc_lower_bound (n m d : Nat)
    (hm : 2 ≤ m) (h2m : 2 * m ≤ n) (hd : d + 2 = n) :
    ∃ P : Fin d → Pair n, Function.Injective P ∧ IsShattered (InWindow n m) P := by
  let P : Fin d → Pair n := fun r =>
    ⟨⟨r.val, by have := r.isLt; omega⟩, ⟨r.val + 1, by have := r.isLt; omega⟩, Nat.lt_succ_self r.val⟩
  refine ⟨P, ?_, ?_⟩
  · intro r1 r2 hr
    have h1 := congrArg (fun p : Pair n => p.fst.val) hr
    dsimp [P] at h1
    exact Fin.ext h1
  · intro pattern
    rcases perm_of_inj_rank (pathRank pattern) (pathRank_inj pattern) with ⟨π, hπ⟩
    -- Insert letter x = n - 1 at position p = m - 1 by scaling π's positions:
    -- letters < n - 1 with π.inv < m - 1 get rank π.inv;
    -- x = n - 1 gets rank m - 1;
    -- letters < n - 1 with π.inv ≥ m - 1 get rank π.inv + 1.
    let rk : Fin n → Nat := fun i =>
      if hi : i.val < d + 1 then
        let pos := (π.inv ⟨i.val, hi⟩).val
        if pos < m - 1 then pos else pos + 1
      else m - 1
    have hrk_inj : Function.Injective rk := by
      intro a b hab
      dsimp [rk] at hab
      by_cases ha : a.val < d + 1 <;> by_cases hb : b.val < d + 1
      · simp only [ha, hb, dite_true] at hab
        by_cases hpa : (π.inv ⟨a.val, ha⟩).val < m - 1 <;>
          by_cases hpb : (π.inv ⟨b.val, hb⟩).val < m - 1 <;>
          simp only [hpa, hpb, ite_true, ite_false] at hab
        · have h1 := π.inv_inj (Fin.ext hab)
          exact Fin.ext (by simpa using congrArg Fin.val h1)
        · omega
        · omega
        · have h1 : (⟨a.val, ha⟩ : Fin (d + 1)) = ⟨b.val, hb⟩ :=
            π.inv_inj (Fin.ext (by omega))
          exact Fin.ext (by simpa using congrArg Fin.val h1)
      · simp only [ha, hb, dite_true, dite_false] at hab
        by_cases hpa : (π.inv ⟨a.val, ha⟩).val < m - 1 <;>
          simp only [hpa, ite_true, ite_false] at hab <;> omega
      · simp only [ha, hb, dite_true, dite_false] at hab
        by_cases hpb : (π.inv ⟨b.val, hb⟩).val < m - 1 <;>
          simp only [hpb, ite_true, ite_false] at hab <;> omega
      · apply Fin.ext; have := a.isLt; have := b.isLt; omega
    have hrk_lt_n : ∀ i : Fin n, rk i < n := by
      intro i
      dsimp [rk]
      by_cases hi : i.val < d + 1
      · simp only [hi, dite_true]
        have := (π.inv ⟨i.val, hi⟩).isLt
        by_cases hp : (π.inv ⟨i.val, hi⟩).val < m - 1 <;> simp only [hp, ite_true, ite_false] <;> omega
      · simp only [hi, dite_false]; omega
    -- Because rk : Fin n → Fin n is injective, in the induced perm σ, σ.inv i = rk i!
    rcases perm_of_inj_rank rk hrk_inj with ⟨σ, hσ⟩
    have hσ_eq_rk : ∀ i : Fin n, (σ.inv i).val = rk i := by
      -- rk ∘ σ.toFun : Fin n → Fin n is strictly increasing, hence the identity!
      let f : Fin n → Fin n := fun p => ⟨rk (σ.toFun p), hrk_lt_n (σ.toFun p)⟩
      have hf : ∀ k : Nat, ∀ hk : k + 1 < n,
          (f ⟨k, Nat.lt_trans (Nat.lt_succ_self k) hk⟩).val < (f ⟨k + 1, hk⟩).val := by
        intro k hk
        dsimp [f]
        apply (hσ _ _).mp
        rw [σ.left_inv, σ.left_inv]
        exact Nat.lt_succ_self k
      have hid := strictMono_fin_eq_id f hf
      intro i
      have h1 := congrArg Fin.val (hid (σ.inv i))
      dsimp [f] at h1
      rw [σ.right_inv] at h1
      exact h1.symm
    refine ⟨σ, ?_, ?_⟩
    · intro x hx
      rw [hσ_eq_rk x]
      dsimp [rk]
      have hnot : ¬ (x.val < d + 1) := by omega
      simp only [hnot, dite_false]
      omega
    · intro r
      unfold signVec P
      dsimp only
      have h1 : σ.inv ⟨r.val, by have := r.isLt; omega⟩ <
          σ.inv ⟨r.val + 1, by have := r.isLt; omega⟩ ↔ pattern r = true := by
        rw [hσ]
        dsimp [rk]
        have ha : r.val < d + 1 := by have := r.isLt; omega
        have hb : r.val + 1 < d + 1 := by have := r.isLt; omega
        simp only [ha, hb, dite_true]
        have hlt_iff : (π.inv ⟨r.val, ha⟩ < π.inv ⟨r.val + 1, hb⟩) ↔ pattern r = true := by
          rw [hπ, pathRank_step_iff]
        have hlt_val : ((π.inv ⟨r.val, ha⟩).val < (π.inv ⟨r.val + 1, hb⟩).val) ↔
            pattern r = true := hlt_iff
        by_cases hpa : (π.inv ⟨r.val, ha⟩).val < m - 1 <;>
          by_cases hpb : (π.inv ⟨r.val + 1, hb⟩).val < m - 1 <;>
          simp only [hpa, hpb, ite_true, ite_false]
        · exact hlt_val
        · constructor
          · intro _; exact hlt_val.mp (by omega)
          · intro _; omega
        · constructor
          · intro h; omega
          · intro hp; have := hlt_val.mpr hp; omega
        · constructor
          · intro h; exact hlt_val.mp (by omega)
          · intro hp; have := hlt_val.mpr hp; omega
      by_cases hlt : σ.inv ⟨r.val, by have := r.isLt; omega⟩ <
          σ.inv ⟨r.val + 1, by have := r.isLt; omega⟩
      · simp [hlt, h1.mp hlt]
      · have hnp : ¬ (pattern r = true) := fun hp => hlt (h1.mpr hp)
        simp [hlt, hnp]

/-! ### Part 2: Upper Bound (No `n - 1` Distinct Pairs Shattered for `m ≥ 2`) -/

/-- Edge adjacency in the prefix subgraph of the first `t` edges of `P : Fin E → Pair n`. -/
private def AdjPrefix {n E : Nat} (P : Fin E → Pair n) (t : Nat) (u v : Fin n) : Prop :=
  ∃ r : Fin E, r.val < t ∧
    ((P r).fst = u ∧ (P r).snd = v ∨ (P r).fst = v ∧ (P r).snd = u)

/-- A walk of length `L` from `u` to `v` in the prefix subgraph of the first `t` edges. -/
private inductive GraphWalk {n E : Nat} (P : Fin E → Pair n) (t : Nat) :
    Nat → Fin n → Fin n → Prop where
  | nil (u : Fin n) : GraphWalk P t 0 u u
  | cons {L : Nat} {u w v : Fin n} :
      AdjPrefix P t u w → GraphWalk P t L w v → GraphWalk P t (L + 1) u v

private def ReachPrefix {n E : Nat} (P : Fin E → Pair n) (t : Nat) (u v : Fin n) : Prop :=
  ∃ L : Nat, GraphWalk P t L u v

private theorem adjPrefix_symm {n E : Nat} {P : Fin E → Pair n} {t : Nat} {u v : Fin n}
    (h : AdjPrefix P t u v) : AdjPrefix P t v u := by
  rcases h with ⟨r, hr, h1 | h2⟩
  · exact ⟨r, hr, Or.inr ⟨h1.1, h1.2⟩⟩
  · exact ⟨r, hr, Or.inl ⟨h2.1, h2.2⟩⟩

private theorem graphWalk_trans {n E : Nat} {P : Fin E → Pair n} {t L1 L2 : Nat} {u w v : Fin n}
    (h1 : GraphWalk P t L1 u w) (h2 : GraphWalk P t L2 w v) :
    GraphWalk P t (L1 + L2) u v := by
  induction h1 with
  | nil _ => simpa [Nat.zero_add] using h2
  | cons hadj _ ih =>
    have := GraphWalk.cons hadj (ih h2)
    have hadd : L1 + L2 + 1 = _ := rfl
    simpa [Nat.succ_add] using this

private theorem graphWalk_symm {n E : Nat} {P : Fin E → Pair n} {t L : Nat} {u v : Fin n}
    (h : GraphWalk P t L u v) : GraphWalk P t L v u := by
  induction h with
  | nil _ => exact GraphWalk.nil _
  | @cons L' u' w' v' hadj _ ih =>
    have h1 := graphWalk_trans ih (GraphWalk.cons (adjPrefix_symm hadj) (GraphWalk.nil u'))
    simpa using h1

private theorem graphWalk_mono {n E : Nat} {P : Fin E → Pair n} {t1 t2 L : Nat} {u v : Fin n}
    (ht : t1 ≤ t2) (h : GraphWalk P t1 L u v) : GraphWalk P t2 L u v := by
  induction h with
  | nil _ => exact GraphWalk.nil _
  | cons hadj _ ih =>
    rcases hadj with ⟨r, hr, hp⟩
    exact GraphWalk.cons ⟨r, Nat.lt_of_lt_of_le hr ht, hp⟩ ih

private theorem reachPrefix_refl {n E : Nat} (P : Fin E → Pair n) (t : Nat) (u : Fin n) :
    ReachPrefix P t u u := ⟨0, GraphWalk.nil u⟩

private theorem reachPrefix_symm {n E : Nat} {P : Fin E → Pair n} {t : Nat} {u v : Fin n}
    (h : ReachPrefix P t u v) : ReachPrefix P t v u := by
  rcases h with ⟨L, hw⟩; exact ⟨L, graphWalk_symm hw⟩

private theorem reachPrefix_trans {n E : Nat} {P : Fin E → Pair n} {t : Nat} {u w v : Fin n}
    (h1 : ReachPrefix P t u w) (h2 : ReachPrefix P t w v) : ReachPrefix P t u v := by
  rcases h1 with ⟨L1, hw1⟩; rcases h2 with ⟨L2, hw2⟩
  exact ⟨L1 + L2, graphWalk_trans hw1 hw2⟩

/-- Minimal-length walk extraction via classical well-ordering on `Nat`. -/
private theorem exists_min_nat (Q : Nat → Prop) (h : ∃ k : Nat, Q k) :
    ∃ k : Nat, Q k ∧ ∀ j : Nat, j < k → ¬ Q j := by
  rcases h with ⟨k0, hk0⟩
  suffices ∀ n : Nat, (∃ k : Nat, k ≤ n ∧ Q k) → ∃ k : Nat, Q k ∧ ∀ j : Nat, j < k → ¬ Q j by
    exact this k0 ⟨k0, Nat.le_refl k0, hk0⟩
  intro n
  induction n with
  | zero =>
    rintro ⟨k, hk, hQk⟩
    have : k = 0 := by omega
    subst this
    exact ⟨0, hQk, fun j hj => by omega⟩
  | succ m ih =>
    rintro ⟨k, hk, hQk⟩
    by_cases hle : ∃ k' : Nat, k' ≤ m ∧ Q k'
    · exact ih hle
    · have hkm : k = m + 1 := by
        by_cases h1 : k ≤ m
        · exact absurd ⟨k, h1, hQk⟩ hle
        · omega
      subst hkm
      refine ⟨m + 1, hQk, fun j hj hQj => hle ⟨j, by omega, hQj⟩⟩

/-- A shortest walk in `P` can be represented as an explicit vertex sequence `w : Fin (L + 1) → Fin n`
and edge sequence `ed : Fin L → Fin E` with `w` injective (hence `ed` injective) and every `ed s < t`. -/
private theorem min_walk_simple_path {n E : Nat} (P : Fin E → Pair n) (_hPinj : Function.Injective P)
    (t : Nat) {u v : Fin n} (hreach : ReachPrefix P t u v) :
    ∃ (L : Nat) (w : Fin (L + 1) → Fin n) (ed : Fin L → Fin E),
      w ⟨0, Nat.zero_lt_succ L⟩ = u ∧
      w ⟨L, Nat.lt_succ_self L⟩ = v ∧
      Function.Injective w ∧
      Function.Injective ed ∧
      (∀ s : Fin L, (ed s).val < t ∧
        (((P (ed s)).fst = w ⟨s.val, Nat.lt_trans s.isLt (Nat.lt_succ_self L)⟩ ∧
          (P (ed s)).snd = w ⟨s.val + 1, Nat.succ_lt_succ s.isLt⟩) ∨
         ((P (ed s)).fst = w ⟨s.val + 1, Nat.succ_lt_succ s.isLt⟩ ∧
          (P (ed s)).snd = w ⟨s.val, Nat.lt_trans s.isLt (Nat.lt_succ_self L)⟩))) := by
  rcases exists_min_nat (fun L => GraphWalk P t L u v) hreach with ⟨L, hwalk, hmin⟩
  -- Extract vertex and edge sequences from any GraphWalk
  have hex_seq : ∀ (L' : Nat) (a b : Fin n), GraphWalk P t L' a b →
      ∃ (w : Fin (L' + 1) → Fin n) (ed : Fin L' → Fin E),
        w ⟨0, Nat.zero_lt_succ L'⟩ = a ∧
        w ⟨L', Nat.lt_succ_self L'⟩ = b ∧
        (∀ s : Fin L', (ed s).val < t ∧
          (((P (ed s)).fst = w ⟨s.val, Nat.lt_trans s.isLt (Nat.lt_succ_self L')⟩ ∧
            (P (ed s)).snd = w ⟨s.val + 1, Nat.succ_lt_succ s.isLt⟩) ∨
           ((P (ed s)).fst = w ⟨s.val + 1, Nat.succ_lt_succ s.isLt⟩ ∧
            (P (ed s)).snd = w ⟨s.val, Nat.lt_trans s.isLt (Nat.lt_succ_self L')⟩))) := by
    intro L' a b hw
    induction hw with
    | nil a =>
      exact ⟨fun _ => a, fun s => Fin.elim0 s, rfl, rfl, fun s => Fin.elim0 s⟩
    | @cons L0 a0 c0 b0 hadj _ ih =>
      rcases hadj with ⟨r0, hr0, hp0⟩
      rcases ih with ⟨w0, ed0, hw0_start, hw0_end, hed0⟩
      let w : Fin (L0 + 2) → Fin n := fun i =>
        match i with
        | ⟨0, _⟩ => a0
        | ⟨k + 1, hk⟩ => w0 ⟨k, Nat.lt_of_succ_lt_succ hk⟩
      let ed : Fin (L0 + 1) → Fin E := fun s =>
        match s with
        | ⟨0, _⟩ => r0
        | ⟨k + 1, hk⟩ => ed0 ⟨k, Nat.lt_of_succ_lt_succ hk⟩
      refine ⟨w, ed, rfl, hw0_end, ?_⟩
      intro s
      cases s with
      | mk sv hsv =>
        cases sv with
        | zero =>
          refine ⟨hr0, ?_⟩
          have hw0' : w ⟨0, Nat.lt_trans hsv (Nat.lt_succ_self (L0 + 1))⟩ = a0 := rfl
          have hw1' : w ⟨0 + 1, Nat.succ_lt_succ hsv⟩ = w0 ⟨0, Nat.zero_lt_succ L0⟩ := rfl
          have hed0' : ed ⟨0, hsv⟩ = r0 := rfl
          dsimp only
          rw [hw0', hw1', hed0', hw0_start]
          exact hp0
        | succ k =>
          exact hed0 ⟨k, Nat.lt_of_succ_lt_succ hsv⟩
  rcases hex_seq L u v hwalk with ⟨w, ed, hw0, hwL, hed⟩
  -- Helper: any sub-walk between indices i ≤ j gives a GraphWalk of length j - i
  have hsubwalk : ∀ (d' : Nat) (i : Nat) (hi : i + d' ≤ L),
      GraphWalk P t d' (w ⟨i, by omega⟩) (w ⟨i + d', by omega⟩) := by
    intro d'
    induction d' with
    | zero => intro i _; exact GraphWalk.nil _
    | succ d' ih =>
      intro i hi
      have h1 := ih (i + 1) (by omega)
      have hstep : AdjPrefix P t (w ⟨i, by omega⟩) (w ⟨i + 1, by omega⟩) := by
        rcases hed ⟨i, by omega⟩ with ⟨hr, hp⟩
        exact ⟨ed ⟨i, by omega⟩, hr, hp⟩
      have hres := GraphWalk.cons hstep h1
      have hidx : (⟨i + 1 + d', by omega⟩ : Fin (L + 1)) = ⟨i + (d' + 1), by omega⟩ :=
        Fin.ext (by dsimp; omega)
      rw [hidx] at hres
      exact hres
  -- Show w is injective by minimality of L
  have hw_inj : Function.Injective w := by
    intro i j hij
    by_cases hval : i.val = j.val
    · exact Fin.ext hval
    · exfalso
      have hcut : ∀ (a b : Fin (L + 1)), a.val < b.val → w a = w b → False := by
        intro a b hab heq
        have h1 : GraphWalk P t a.val u (w a) := by
          have := hsubwalk a.val 0 (by have := a.isLt; omega)
          have h0 : (⟨0, by omega⟩ : Fin (L + 1)) = ⟨0, Nat.zero_lt_succ L⟩ := rfl
          have ha' : (⟨0 + a.val, by omega⟩ : Fin (L + 1)) = a := Fin.ext (by dsimp; omega)
          rw [h0, hw0, ha'] at this; exact this
        have h2 : GraphWalk P t (L - b.val) (w b) v := by
          have := hsubwalk (L - b.val) b.val (by have := b.isLt; omega)
          have hb' : (⟨b.val, by omega⟩ : Fin (L + 1)) = b := Fin.ext rfl
          have hL' : (⟨b.val + (L - b.val), by omega⟩ : Fin (L + 1)) = ⟨L, Nat.lt_succ_self L⟩ :=
            Fin.ext (by dsimp; have := b.isLt; omega)
          rw [hb', hL', hwL] at this; exact this
        rw [← heq] at h2
        have hshort := graphWalk_trans h1 h2
        exact hmin (a.val + (L - b.val)) (by have := b.isLt; omega) hshort
      have hlt : i.val < j.val ∨ j.val < i.val := by omega
      rcases hlt with h | h
      · exact hcut i j h hij
      · exact hcut j i h hij.symm
  -- From injectivity of w, deduce injectivity of ed
  have hed_inj : Function.Injective ed := by
    intro s1 s2 heq
    have hP : P (ed s1) = P (ed s2) := congrArg P heq
    have h1 := (hed s1).2
    have h2 := (hed s2).2
    rw [hP] at h1
    have hneq_fin : ∀ (a b : Fin (L + 1)), w a = w b → a.val = b.val := fun a b h =>
      congrArg Fin.val (hw_inj h)
    rcases h1 with ⟨ha1, hb1⟩ | ⟨ha1, hb1⟩ <;> rcases h2 with ⟨ha2, hb2⟩ | ⟨ha2, hb2⟩
    · have := hneq_fin _ _ (ha1.symm.trans ha2); dsimp at this; exact Fin.ext this
    · have hA := hneq_fin _ _ (ha1.symm.trans ha2); dsimp at hA
      have hB := hneq_fin _ _ (hb1.symm.trans hb2); dsimp at hB; omega
    · have hA := hneq_fin _ _ (ha1.symm.trans ha2); dsimp at hA
      have hB := hneq_fin _ _ (hb1.symm.trans hb2); dsimp at hB; omega
    · have := hneq_fin _ _ (ha1.symm.trans ha2); dsimp at this; exact Fin.ext (by omega)
  exact ⟨L, w, ed, hw0, hwL, hw_inj, hed_inj, hed⟩

/-- A shattered family `P : Fin E → Pair n` cannot contain a cycle (no edge `r` connects
vertices already reachable via edges `< r`). -/
private theorem shattered_acyclic {n E : Nat} {S : Perm n → Prop}
    {P : Fin E → Pair n} (hPinj : Function.Injective P) (hshat : IsShattered S P)
    (r : Fin E) : ¬ ReachPrefix P r.val (P r).fst (P r).snd := by
  intro hreach
  rcases min_walk_simple_path P hPinj r.val hreach with ⟨L, w, ed, hw0, hwL, _, hed_inj, hed⟩
  -- Explicit finder returning the unique s with ed s = e when it exists
  let findEdge : (k : Nat) → k ≤ L → Fin E → Option (Fin L) := fun k =>
    Nat.rec (fun _ _ => none)
      (fun j ih hj e => if ed ⟨j, hj⟩ = e then some ⟨j, hj⟩ else ih (Nat.le_of_lt hj) e) k
  have hfind_spec : ∀ (k : Nat) (hk : k ≤ L) (e : Fin E) (s : Fin L),
      findEdge k hk e = some s → ed s = e := by
    intro k
    induction k with
    | zero => intro _ _ _ h; cases h
    | succ j ih =>
      intro hj e s h
      dsimp [findEdge] at h
      by_cases heq : ed ⟨j, hj⟩ = e
      · simp only [heq, ite_true] at h
        injection h with hs; rw [← hs]; exact heq
      · simp only [heq, ite_false] at h
        exact ih (Nat.le_of_lt hj) e s h
  have hfind_hit : ∀ (k : Nat) (hk : k ≤ L) (s : Fin L), s.val < k →
      findEdge k hk (ed s) = some s := by
    intro k
    induction k with
    | zero => intro _ s hs; exact absurd hs (Nat.not_lt_zero _)
    | succ j ih =>
      intro hj s hs
      dsimp [findEdge]
      by_cases heq : ed ⟨j, hj⟩ = ed s
      · simp only [heq, ite_true]
        congr 1; exact hed_inj heq
      · simp only [heq, ite_false]
        have hne : s.val ≠ j := by
          intro hv; apply heq; congr 1; exact Fin.ext hv.symm
        exact ih (Nat.le_of_lt hj) s (by omega)
  let pattern : Fin E → Bool := fun e =>
    if e = r then false
    else
      match findEdge L (Nat.le_refl L) e with
      | some s => decide ((P (ed s)).fst = w ⟨s.val, Nat.lt_trans s.isLt (Nat.lt_succ_self L)⟩)
      | none => true
  rcases hshat pattern with ⟨σ, _, hmatch⟩
  -- Edge r gives σ.inv (P r).snd < σ.inv (P r).fst
  have hr_neg : σ.inv (P r).snd < σ.inv (P r).fst := by
    have hm := hmatch r
    have hpr : pattern r = false := by simp [pattern]
    rw [hpr] at hm
    have hnotpos : signVec σ (P r) ≠ Sign.pos := fun hp => by
      have := hm.mp hp; cases this
    unfold signVec at hnotpos
    by_cases hlt : σ.inv (P r).fst < σ.inv (P r).snd
    · simp [hlt] at hnotpos
    · have hne : σ.inv (P r).fst ≠ σ.inv (P r).snd := fun heq => by
        have := congrArg Fin.val (σ.inv_inj heq); have := (P r).lt; omega
      have hnev : (σ.inv (P r).fst).val ≠ (σ.inv (P r).snd).val := fun hv => hne (Fin.ext hv)
      change ¬ ((σ.inv (P r).fst).val < (σ.inv (P r).snd).val) at hlt
      change (σ.inv (P r).snd).val < (σ.inv (P r).fst).val
      omega
  -- Along the walk w, σ.inv (w s) < σ.inv (w (s + 1)) for every s < L
  have hwalk_inc : ∀ s : Fin L,
      (σ.inv (w ⟨s.val, Nat.lt_trans s.isLt (Nat.lt_succ_self L)⟩)).val <
      (σ.inv (w ⟨s.val + 1, Nat.succ_lt_succ s.isLt⟩)).val := by
    intro s
    rcases hed s with ⟨hlt_r, hp⟩
    have hne_r : ed s ≠ r := by intro h; have := congrArg Fin.val h; omega
    have hpat : pattern (ed s) =
        decide ((P (ed s)).fst = w ⟨s.val, Nat.lt_trans s.isLt (Nat.lt_succ_self L)⟩) := by
      dsimp [pattern]
      simp only [hne_r, ite_false]
      rw [hfind_hit L (Nat.le_refl L) s s.isLt]
    have hm := hmatch (ed s)
    rw [hpat] at hm
    rcases hp with ⟨hf, hs⟩ | ⟨hf, hs⟩
    · have ht : decide ((P (ed s)).fst = w ⟨s.val, Nat.lt_trans s.isLt (Nat.lt_succ_self L)⟩) = true := by
        simp [hf]
      have hpos := hm.mpr ht
      unfold signVec at hpos
      rw [hf, hs] at hpos
      by_cases h : σ.inv (w ⟨s.val, Nat.lt_trans s.isLt (Nat.lt_succ_self L)⟩) <
          σ.inv (w ⟨s.val + 1, Nat.succ_lt_succ s.isLt⟩)
      · exact h
      · simp [h] at hpos
    · have hne_endpoints : (P (ed s)).fst ≠ w ⟨s.val, Nat.lt_trans s.isLt (Nat.lt_succ_self L)⟩ := by
        rw [hf, ← hs]
        intro heq; have := congrArg Fin.val heq; have := (P (ed s)).lt; omega
      have hfls : decide ((P (ed s)).fst = w ⟨s.val, Nat.lt_trans s.isLt (Nat.lt_succ_self L)⟩) = false := by
        simp [hne_endpoints]
      rw [hfls] at hm
      have hnotpos : signVec σ (P (ed s)) ≠ Sign.pos := fun h => by
        have := hm.mp h; cases this
      unfold signVec at hnotpos
      rw [hf, hs] at hnotpos
      by_cases h : σ.inv (w ⟨s.val + 1, Nat.succ_lt_succ s.isLt⟩) <
          σ.inv (w ⟨s.val, Nat.lt_trans s.isLt (Nat.lt_succ_self L)⟩)
      · simp [h] at hnotpos
      · have hne : σ.inv (w ⟨s.val + 1, Nat.succ_lt_succ s.isLt⟩) ≠
            σ.inv (w ⟨s.val, Nat.lt_trans s.isLt (Nat.lt_succ_self L)⟩) := by
          intro heq
          have h1 := σ.inv_inj heq
          rw [← hf, ← hs] at h1
          have := congrArg Fin.val h1; have := (P (ed s)).lt; omega
        have hnev : (σ.inv (w ⟨s.val + 1, Nat.succ_lt_succ s.isLt⟩)).val ≠
            (σ.inv (w ⟨s.val, Nat.lt_trans s.isLt (Nat.lt_succ_self L)⟩)).val :=
          fun hv => hne (Fin.ext hv)
        change ¬ ((σ.inv (w ⟨s.val + 1, Nat.succ_lt_succ s.isLt⟩)).val <
            (σ.inv (w ⟨s.val, Nat.lt_trans s.isLt (Nat.lt_succ_self L)⟩)).val) at h
        omega
  -- By induction along w, (σ.inv u).val ≤ (σ.inv v).val
  have hle_uv : ∀ (k : Nat) (hk : k ≤ L),
      (σ.inv (w ⟨0, Nat.zero_lt_succ L⟩)).val ≤ (σ.inv (w ⟨k, by omega⟩)).val := by
    intro k
    induction k with
    | zero => intro _; exact Nat.le_refl _
    | succ k ih =>
      intro hk
      have h1 := ih (Nat.le_of_lt hk)
      have h2 := hwalk_inc ⟨k, hk⟩
      dsimp at h2
      omega
  have hfinal := hle_uv L (Nat.le_refl L)
  rw [hw0, hwL] at hfinal
  change (σ.inv (P r).snd).val < (σ.inv (P r).fst).val at hr_neg
  omega

/-- `v` is the least vertex in its component using the edges of `P` indexed below `t`. -/
private noncomputable def isCompRep {n E : Nat} (P : Fin E → Pair n) (t : Nat) (v : Fin n) : Prop :=
  ∀ u : Fin n, u.val < v.val → ¬ ReachPrefix P t u v

attribute [local instance] Classical.propDecidable

/-- Number of connected components of the prefix subgraph with `t` edges. -/
private noncomputable def numComp {n E : Nat} (P : Fin E → Pair n) (t : Nat) : Nat :=
  sumFin n (fun v => if isCompRep P t v then 1 else 0)

/-- Adding an edge between two distinct components decreases `numComp` by 1. -/
private theorem numComp_step {n E : Nat} (P : Fin E → Pair n) (t : Nat) (ht : t < E)
    (hacyc : ¬ ReachPrefix P t (P ⟨t, ht⟩).fst (P ⟨t, ht⟩).snd) :
    numComp P (t + 1) + 1 = numComp P t := by
  let a := (P ⟨t, ht⟩).fst
  let b := (P ⟨t, ht⟩).snd
  -- ReachPrefix P (t + 1) x y ↔ ReachPrefix P t x y ∨ (Reach t x a ∧ Reach t b y) ∨ (Reach t x b ∧ Reach t a y)
  have hreach_succ : ∀ x y : Fin n,
      ReachPrefix P (t + 1) x y ↔
        ReachPrefix P t x y ∨
        (ReachPrefix P t x a ∧ ReachPrefix P t b y) ∨
        (ReachPrefix P t x b ∧ ReachPrefix P t a y) := by
    intro x y
    constructor
    · rintro ⟨L, hw⟩
      induction hw with
      | nil x => exact Or.inl (reachPrefix_refl P t x)
      | @cons L' u' w' v' hadj _ ih =>
        rcases hadj with ⟨r, hr, hp⟩
        by_cases hrt : r.val < t
        · have huv : ReachPrefix P t u' w' := ⟨1, GraphWalk.cons ⟨r, hrt, hp⟩ (GraphWalk.nil w')⟩
          rcases ih with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact Or.inl (reachPrefix_trans huv h)
          · exact Or.inr (Or.inl ⟨reachPrefix_trans huv h1, h2⟩)
          · exact Or.inr (Or.inr ⟨reachPrefix_trans huv h1, h2⟩)
        · have hr_eq : r = ⟨t, ht⟩ := Fin.ext (by dsimp; omega)
          subst hr_eq
          rcases hp with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · -- u' = a, w' = b
            have hu : u' = a := h1.symm
            have hw' : w' = b := h2.symm
            subst hu; subst hw'
            rcases ih with h | ⟨_, h2⟩ | ⟨h1, h2⟩
            · exact Or.inr (Or.inl ⟨reachPrefix_refl P t a, h⟩)
            · exact Or.inr (Or.inl ⟨reachPrefix_refl P t a, h2⟩)
            · exact Or.inl h2
          · -- u' = b, w' = a
            have hu : u' = b := h2.symm
            have hw' : w' = a := h1.symm
            subst hu; subst hw'
            rcases ih with h | ⟨h1, h2⟩ | ⟨_, h2⟩
            · exact Or.inr (Or.inr ⟨reachPrefix_refl P t b, h⟩)
            · exact Or.inl h2
            · exact Or.inr (Or.inr ⟨reachPrefix_refl P t b, h2⟩)
    · rintro (h | ⟨h1, h2⟩ | ⟨h1, h2⟩)
      · rcases h with ⟨L, hw⟩; exact ⟨L, graphWalk_mono (Nat.le_succ t) hw⟩
      · rcases h1 with ⟨L1, hw1⟩; rcases h2 with ⟨L2, hw2⟩
        have hab : AdjPrefix P (t + 1) a b := ⟨⟨t, ht⟩, Nat.lt_succ_self t, Or.inl ⟨rfl, rfl⟩⟩
        exact ⟨L1 + (L2 + 1), graphWalk_trans (graphWalk_mono (Nat.le_succ t) hw1)
          (GraphWalk.cons hab (graphWalk_mono (Nat.le_succ t) hw2))⟩
      · rcases h1 with ⟨L1, hw1⟩; rcases h2 with ⟨L2, hw2⟩
        have hba : AdjPrefix P (t + 1) b a := ⟨⟨t, ht⟩, Nat.lt_succ_self t, Or.inr ⟨rfl, rfl⟩⟩
        exact ⟨L1 + (L2 + 1), graphWalk_trans (graphWalk_mono (Nat.le_succ t) hw1)
          (GraphWalk.cons hba (graphWalk_mono (Nat.le_succ t) hw2))⟩
  -- Find the minimum representative of a's component and b's component in ReachPrefix P t
  have hex_min_rep : ∀ z : Fin n, ∃ m : Fin n, ReachPrefix P t m z ∧ isCompRep P t m ∧
      ∀ u : Fin n, ReachPrefix P t u z → m.val ≤ u.val := by
    intro z
    rcases exists_min_nat (fun k => ∃ hk : k < n, ReachPrefix P t ⟨k, hk⟩ z)
      ⟨z.val, z.isLt, reachPrefix_refl P t z⟩ with ⟨k, ⟨hk, hkz⟩, hmin⟩
    refine ⟨⟨k, hk⟩, hkz, ?_, ?_⟩
    · intro u hu hreach
      exact hmin u.val hu ⟨u.isLt, reachPrefix_trans hreach hkz⟩
    · intro u huz
      by_cases hlt : u.val < k
      · exact absurd ⟨u.isLt, huz⟩ (hmin u.val hlt)
      · dsimp; omega
  rcases hex_min_rep a with ⟨ma, hma_reach, hma_rep, hma_min⟩
  rcases hex_min_rep b with ⟨mb, hmb_reach, hmb_rep, hmb_min⟩
  have hma_ne_mb : ma ≠ mb := by
    intro heq; subst heq
    exact hacyc (reachPrefix_trans (reachPrefix_symm hma_reach) hmb_reach)
  -- Let hi = max(ma, mb) and lo = min(ma, mb): hi is the UNIQUE vertex that stops being a rep!
  let hi : Fin n := if ma.val < mb.val then mb else ma
  let lo : Fin n := if ma.val < mb.val then ma else mb
  have hlo_lt_hi : lo.val < hi.val := by
    dsimp [lo, hi]
    have hne : ma.val ≠ mb.val := fun hv => hma_ne_mb (Fin.ext hv)
    by_cases h : ma.val < mb.val <;> simp [h] <;> omega
  have hhi_rep_t : isCompRep P t hi := by
    dsimp [hi]; by_cases h : ma.val < mb.val <;> simp [h, hma_rep, hmb_rep]
  have hhi_not_rep_s : ¬ isCompRep P (t + 1) hi := by
    intro hrep
    apply hrep lo hlo_lt_hi
    rw [hreach_succ]
    dsimp [lo, hi]
    by_cases h : ma.val < mb.val
    · simp only [h, ite_true]
      exact Or.inr (Or.inl ⟨hma_reach, reachPrefix_symm hmb_reach⟩)
    · simp only [h, ite_false]
      exact Or.inr (Or.inr ⟨hmb_reach, reachPrefix_symm hma_reach⟩)
  have hother_iff : ∀ v : Fin n, v ≠ hi → (isCompRep P (t + 1) v ↔ isCompRep P t v) := by
    intro v hv
    constructor
    · intro hrep u hu hreach
      exact hrep u hu ((hreach_succ u v).mpr (Or.inl hreach))
    · intro hrep u hu hreach
      rcases (hreach_succ u v).mp hreach with h1 | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact hrep u hu h1
      · -- u ~ a, b ~ v; so v's min rep is mb (since v is a rep in t, v = mb!), and u ≥ ma
        have hv_eq_mb : v = mb := by
          have hle1 : mb.val ≤ v.val := hmb_min v (reachPrefix_symm h2)
          by_cases hlt : mb.val < v.val
          · exact absurd (reachPrefix_trans hmb_reach h2) (hrep mb hlt)
          · exact Fin.ext (by omega)
        have hle_ma : ma.val ≤ u.val := hma_min u h1
        have hlt_ab : ma.val < mb.val := by rw [← hv_eq_mb]; omega
        apply hv; dsimp [hi]; simp [hlt_ab, hv_eq_mb]
      · -- u ~ b, a ~ v; so v = ma and u ≥ mb
        have hv_eq_ma : v = ma := by
          have hle1 : ma.val ≤ v.val := hma_min v (reachPrefix_symm h2)
          by_cases hlt : ma.val < v.val
          · exact absurd (reachPrefix_trans hma_reach h2) (hrep ma hlt)
          · exact Fin.ext (by omega)
        have hle_mb : mb.val ≤ u.val := hmb_min u h1
        have hlt_ba : ¬ (ma.val < mb.val) := by rw [← hv_eq_ma]; omega
        apply hv; dsimp [hi]; simp [hlt_ba, hv_eq_ma]
  -- Apply sumFin_update at hi!
  have hupd := sumFin_update (fun v : Fin n => if isCompRep P t v then 1 else 0) hi 0
  have hhi_val : (if isCompRep P t hi then (1 : Nat) else 0) = 1 := by simp [hhi_rep_t]
  have hcongr : numComp P (t + 1) =
      sumFin n (fun v : Fin n => if v = hi then 0 else if isCompRep P t v then 1 else 0) := by
    unfold numComp
    apply sumFin_congr
    intro v
    by_cases hv : v = hi
    · subst hv; simp [hhi_not_rep_s]
    · simp only [hv, ite_false]
      by_cases hr : isCompRep P t v
      · have hr' : isCompRep P (t + 1) v := (hother_iff v hv).mpr hr
        simp [hr, hr']
      · have hr' : ¬ isCompRep P (t + 1) v := fun h => hr ((hother_iff v hv).mp h)
        simp [hr, hr']
  unfold numComp at hcongr ⊢
  rw [hcongr]
  omega

/-- An acyclic graph on `n` vertices with `t` edges is 2-colorable. -/
private theorem acyclic_two_colorable {n E : Nat} (P : Fin E → Pair n) :
    ∀ (t : Nat), t ≤ E →
      (∀ r : Fin E, r.val < t → ¬ ReachPrefix P r.val (P r).fst (P r).snd) →
      ∃ col : Fin n → Bool, ∀ r : Fin E, r.val < t → col (P r).fst ≠ col (P r).snd := by
  intro t
  induction t with
  | zero =>
    intro _ _
    exact ⟨fun _ => false, fun r hr => absurd hr (Nat.not_lt_zero _)⟩
  | succ t ih =>
    intro ht hacyc
    rcases ih (Nat.le_of_lt ht) (fun r hr => hacyc r (Nat.lt_trans hr (Nat.lt_succ_self t))) with ⟨col, hcol⟩
    let a := (P ⟨t, ht⟩).fst
    let b := (P ⟨t, ht⟩).snd
    let col' : Fin n → Bool := fun v =>
      if col a = col b ∧ ReachPrefix P t b v then !(col v) else col v
    refine ⟨col', ?_⟩
    intro r hr
    by_cases hrt : r.val < t
    · have hrcol := hcol r hrt
      -- Either both endpoints of P r are reachable from b in t, or neither is!
      have hedge : ReachPrefix P t (P r).fst (P r).snd :=
        ⟨1, GraphWalk.cons ⟨r, hrt, Or.inl ⟨rfl, rfl⟩⟩ (GraphWalk.nil _)⟩
      have hiff : ReachPrefix P t b (P r).fst ↔ ReachPrefix P t b (P r).snd :=
        ⟨fun h => reachPrefix_trans h hedge, fun h => reachPrefix_trans h (reachPrefix_symm hedge)⟩
      dsimp [col']
      by_cases hcond : col a = col b ∧ ReachPrefix P t b (P r).fst
      · have hcond2 : col a = col b ∧ ReachPrefix P t b (P r).snd := ⟨hcond.1, hiff.mp hcond.2⟩
        simp only [hcond, hcond2]
        cases h1 : col (P r).fst <;> cases h2 : col (P r).snd <;> simp [h1, h2] at hrcol ⊢
      · have hcond2 : ¬ (col a = col b ∧ ReachPrefix P t b (P r).snd) :=
          fun ⟨hc, hr2⟩ => hcond ⟨hc, hiff.mpr hr2⟩
        simp only [hcond, hcond2, ite_false]
        exact hrcol
    · have hr_eq : r = ⟨t, ht⟩ := Fin.ext (by dsimp; omega)
      subst hr_eq
      change col' a ≠ col' b
      have hnot_ba : ¬ ReachPrefix P t b a := fun h => hacyc ⟨t, ht⟩ (Nat.lt_succ_self t) (reachPrefix_symm h)
      have hbb : ReachPrefix P t b b := reachPrefix_refl P t b
      dsimp [col']
      by_cases heq : col a = col b
      · simp [heq, hnot_ba, hbb]
      · simp [heq]

private theorem walk_color_parity {n E : Nat} {P : Fin E → Pair n} {t : Nat}
    {col : Fin n → Bool} (hcol : ∀ r : Fin E, r.val < t → col (P r).fst ≠ col (P r).snd)
    {L : Nat} {u v : Fin n} (hw : GraphWalk P t L u v) :
    col v = (if L % 2 = 0 then col u else !(col u)) := by
  induction hw with
  | nil u => simp
  | @cons L' u' w' v' hadj _ ih =>
    rcases hadj with ⟨r, hr, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
    · have hne := hcol r hr
      rw [h1, h2] at hne
      have hcw : col w' = !(col u') := by
        cases hu : col u' <;> cases hw' : col w' <;> simp [hu, hw'] at hne ⊢
      rw [ih, hcw]
      by_cases hev : L' % 2 = 0
      · have hodd : (L' + 1) % 2 ≠ 0 := by omega
        simp [hev, hodd]
      · have hev' : (L' + 1) % 2 = 0 := by omega
        simp [hev, hev']
    · have hne := hcol r hr
      rw [h1, h2] at hne
      have hcw : col w' = !(col u') := by
        cases hu : col u' <;> cases hw' : col w' <;> simp [hu, hw'] at hne ⊢
      rw [ih, hcw]
      by_cases hev : L' % 2 = 0
      · have hodd : (L' + 1) % 2 ≠ 0 := by omega
        simp [hev, hodd]
      · have hev' : (L' + 1) % 2 = 0 := by omega
        simp [hev, hev']

private theorem vc_upper_bound (n m d : Nat)
    (hn : 4 ≤ n) (hm : 2 ≤ m) (_h2m : 2 * m ≤ n) (hd : d + 2 = n)
    (P : Fin (d + 1) → Pair n) (hPinj : Function.Injective P) :
    ¬ IsShattered (InWindow n m) P := by
  intro hshat
  have hacyc : ∀ r : Fin (d + 1), ¬ ReachPrefix P r.val (P r).fst (P r).snd :=
    fun r => shattered_acyclic hPinj hshat r
  -- Connectedness: numComp P (d + 1) = 1
  have hcomp0 : numComp P 0 = n := by
    unfold numComp
    have hall : ∀ v : Fin n, isCompRep P 0 v := by
      intro v u hu ⟨L, hw⟩
      cases hw with
      | nil _ => exact Nat.lt_irrefl _ hu
      | cons hadj _ =>
        rcases hadj with ⟨_, hr, _⟩
        exact absurd hr (Nat.not_lt_zero _)
    have hcongr : sumFin n (fun v : Fin n => if isCompRep P 0 v then 1 else 0) =
        sumFin n (fun _ => 1) := by
      apply sumFin_congr; intro v; simp [hall v]
    rw [hcongr, sumFin_const, Nat.mul_one]
  have hcomp_t : ∀ (t : Nat), t ≤ d + 1 → numComp P t + t = n := by
    intro t
    induction t with
    | zero => intro _; simpa using hcomp0
    | succ t ih =>
      intro ht
      have h1 := ih (Nat.le_of_lt ht)
      have h2 := numComp_step P t ht (hacyc ⟨t, ht⟩)
      omega
  have hcomp_full : numComp P (d + 1) = 1 := by
    have := hcomp_t (d + 1) (Nat.le_refl _); omega
  -- Every vertex is reachable from 0 (hence from x = n - 1) in P
  have hconn0 : ∀ v : Fin n, ReachPrefix P (d + 1) ⟨0, by omega⟩ v := by
    -- Only vertex 0 can be a compRep (since 0 is always a compRep and numComp = 1)
    have hrep0 : isCompRep P (d + 1) ⟨0, by omega⟩ := fun u hu _ => by dsimp at hu; omega
    have hno_other_rep : ∀ v : Fin n, v.val ≠ 0 → ¬ isCompRep P (d + 1) v := by
      intro v hv hrepv
      have hne0 : v ≠ ⟨0, by omega⟩ := fun h => hv (congrArg Fin.val h)
      have hge2 : 2 ≤ numComp P (d + 1) := by
        unfold numComp
        have h1 : sumFin n (fun u : Fin n =>
            if u = ⟨0, by omega⟩ ∨ u = v then 1 else 0) ≤
            sumFin n (fun u : Fin n => if isCompRep P (d + 1) u then 1 else 0) := by
          apply sumFin_le
          intro u
          by_cases h : u = ⟨0, by omega⟩ ∨ u = v
          · rcases h with rfl | rfl <;> simp [hrep0, hrepv]
          · simp [h]
        have h2 : sumFin n (fun u : Fin n => if u = ⟨0, by omega⟩ ∨ u = v then 1 else 0) = 2 := by
          have hupd := sumFin_update (fun u : Fin n => if u = ⟨0, by omega⟩ then 1 else 0) v 1
          have hsing := sumFin_single (⟨0, by omega⟩ : Fin n) 1
          have hv0 : (if v = ⟨0, by omega⟩ then (1 : Nat) else 0) = 0 := by simp [hne0]
          have hcongr : sumFin n (fun u : Fin n => if u = ⟨0, by omega⟩ ∨ u = v then 1 else 0) =
              sumFin n (fun u : Fin n => if u = v then 1 else if u = ⟨0, by omega⟩ then 1 else 0) := by
            apply sumFin_congr; intro u
            by_cases huv : u = v
            · subst huv; simp
            · simp [huv]
          rw [hcongr]; omega
        omega
      omega
    -- Strong induction on v.val: every v is reachable from 0
    intro v
    suffices ∀ (k : Nat) (hk : k < n), ReachPrefix P (d + 1) ⟨0, by omega⟩ ⟨k, hk⟩ by
      exact this v.val v.isLt
    intro k
    induction k using Nat.strongRecOn with
    | ind k ih =>
      intro hk
      by_cases hk0 : k = 0
      · subst hk0; exact reachPrefix_refl P (d + 1) _
      · have hnotrep := hno_other_rep ⟨k, hk⟩ hk0
        -- Since ¬ isCompRep P (d+1) ⟨k, hk⟩, there exists u < k reachable to ⟨k, hk⟩
        have hex : ∃ u : Fin n, u.val < k ∧ ReachPrefix P (d + 1) u ⟨k, hk⟩ := by
          by_cases h : ∃ u : Fin n, u.val < k ∧ ReachPrefix P (d + 1) u ⟨k, hk⟩
          · exact h
          · exfalso; apply hnotrep; intro u hu hreach; exact h ⟨u, hu, hreach⟩
        rcases hex with ⟨u, hu, hreach⟩
        exact reachPrefix_trans (ih u.val hu u.isLt) hreach
  let x : Fin n := ⟨n - 1, by omega⟩
  have hconnX : ∀ v : Fin n, ReachPrefix P (d + 1) x v := fun v =>
    reachPrefix_trans (reachPrefix_symm (hconn0 x)) (hconn0 v)
  -- 2-coloring of P
  rcases acyclic_two_colorable P (d + 1) (Nat.le_refl _) (fun r _ => hacyc r) with ⟨col, hcol⟩
  -- Shortest-walk distance from x to each vertex v
  have hdist_ex : ∀ v : Fin n, ∃ L : Nat, GraphWalk P (d + 1) L x v ∧
      ∀ L' : Nat, L' < L → ¬ GraphWalk P (d + 1) L' x v :=
    fun v => exists_min_nat (fun L => GraphWalk P (d + 1) L x v) (hconnX v)
  let dist : Fin n → Nat := fun v => Classical.choose (hdist_ex v)
  have hdist_walk : ∀ v : Fin n, GraphWalk P (d + 1) (dist v) x v :=
    fun v => (Classical.choose_spec (hdist_ex v)).1
  have hdist_min : ∀ v : Fin n, ∀ L' : Nat, L' < dist v → ¬ GraphWalk P (d + 1) L' x v :=
    fun v => (Classical.choose_spec (hdist_ex v)).2
  -- Key property from 2-colorability: every edge connects vertices of distinct distances from x!
  have hdist_ne : ∀ r : Fin (d + 1), dist (P r).fst ≠ dist (P r).snd := by
    intro r heq
    have h1 := walk_color_parity hcol (hdist_walk (P r).fst)
    have h2 := walk_color_parity hcol (hdist_walk (P r).snd)
    rw [heq] at h1
    exact hcol r r.isLt (h1.trans h2.symm)
  -- Orient every edge away from x: smaller dist before larger dist!
  let pattern : Fin (d + 1) → Bool := fun r => decide (dist (P r).fst < dist (P r).snd)
  rcases hshat pattern with ⟨σ, hσ_win, hmatch⟩
  -- Every edge r = {u, v} with dist u < dist v has σ.inv u < σ.inv v
  have hedge_ord : ∀ (r : Fin (d + 1)) (u v : Fin n),
      (((P r).fst = u ∧ (P r).snd = v) ∨ ((P r).fst = v ∧ (P r).snd = u)) →
      dist u < dist v → (σ.inv u).val < (σ.inv v).val := by
    intro r u v hp hlt
    have hm := hmatch r
    rcases hp with ⟨hf, hs⟩ | ⟨hf, hs⟩
    · have ht : pattern r = true := by dsimp [pattern]; rw [hf, hs]; simp [hlt]
      have hpos := hm.mpr ht
      unfold signVec at hpos; rw [hf, hs] at hpos
      by_cases h : σ.inv u < σ.inv v
      · exact h
      · simp [h] at hpos
    · have hnot : ¬ (dist (P r).fst < dist (P r).snd) := by rw [hf, hs]; omega
      have hfls : pattern r = false := by dsimp [pattern]; simp [hnot]
      rw [hfls] at hm
      have hnotpos : signVec σ (P r) ≠ Sign.pos := fun h => by
        have := hm.mp h; cases this
      unfold signVec at hnotpos; rw [hf, hs] at hnotpos
      by_cases h : σ.inv v < σ.inv u
      · simp [h] at hnotpos
      · have hne : σ.inv v ≠ σ.inv u := fun heq => by
          have := σ.inv_inj heq; rw [← hf, ← hs] at this
          have := congrArg Fin.val this; have := (P r).lt; omega
        have hnev : (σ.inv v).val ≠ (σ.inv u).val := fun hv => hne (Fin.ext hv)
        change ¬ ((σ.inv v).val < (σ.inv u).val) at h
        omega
  -- By strong induction on dist v: for every v ≠ x, (σ.inv x).val < (σ.inv v).val!
  have hx_first : ∀ (k : Nat) (v : Fin n), dist v = k → v ≠ x →
      (σ.inv x).val < (σ.inv v).val := by
    intro k
    induction k using Nat.strongRecOn with
    | ind k ih =>
      intro v hv hne
      have hw := hdist_walk v
      rw [hv] at hw
      -- Reverse the shortest walk to peel the last step (w -> v)
      have hw_rev := graphWalk_symm hw
      cases hw_rev with
      | nil _ => exact absurd rfl hne
      | @cons L' _ w _ hadj hw_rest =>
        have hwx : GraphWalk P (d + 1) L' x w := graphWalk_symm hw_rest
        -- Since hwx has length L' < L' + 1 = dist v, dist w ≤ L' < dist v!
        have hdw_le : dist w ≤ L' := by
          by_cases h : dist w ≤ L'
          · exact h
          · exact absurd hwx (hdist_min w L' (by omega))
        rcases hadj with ⟨r, _, hp⟩
        have hstep : (σ.inv w).val < (σ.inv v).val :=
          hedge_ord r w v (by rcases hp with ⟨a, b⟩ | ⟨a, b⟩; exact Or.inr ⟨a, b⟩; exact Or.inl ⟨a, b⟩)
            (by omega)
        by_cases hwx_eq : w = x
        · rw [hwx_eq] at hstep; exact hstep
        · have hprev := ih (dist w) (by omega) w rfl hwx_eq
          omega
  -- Therefore σ.inv x = 0, contradicting m ≥ 2!
  have hx_pos : (σ.inv x).val = 0 := by
    by_cases h0 : (σ.inv x).val = 0
    · exact h0
    · exfalso
      let y := σ.toFun ⟨0, by omega⟩
      have hyx : y ≠ x := by
        intro heq; apply h0
        have := congrArg σ.inv heq; rw [σ.left_inv] at this
        exact (congrArg Fin.val this).symm
      have hlt := hx_first (dist y) y rfl hyx
      dsimp [y] at hlt; rw [σ.left_inv] at hlt; dsimp at hlt; omega
  have hwin := hσ_win x (by dsimp [x]; omega)
  omega

/-- **Claim 3:** For `n ≥ 4`, `2 ≤ m`, `2 * m ≤ n`, the VC dimension of `T_{W(n, m)}`
is exactly `d = n - 2`: some `d` pairs are shattered, and no `d + 1` distinct pairs are. -/
theorem claim3_vc_dimension_eq (n m d : Nat)
    (hn : 4 ≤ n) (hm : 2 ≤ m) (h2m : 2 * m ≤ n) (hd : d + 2 = n) :
    (∃ P : Fin d → Pair n, Function.Injective P ∧ IsShattered (InWindow n m) P) ∧
    (∀ P : Fin (d + 1) → Pair n, Function.Injective P → ¬ IsShattered (InWindow n m) P) :=
  ⟨vc_lower_bound n m d hm h2m hd, vc_upper_bound n m d hn hm h2m hd⟩

end SweepAcycloid
