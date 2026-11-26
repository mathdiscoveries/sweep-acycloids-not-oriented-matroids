/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Authors: Tyler B. Hughes
-/
module

public import SweepAcycloid.PermBase

/-!
# Point-Configuration Realizability for `m = 1` and `m = 2` (Claim 8)

Proves `claim8_realizable_m1_m2_impl` in pure core Lean 4 over every linearly ordered
commutative ring `R` with `0 < 1` (encompassing `ℤ`, `ℚ`, and `ℝ`):
- `m = 1`: standard simplex vertices `0, e_1, ..., e_{n-1}` in `R^(n-1)`.
- `m = 2`: scaled simplex `0, (n - 1) e_1, ..., (n - 1) e_{n-2}` together with the
  interior barycenter `(1, ..., 1)` in `R^(n-2)`, using the explicit integer direction
  formula cancelling `-M q` and `+M p` identically.
-/

@[expose] public section

namespace SweepAcycloid

/-! ### Basic Ring and Order Arithmetic for `LinearOrderedCommRing` -/

private theorem lor_add_zero {R : Type} (ord : LinearOrderedCommRing R) (a : R) :
    ord.add a ord.zero = a := by
  rw [ord.add_comm, ord.zero_add]

private theorem lor_add_right_neg {R : Type} (ord : LinearOrderedCommRing R) (a : R) :
    ord.add a (ord.neg a) = ord.zero := by
  rw [ord.add_comm, ord.add_left_neg]

private theorem lor_mul_one {R : Type} (ord : LinearOrderedCommRing R) (a : R) :
    ord.mul a ord.one = a := by
  rw [ord.mul_comm, ord.one_mul]

private theorem lor_right_distrib {R : Type} (ord : LinearOrderedCommRing R) (a b c : R) :
    ord.mul (ord.add a b) c = ord.add (ord.mul a c) (ord.mul b c) := by
  rw [ord.mul_comm, ord.left_distrib, ord.mul_comm c a, ord.mul_comm c b]

private theorem lor_add_left_cancel {R : Type} (ord : LinearOrderedCommRing R) {a b c : R}
    (h : ord.add c a = ord.add c b) : a = b := by
  have h1 := congrArg (ord.add (ord.neg c)) h
  rw [← ord.add_assoc, ← ord.add_assoc, ord.add_left_neg, ord.zero_add, ord.zero_add] at h1
  exact h1

private theorem lor_mul_zero {R : Type} (ord : LinearOrderedCommRing R) (a : R) :
    ord.mul a ord.zero = ord.zero := by
  have h : ord.add (ord.mul a ord.zero) (ord.mul a ord.zero) =
      ord.add (ord.mul a ord.zero) ord.zero := by
    rw [← ord.left_distrib, ord.zero_add, lor_add_zero]
  exact lor_add_left_cancel ord h

private theorem lor_zero_mul {R : Type} (ord : LinearOrderedCommRing R) (a : R) :
    ord.mul ord.zero a = ord.zero := by
  rw [ord.mul_comm, lor_mul_zero]

private theorem lor_neg_eq {R : Type} (ord : LinearOrderedCommRing R) {a b : R}
    (h : ord.add a b = ord.zero) : b = ord.neg a := by
  apply lor_add_left_cancel ord (c := a)
  rw [h, lor_add_right_neg]

private theorem lor_neg_add {R : Type} (ord : LinearOrderedCommRing R) (a b : R) :
    ord.neg (ord.add a b) = ord.add (ord.neg a) (ord.neg b) := by
  symm
  apply lor_neg_eq ord
  have h : ord.add (ord.add a b) (ord.add (ord.neg a) (ord.neg b)) =
      ord.add (ord.add a (ord.neg a)) (ord.add b (ord.neg b)) := by
    rw [ord.add_assoc, ← ord.add_assoc b, ord.add_comm b (ord.neg a),
      ord.add_assoc (ord.neg a) b, ← ord.add_assoc a]
  rw [h, lor_add_right_neg, lor_add_right_neg, ord.zero_add]

private theorem lor_neg_zero {R : Type} (ord : LinearOrderedCommRing R) :
    ord.neg ord.zero = ord.zero := by
  symm; apply lor_neg_eq ord; exact ord.zero_add ord.zero

private theorem lor_neg_neg {R : Type} (ord : LinearOrderedCommRing R) (a : R) :
    ord.neg (ord.neg a) = a := by
  symm; apply lor_neg_eq ord; exact ord.add_left_neg a

private theorem lor_mul_neg {R : Type} (ord : LinearOrderedCommRing R) (a b : R) :
    ord.mul a (ord.neg b) = ord.neg (ord.mul a b) := by
  apply lor_neg_eq ord
  rw [← ord.left_distrib, lor_add_right_neg, lor_mul_zero]

private theorem lor_neg_mul {R : Type} (ord : LinearOrderedCommRing R) (a b : R) :
    ord.mul (ord.neg a) b = ord.neg (ord.mul a b) := by
  rw [ord.mul_comm, lor_mul_neg, ord.mul_comm]

private theorem lor_add_lt_add_right {R : Type} (ord : LinearOrderedCommRing R) {a b : R}
    (h : ord.lt a b) (c : R) : ord.lt (ord.add a c) (ord.add b c) := by
  rw [ord.add_comm a c, ord.add_comm b c]
  exact ord.add_lt_add_left a b c h

private theorem lor_add_lt_add {R : Type} (ord : LinearOrderedCommRing R) {a b c d : R}
    (h1 : ord.lt a b) (h2 : ord.lt c d) : ord.lt (ord.add a c) (ord.add b d) :=
  ord.lt_trans _ _ _ (lor_add_lt_add_right ord h1 c) (ord.add_lt_add_left c d b h2)

private theorem lor_lt_of_add_lt_add_right {R : Type} (ord : LinearOrderedCommRing R) {a b c : R}
    (h : ord.lt (ord.add a c) (ord.add b c)) : ord.lt a b := by
  have h1 := lor_add_lt_add_right ord h (ord.neg c)
  rw [ord.add_assoc, ord.add_assoc, lor_add_right_neg, lor_add_zero, lor_add_zero] at h1
  exact h1

private theorem lor_lt_iff_add_neg {R : Type} (ord : LinearOrderedCommRing R) (a b c : R) :
    ord.lt (ord.add a c) (ord.add b c) ↔ ord.lt a b :=
  ⟨lor_lt_of_add_lt_add_right ord, fun h => lor_add_lt_add_right ord h c⟩

/-! ### Canonical `Nat` and `Int` Embeddings into `R` -/

private def ofNatR {R : Type} (ord : LinearOrderedCommRing R) : Nat → R
  | 0 => ord.zero
  | k + 1 => ord.add (ofNatR ord k) ord.one

private theorem ofNatR_add {R : Type} (ord : LinearOrderedCommRing R) (a b : Nat) :
    ofNatR ord (a + b) = ord.add (ofNatR ord a) (ofNatR ord b) := by
  induction b with
  | zero => simp [ofNatR, lor_add_zero]
  | succ b ih =>
    rw [Nat.add_succ, ofNatR, ofNatR, ih, ord.add_assoc]

private theorem ofNatR_mul {R : Type} (ord : LinearOrderedCommRing R) (a b : Nat) :
    ofNatR ord (a * b) = ord.mul (ofNatR ord a) (ofNatR ord b) := by
  induction b with
  | zero => simp [ofNatR, lor_mul_zero]
  | succ b ih =>
    rw [Nat.mul_succ, ofNatR_add, ofNatR, ord.left_distrib, ih, lor_mul_one]

private theorem ofNatR_pos {R : Type} (ord : LinearOrderedCommRing R) {k : Nat} (hk : 0 < k) :
    ord.lt ord.zero (ofNatR ord k) := by
  induction k with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero => simpa [ofNatR, ord.zero_add] using ord.zero_lt_one
    | succ k' =>
      have h1 := ih (Nat.zero_lt_succ k')
      have h2 := lor_add_lt_add ord h1 ord.zero_lt_one
      rw [ord.zero_add] at h2
      exact h2

private theorem ofNatR_lt_of_lt {R : Type} (ord : LinearOrderedCommRing R) {a b : Nat} (h : a < b) :
    ord.lt (ofNatR ord a) (ofNatR ord b) := by
  have heq : b = a + (b - a) := by omega
  rw [heq, ofNatR_add]
  have hpos := ofNatR_pos ord (k := b - a) (by omega)
  have h2 := ord.add_lt_add_left ord.zero (ofNatR ord (b - a)) (ofNatR ord a) hpos
  rwa [lor_add_zero] at h2

private def ofIntR {R : Type} (ord : LinearOrderedCommRing R) : Int → R
  | Int.ofNat n => ofNatR ord n
  | Int.negSucc n => ord.neg (ofNatR ord (n + 1))

private theorem ofIntR_neg {R : Type} (ord : LinearOrderedCommRing R) (z : Int) :
    ofIntR ord (-z) = ord.neg (ofIntR ord z) := by
  cases z with
  | ofNat n =>
    cases n with
    | zero => exact (lor_neg_zero ord).symm
    | succ k => rfl
  | negSucc n =>
    change ofNatR ord (n + 1) = ord.neg (ord.neg (ofNatR ord (n + 1)))
    exact (lor_neg_neg ord _).symm

private theorem ofIntR_sub_nat {R : Type} (ord : LinearOrderedCommRing R) (a b : Nat) :
    ofIntR ord ((a : Int) - (b : Int)) = ord.add (ofNatR ord a) (ord.neg (ofNatR ord b)) := by
  by_cases h : b ≤ a
  · have h1 : (a : Int) - (b : Int) = Int.ofNat (a - b) := by
      change (a : Int) - (b : Int) = ((a - b : Nat) : Int); omega
    rw [h1]
    change ofNatR ord (a - b) = ord.add (ofNatR ord a) (ord.neg (ofNatR ord b))
    apply lor_add_left_cancel ord (c := ofNatR ord b)
    rw [← ofNatR_add, show b + (a - b) = a by omega]
    rw [ord.add_comm (ofNatR ord b), ord.add_assoc, ord.add_left_neg, lor_add_zero]
  · have h1 : (a : Int) - (b : Int) = Int.negSucc (b - a - 1) := by
      rw [Int.negSucc_eq]; omega
    rw [h1]
    change ord.neg (ofNatR ord (b - a - 1 + 1)) = ord.add (ofNatR ord a) (ord.neg (ofNatR ord b))
    rw [show b - a - 1 + 1 = b - a by omega]
    apply lor_add_left_cancel ord (c := ofNatR ord b)
    rw [ord.add_comm (ofNatR ord b) (ord.add _ _), ord.add_assoc, ord.add_left_neg, lor_add_zero]
    have hb : ofNatR ord b = ord.add (ofNatR ord a) (ofNatR ord (b - a)) := by
      rw [← ofNatR_add, show a + (b - a) = b by omega]
    rw [hb, ord.add_assoc, lor_add_right_neg, lor_add_zero]

private theorem ofIntR_add {R : Type} (ord : LinearOrderedCommRing R) (x y : Int) :
    ofIntR ord (x + y) = ord.add (ofIntR ord x) (ofIntR ord y) := by
  cases x with
  | ofNat a =>
    cases y with
    | ofNat b =>
      change ofNatR ord (a + b) = ord.add (ofNatR ord a) (ofNatR ord b)
      exact ofNatR_add ord a b
    | negSucc b =>
      have h : (Int.ofNat a + Int.negSucc b) = (a : Int) - ((b + 1 : Nat) : Int) := by
        rw [Int.negSucc_eq]; change (a : Int) + _ = _; omega
      rw [h]
      exact ofIntR_sub_nat ord a (b + 1)
  | negSucc a =>
    cases y with
    | ofNat b =>
      have h : (Int.negSucc a + Int.ofNat b) = (b : Int) - ((a + 1 : Nat) : Int) := by
        rw [Int.negSucc_eq]; change _ + (b : Int) = _; omega
      rw [h, ord.add_comm]
      exact ofIntR_sub_nat ord b (a + 1)
    | negSucc b =>
      have h : (Int.negSucc a + Int.negSucc b) = Int.negSucc (a + b + 1) := by
        rw [Int.negSucc_eq, Int.negSucc_eq, Int.negSucc_eq]; omega
      rw [h]
      change ord.neg (ofNatR ord (a + b + 1 + 1)) =
        ord.add (ord.neg (ofNatR ord (a + 1))) (ord.neg (ofNatR ord (b + 1)))
      rw [show a + b + 1 + 1 = (a + 1) + (b + 1) by omega, ofNatR_add, lor_neg_add]

private theorem ofIntR_sub {R : Type} (ord : LinearOrderedCommRing R) (x y : Int) :
    ofIntR ord (x - y) = ord.add (ofIntR ord x) (ord.neg (ofIntR ord y)) := by
  have h : x - y = x + (-y) := by omega
  rw [h, ofIntR_add, ofIntR_neg]

private theorem ofIntR_mul {R : Type} (ord : LinearOrderedCommRing R) (x y : Int) :
    ofIntR ord (x * y) = ord.mul (ofIntR ord x) (ofIntR ord y) := by
  cases x with
  | ofNat a =>
    cases y with
    | ofNat b => exact ofNatR_mul ord a b
    | negSucc b =>
      have h : Int.ofNat a * Int.negSucc b = - Int.ofNat (a * (b + 1)) := by
        change (a : Int) * (-((b + 1 : Nat) : Int)) = -((a * (b + 1) : Nat) : Int)
        rw [Int.mul_neg]; simp [Int.natCast_mul]
      rw [h, ofIntR_neg]
      change ord.neg (ofNatR ord (a * (b + 1))) = ord.mul (ofNatR ord a) (ord.neg (ofNatR ord (b + 1)))
      rw [ofNatR_mul, lor_mul_neg]
  | negSucc a =>
    cases y with
    | ofNat b =>
      have h : Int.negSucc a * Int.ofNat b = - Int.ofNat ((a + 1) * b) := by
        change (-((a + 1 : Nat) : Int)) * (b : Int) = -(((a + 1) * b : Nat) : Int)
        rw [Int.neg_mul]; simp [Int.natCast_mul]
      rw [h, ofIntR_neg]
      change ord.neg (ofNatR ord ((a + 1) * b)) = ord.mul (ord.neg (ofNatR ord (a + 1))) (ofNatR ord b)
      rw [ofNatR_mul, lor_neg_mul]
    | negSucc b =>
      have h : Int.negSucc a * Int.negSucc b = Int.ofNat ((a + 1) * (b + 1)) := by
        change (-((a + 1 : Nat) : Int)) * (-((b + 1 : Nat) : Int)) = (((a + 1) * (b + 1) : Nat) : Int)
        rw [Int.neg_mul_neg]; simp [Int.natCast_mul]
      rw [h]
      change ofNatR ord ((a + 1) * (b + 1)) =
        ord.mul (ord.neg (ofNatR ord (a + 1))) (ord.neg (ofNatR ord (b + 1)))
      rw [ofNatR_mul, lor_neg_mul, lor_mul_neg, lor_neg_neg]

private theorem ofIntR_pos {R : Type} (ord : LinearOrderedCommRing R) {z : Int} (hz : 0 < z) :
    ord.lt ord.zero (ofIntR ord z) := by
  cases z with
  | ofNat n =>
    have hn : 0 < n := by change (0 : Int) < (n : Int) at hz; omega
    exact ofNatR_pos ord hn
  | negSucc n => rw [Int.negSucc_eq] at hz; omega

private theorem ofIntR_lt_iff {R : Type} (ord : LinearOrderedCommRing R) (x y : Int) :
    ord.lt (ofIntR ord x) (ofIntR ord y) ↔ x < y := by
  have hdir : ∀ a b : Int, a < b → ord.lt (ofIntR ord a) (ofIntR ord b) := by
    intro a b hab
    have hpos : ord.lt ord.zero (ofIntR ord (b - a)) := ofIntR_pos ord (by omega)
    rw [ofIntR_sub] at hpos
    have h2 := lor_add_lt_add_right ord hpos (ofIntR ord a)
    rw [ord.zero_add, ord.add_assoc, ord.add_left_neg, lor_add_zero] at h2
    exact h2
  constructor
  · intro hlt
    rcases Int.lt_trichotomy x y with h1 | h2 | h3
    · exact h1
    · subst h2; exact absurd hlt (ord.lt_irrefl _)
    · exact absurd (ord.lt_trans _ _ _ hlt (hdir y x h3)) (ord.lt_irrefl _)
  · exact hdir x y

/-! ### `sumFinR` and `sumFinInt` Lemmas -/

private def sumFinInt : (k : Nat) → (Fin k → Int) → Int
  | 0, _ => 0
  | k + 1, f =>
      f ⟨k, Nat.lt_succ_self k⟩ +
        sumFinInt k (fun i => f ⟨i.val, Nat.lt_trans i.isLt (Nat.lt_succ_self k)⟩)

private theorem sumFinR_congr {R : Type} (ord : LinearOrderedCommRing R) {k : Nat}
    {f g : Fin k → R} (h : ∀ i : Fin k, f i = g i) :
    sumFinR ord k f = sumFinR ord k g := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [sumFinR]
    rw [h ⟨k, Nat.lt_succ_self k⟩]
    congr 1
    exact ih (fun i => h ⟨i.val, Nat.lt_trans i.isLt (Nat.lt_succ_self k)⟩)

private theorem sumFinR_zero {R : Type} (ord : LinearOrderedCommRing R) (k : Nat) :
    sumFinR ord k (fun _ => ord.zero) = ord.zero := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [sumFinR, ih, ord.zero_add]

private theorem sumFinR_single {R : Type} (ord : LinearOrderedCommRing R) {k : Nat}
    (a : Fin k) (c : R) :
    sumFinR ord k (fun i => if i = a then c else ord.zero) = c := by
  induction k with
  | zero => exact Fin.elim0 a
  | succ k ih =>
    simp only [sumFinR]
    by_cases ha : a.val = k
    · have ha' : a = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext ha
      subst ha'
      simp only [ite_true]
      have hz : sumFinR ord k (fun i =>
          if (⟨i.val, Nat.lt_trans i.isLt (Nat.lt_succ_self k)⟩ : Fin (k + 1)) =
            ⟨k, Nat.lt_succ_self k⟩ then c else ord.zero) = ord.zero := by
        rw [sumFinR_congr ord (g := fun _ => ord.zero)]
        · exact sumFinR_zero ord k
        · intro i
          have hne : (⟨i.val, Nat.lt_trans i.isLt (Nat.lt_succ_self k)⟩ : Fin (k + 1)) ≠
              ⟨k, Nat.lt_succ_self k⟩ := by
            intro h; have := congrArg Fin.val h; dsimp at this; have := i.isLt; omega
          simp [hne]
      rw [hz, lor_add_zero]
    · have hlt : a.val < k := by have := a.isLt; omega
      have hne : (⟨k, Nat.lt_succ_self k⟩ : Fin (k + 1)) ≠ a :=
        fun h => ha (congrArg Fin.val h).symm
      simp only [hne, ite_false, ord.zero_add]
      have hcongr : sumFinR ord k (fun i =>
          if (⟨i.val, Nat.lt_trans i.isLt (Nat.lt_succ_self k)⟩ : Fin (k + 1)) = a
          then c else ord.zero) =
          sumFinR ord k (fun i => if i = ⟨a.val, hlt⟩ then c else ord.zero) := by
        apply sumFinR_congr
        intro i
        by_cases h : i = ⟨a.val, hlt⟩
        · subst h; simp
        · have h' : (⟨i.val, Nat.lt_trans i.isLt (Nat.lt_succ_self k)⟩ : Fin (k + 1)) ≠ a := by
            intro heq; apply h; apply Fin.ext; dsimp; exact congrArg Fin.val heq
          simp [h, h']
      rw [hcongr, ih ⟨a.val, hlt⟩]

private theorem sumFinR_const {R : Type} (ord : LinearOrderedCommRing R) (k : Nat) (c : R) :
    sumFinR ord k (fun _ => c) = ord.mul (ofNatR ord k) c := by
  induction k with
  | zero => simp [sumFinR, ofNatR, lor_zero_mul]
  | succ k ih =>
    simp only [sumFinR, ih, ofNatR]
    rw [lor_right_distrib, ord.one_mul, ord.add_comm]

private theorem sumFinR_mul_left {R : Type} (ord : LinearOrderedCommRing R) {k : Nat}
    (c : R) (f : Fin k → R) :
    sumFinR ord k (fun i => ord.mul c (f i)) = ord.mul c (sumFinR ord k f) := by
  induction k with
  | zero => simp [sumFinR, lor_mul_zero]
  | succ k ih =>
    simp only [sumFinR]
    rw [ih, ord.left_distrib]

private theorem sumFinR_ofIntR {R : Type} (ord : LinearOrderedCommRing R) {k : Nat}
    (f : Fin k → Int) :
    sumFinR ord k (fun i => ofIntR ord (f i)) = ofIntR ord (sumFinInt k f) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [sumFinR, sumFinInt]
    rw [ih, ofIntR_add]

private theorem sumFinR_lt_sumFinR {R : Type} (ord : LinearOrderedCommRing R) {k : Nat}
    (hk : 0 < k) {f g : Fin k → R} (h : ∀ i : Fin k, ord.lt (f i) (g i)) :
    ord.lt (sumFinR ord k f) (sumFinR ord k g) := by
  induction k with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero =>
      simp only [sumFinR, lor_add_zero]
      exact h ⟨0, Nat.zero_lt_succ 0⟩
    | succ k' =>
      simp only [sumFinR]
      exact lor_add_lt_add ord (h ⟨k' + 1, Nat.lt_succ_self _⟩)
        (ih (Nat.zero_lt_succ k') (fun i => h ⟨i.val, Nat.lt_trans i.isLt (Nat.lt_succ_self _)⟩))

private theorem sumFinInt_add {k : Nat} (f g : Fin k → Int) :
    sumFinInt k (fun i => f i + g i) = sumFinInt k f + sumFinInt k g := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [sumFinInt, ih]; omega

private theorem sumFinInt_sub_const {k : Nat} (f : Fin k → Int) (c : Int) :
    sumFinInt k (fun i => f i - c) = sumFinInt k f - (k : Int) * c := by
  induction k with
  | zero => simp [sumFinInt]
  | succ k ih =>
    simp only [sumFinInt, ih]
    have hmul : ((k + 1 : Nat) : Int) * c = (k : Int) * c + c := by
      rw [Int.natCast_add, Int.add_mul, Int.natCast_one, Int.one_mul]
    omega

private theorem sumFinInt_congr {k : Nat} {f g : Fin k → Int} (h : ∀ i : Fin k, f i = g i) :
    sumFinInt k f = sumFinInt k g := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [sumFinInt, h ⟨k, Nat.lt_succ_self k⟩]
    congr 1
    exact ih (fun i => h ⟨i.val, Nat.lt_trans i.isLt (Nat.lt_succ_self k)⟩)

private theorem sumFinInt_const_mul {k : Nat} (f : Fin k → Nat) (c : Int) :
    sumFinInt k (fun i => (f i : Int) * c) = (sumFin k f : Int) * c := by
  induction k with
  | zero => simp [sumFinInt, sumFin]
  | succ k ih =>
    simp only [sumFinInt, sumFin, ih]
    rw [Int.natCast_add, Int.add_mul]

private theorem sumFinInt_ofNat {k : Nat} (f : Fin k → Nat) :
    sumFinInt k (fun i => (f i : Int)) = (sumFin k f : Int) := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [sumFinInt, sumFin, ih, Int.natCast_add]

private theorem sumFinR_split_zero {R : Type} (ord : LinearOrderedCommRing R) (k : Nat)
    (f : Fin (k + 1) → R) :
    sumFinR ord (k + 1) f =
      ord.add (sumFinR ord k (fun r => f ⟨r.val + 1, Nat.succ_lt_succ r.isLt⟩))
        (f ⟨0, Nat.zero_lt_succ k⟩) := by
  induction k with
  | zero => simp [sumFinR, ord.zero_add, lor_add_zero]
  | succ k ih =>
    have hl : sumFinR ord (k + 2) f =
        ord.add (f ⟨k + 1, Nat.lt_succ_self _⟩)
          (sumFinR ord (k + 1) (fun i => f ⟨i.val, Nat.lt_trans i.isLt (Nat.lt_succ_self _)⟩)) := rfl
    have hr : sumFinR ord (k + 1) (fun r => f ⟨r.val + 1, Nat.succ_lt_succ r.isLt⟩) =
        ord.add (f ⟨k + 1, Nat.lt_succ_self _⟩)
          (sumFinR ord k (fun r => f ⟨r.val + 1, Nat.lt_trans (Nat.succ_lt_succ r.isLt) (Nat.lt_succ_self _)⟩)) := rfl
    rw [hl, hr, ih (fun i => f ⟨i.val, Nat.lt_trans i.isLt (Nat.lt_succ_self _)⟩)]
    rw [ord.add_assoc]

private theorem sumFinR_cast {R : Type} (ord : LinearOrderedCommRing R) {a b : Nat} (h : a = b)
    (f : Fin a → R) :
    sumFinR ord a f = sumFinR ord b (fun i => f ⟨i.val, h ▸ i.isLt⟩) := by
  subst h; rfl

private theorem sumFinInt_split_zero (k : Nat) (f : Fin (k + 1) → Int) :
    sumFinInt (k + 1) f =
      sumFinInt k (fun r => f ⟨r.val + 1, Nat.succ_lt_succ r.isLt⟩) + f ⟨0, Nat.zero_lt_succ k⟩ := by
  induction k with
  | zero => simp [sumFinInt]
  | succ k ih =>
    have hl : sumFinInt (k + 2) f =
        f ⟨k + 1, Nat.lt_succ_self _⟩ +
        sumFinInt (k + 1) (fun j => f ⟨j.val, Nat.lt_trans j.isLt (Nat.lt_succ_self _)⟩) := rfl
    have hr : sumFinInt (k + 1) (fun r => f ⟨r.val + 1, Nat.succ_lt_succ r.isLt⟩) =
        f ⟨k + 1, Nat.lt_succ_self _⟩ +
        sumFinInt k (fun r => f ⟨r.val + 1, Nat.lt_trans (Nat.succ_lt_succ r.isLt) (Nat.lt_succ_self _)⟩) := rfl
    rw [hl, hr, ih (fun j => f ⟨j.val, Nat.lt_trans j.isLt (Nat.lt_succ_self _)⟩)]
    dsimp; omega

private theorem sumFinInt_cast {a b : Nat} (h : a = b) (f : Fin a → Int) :
    sumFinInt a f = sumFinInt b (fun i => f ⟨i.val, h ▸ i.isLt⟩) := by
  subst h; rfl

/-! ### Part 1: Realizability of `W(n, 1) = S_n` in `R^(n-1)` -/

private theorem realizable_m1 (n d1 : Nat) (hn : 4 ≤ n) (hd1 : d1 + 1 = n)
    (R : Type) (ord : LinearOrderedCommRing R) :
    ∃ P : Fin n → Fin d1 → R,
      ∀ σ : Perm n, InWindow n 1 σ ↔ ∃ u : Fin d1 → R, IsSweepOrder ord P u σ := by
  let P : Fin n → Fin d1 → R := fun i r =>
    if i.val = r.val + 1 then ord.one else ord.zero
  refine ⟨P, fun σ => ?_⟩
  constructor
  · intro _
    let u : Fin d1 → R := fun r =>
      ofIntR ord (((σ.inv ⟨r.val + 1, by have := r.isLt; omega⟩).val : Int) -
        ((σ.inv ⟨0, by omega⟩).val : Int))
    refine ⟨u, ?_⟩
    have hdot : ∀ i : Fin n, dotProd ord u (P i) =
        ofIntR ord (((σ.inv i).val : Int) - ((σ.inv ⟨0, by omega⟩).val : Int)) := by
      intro i
      unfold dotProd P
      by_cases hi0 : i.val = 0
      · have hi : i = ⟨0, by omega⟩ := Fin.ext hi0
        rw [hi]
        have hzero : sumFinR ord d1 (fun r => ord.mul (u r) (if (0 : Nat) = r.val + 1 then ord.one else ord.zero)) =
            ord.zero := by
          rw [sumFinR_congr ord (g := fun _ => ord.zero)]
          · exact sumFinR_zero ord d1
          · intro r; simp [lor_mul_zero]
        rw [hzero]
        have hsub : (((σ.inv ⟨0, by omega⟩).val : Int) - ((σ.inv ⟨0, by omega⟩).val : Int)) = 0 := by omega
        rw [hsub]; rfl
      · let r0 : Fin d1 := ⟨i.val - 1, by have := i.isLt; omega⟩
        have hcongr : sumFinR ord d1 (fun r => ord.mul (u r) (if i.val = r.val + 1 then ord.one else ord.zero)) =
            sumFinR ord d1 (fun r => if r = r0 then u r0 else ord.zero) := by
          apply sumFinR_congr
          intro r
          by_cases hr : r = r0
          · subst hr
            have heq : i.val = r0.val + 1 := by dsimp [r0]; omega
            simp [heq, lor_mul_one]
          · have hne : i.val ≠ r.val + 1 := by
              intro heq; apply hr; apply Fin.ext; dsimp [r0]; omega
            simp [hr, hne, lor_mul_zero]
        rw [hcongr, sumFinR_single ord r0 (u r0)]
        dsimp [u, r0]
        have hi_eq : (⟨i.val - 1 + 1, by have := i.isLt; omega⟩ : Fin n) = i := Fin.ext (by dsimp; omega)
        rw [hi_eq]
    intro i j
    rw [hdot i, hdot j, ofIntR_lt_iff]
    change ((σ.inv i).val < (σ.inv j).val) ↔ _
    omega
  · intro _ x hx
    have := (σ.inv x).isLt
    omega

/-! ### Part 2: Realizability of `W(n, 2)` in `R^(n-2)` -/

private theorem realizable_m2 (n d2 : Nat) (hn : 4 ≤ n) (hd2 : d2 + 2 = n)
    (R : Type) (ord : LinearOrderedCommRing R) :
    ∃ P : Fin n → Fin d2 → R,
      ∀ σ : Perm n, InWindow n 2 σ ↔ ∃ u : Fin d2 → R, IsSweepOrder ord P u σ := by
  let x : Fin n := ⟨n - 1, by omega⟩
  let P : Fin n → Fin d2 → R := fun i r =>
    if i.val = n - 1 then ord.one
    else if i.val = r.val + 1 then ofNatR ord (n - 1)
    else ord.zero
  -- Exact dot products for any u : Fin d2 → R
  have hdot0 : ∀ u : Fin d2 → R, dotProd ord u (P ⟨0, by omega⟩) = ord.zero := by
    intro u; unfold dotProd P
    rw [sumFinR_congr ord (g := fun _ => ord.zero)]
    · exact sumFinR_zero ord d2
    · intro r
      have h1 : (0 : Nat) ≠ n - 1 := by omega
      simp [h1, lor_mul_zero]
  have hdot_mid : ∀ (u : Fin d2 → R) (r : Fin d2),
      dotProd ord u (P ⟨r.val + 1, by have := r.isLt; omega⟩) = ord.mul (ofNatR ord (n - 1)) (u r) := by
    intro u r; unfold dotProd P
    have hcongr : sumFinR ord d2 (fun s =>
        ord.mul (u s) (if r.val + 1 = n - 1 then ord.one
          else if r.val + 1 = s.val + 1 then ofNatR ord (n - 1) else ord.zero)) =
        sumFinR ord d2 (fun s => if s = r then ord.mul (ofNatR ord (n - 1)) (u r) else ord.zero) := by
      apply sumFinR_congr
      intro s
      have hne_x : r.val + 1 ≠ n - 1 := by have := r.isLt; omega
      simp only [hne_x, ite_false]
      by_cases hs : s = r
      · subst hs; simp [ord.mul_comm]
      · have hne : r.val + 1 ≠ s.val + 1 := fun h => hs (Fin.ext (by omega))
        simp only [hs, hne, ite_false, lor_mul_zero]
    rw [hcongr, sumFinR_single]
  have hdot_x : ∀ u : Fin d2 → R, dotProd ord u (P x) = sumFinR ord d2 u := by
    intro u; unfold dotProd P
    apply sumFinR_congr
    intro r; dsimp [x]; simp [lor_mul_one]
  -- Key barycenter identity: (n - 1) * ⟨u, P x⟩ = ∑_{i < n - 1} ⟨u, P i⟩
  have hbary : ∀ u : Fin d2 → R,
      ord.mul (ofNatR ord (n - 1)) (dotProd ord u (P x)) =
      sumFinR ord (n - 1) (fun i => dotProd ord u (P ⟨i.val, by have := i.isLt; omega⟩)) := by
    intro u
    rw [hdot_x u, ← sumFinR_mul_left]
    have hnm1 : n - 1 = d2 + 1 := by omega
    rw [sumFinR_cast ord hnm1, sumFinR_split_zero ord d2]
    rw [hdot0 u, lor_add_zero]
    apply sumFinR_congr
    intro r
    exact (hdot_mid u r).symm
  refine ⟨P, fun σ => ?_⟩
  constructor
  · -- Completeness: given σ ∈ W(n, 2), build integer direction u realizing σ
    intro hσ
    have hwin : 2 ≤ (σ.inv x).val + 1 ∧ (σ.inv x).val + 2 ≤ n := hσ x (by dsimp [x]; omega)
    let p : Nat := (σ.inv x).val
    let q : Nat := n - 1 - p
    have hp_pos : 1 ≤ p := by omega
    have hq_pos : 1 ≤ q := by omega
    let M : Nat := n * n
    -- Integer values v i for i < n - 1
    let v : Fin (n - 1) → Int := fun i =>
      let r := (σ.inv ⟨i.val, by have := i.isLt; omega⟩).val
      if r < p then -(((M * q : Nat) : Int)) + (r : Int)
      else (((M * p : Nat) : Int)) + (r : Int)
    let u : Fin d2 → R := fun r =>
      ofIntR ord (v ⟨r.val + 1, by have := r.isLt; omega⟩ - v ⟨0, by omega⟩)
    refine ⟨u, ?_⟩
    -- Compute dot products in terms of integer keys
    let v0 : Int := v ⟨0, by omega⟩
    let key : Fin n → Int := fun i =>
      if hi : i.val < n - 1 then ((n - 1 : Nat) : Int) * v ⟨i.val, hi⟩ - ((n - 1 : Nat) : Int) * v0
      else sumFinInt (n - 1) v - ((n - 1 : Nat) : Int) * v0
    have hdot_eq : ∀ i : Fin n, dotProd ord u (P i) = ofIntR ord (key i) := by
      intro i
      by_cases hi0 : i.val = 0
      · have hi : i = ⟨0, by omega⟩ := Fin.ext hi0
        rw [hi, hdot0 u]
        dsimp [key, v0]
        have hlt : (0 : Nat) < n - 1 := by omega
        simp only [hlt, dite_true]
        have hz : ((n - 1 : Nat) : Int) * v ⟨0, hlt⟩ - ((n - 1 : Nat) : Int) * v ⟨0, by omega⟩ = 0 := by omega
        rw [hz]; rfl
      · by_cases hix : i.val = n - 1
        · have hi : i = x := Fin.ext hix
          rw [hi, hdot_x u]
          dsimp [u]
          rw [sumFinR_ofIntR]
          dsimp [key, x]
          have hnot : ¬ (n - 1 < n - 1) := Nat.lt_irrefl _
          simp only [hnot, dite_false]
          congr 1
          have hnm1 : n - 1 = d2 + 1 := by omega
          have hsum_v : sumFinInt (n - 1) v =
              sumFinInt d2 (fun r => v ⟨r.val + 1, by have := r.isLt; omega⟩) + v0 := by
            rw [sumFinInt_cast hnm1, sumFinInt_split_zero d2]
          rw [sumFinInt_sub_const, hsum_v]
          have hmul : ((n - 1 : Nat) : Int) * v0 = (d2 : Int) * v0 + v0 := by
            rw [hnm1, Int.natCast_add, Int.add_mul, Int.natCast_one, Int.one_mul]
          dsimp [v0] at hmul ⊢
          omega
        · have hi_lt : i.val < n - 1 := by have := i.isLt; omega
          let r0 : Fin d2 := ⟨i.val - 1, by omega⟩
          have hi_mk : (⟨r0.val + 1, by have := r0.isLt; omega⟩ : Fin n) = i :=
            Fin.ext (by dsimp [r0]; omega)
          have h1 := hdot_mid u r0
          rw [hi_mk] at h1
          rw [h1]
          dsimp [u, r0, key]
          simp only [hi_lt, dite_true]
          have hsub : ofNatR ord (n - 1) = ofIntR ord ((n - 1 : Nat) : Int) := rfl
          rw [hsub, ← ofIntR_mul]
          congr 1
          have hi_mk2 : (⟨i.val - 1 + 1, by omega⟩ : Fin (n - 1)) = ⟨i.val, hi_lt⟩ :=
            Fin.ext (by dsimp; omega)
          rw [hi_mk2, Int.mul_sub]
    -- Now compute bounds on sumFinInt (n - 1) v: big terms cancel to 0, small terms are in (0, M)!
    have hsum_bounds : (0 : Int) < sumFinInt (n - 1) v ∧ sumFinInt (n - 1) v < (M : Int) := by
      let big : Fin (n - 1) → Int := fun i =>
        if (σ.inv ⟨i.val, by have := i.isLt; omega⟩).val < p then -((M * q : Nat) : Int)
        else ((M * p : Nat) : Int)
      let small : Fin (n - 1) → Nat := fun i => (σ.inv ⟨i.val, by have := i.isLt; omega⟩).val
      have hv_split : sumFinInt (n - 1) v = sumFinInt (n - 1) big + (sumFin (n - 1) small : Int) := by
        rw [← sumFinInt_ofNat small, ← sumFinInt_add]
        apply sumFinInt_congr
        intro i; dsimp [v, big, small]
        by_cases h : (σ.inv ⟨i.val, by have := i.isLt; omega⟩).val < p <;> simp [h]
      -- Count how many i < n - 1 satisfy σ.inv i < p: it is EXACTLY p!
      have hcnt_lt : sumFin (n - 1) (fun i =>
          if (σ.inv ⟨i.val, by have := i.isLt; omega⟩).val < p then 1 else 0) = p := by
        have htot : ∀ (a : Nat), a ≤ n →
            sumFin n (fun j : Fin n => if (σ.inv j).val < a then 1 else 0) = a := by
          intro a
          induction a with
          | zero => intro _; apply sumFin_eq_zero_iff.mpr; intro j; simp
          | succ a ih =>
            intro ha
            let ja := σ.toFun ⟨a, ha⟩
            have hupd := sumFin_update (fun j : Fin n => if (σ.inv j).val < a then 1 else 0) ja 1
            have hja : (if (σ.inv ja).val < a then (1 : Nat) else 0) = 0 := by
              dsimp [ja]; rw [σ.left_inv]; simp
            have hcongr : sumFin n (fun j : Fin n => if (σ.inv j).val < a + 1 then 1 else 0) =
                sumFin n (fun j : Fin n => if j = ja then 1 else if (σ.inv j).val < a then 1 else 0) := by
              apply sumFin_congr; intro j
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
            rw [hcongr]; have := ih (Nat.le_of_lt ha); omega
        have h1 := htot p (by omega)
        rw [sumFin_eq_succ (k := n - 1) (by omega)] at h1
        have hx_not : ¬ ((σ.inv ⟨n - 1, by omega⟩).val < p) := by dsimp [p, x]; exact Nat.lt_irrefl _
        simp only [hx_not, ite_false, Nat.zero_add] at h1
        exact h1
      have hcnt_ge : sumFin (n - 1) (fun i =>
          if (σ.inv ⟨i.val, by have := i.isLt; omega⟩).val < p then 0 else 1) = q := by
        have hadd := sumFin_add
          (fun i : Fin (n - 1) => if (σ.inv ⟨i.val, by have := i.isLt; omega⟩).val < p then 1 else 0)
          (fun i : Fin (n - 1) => if (σ.inv ⟨i.val, by have := i.isLt; omega⟩).val < p then 0 else 1)
        have hones : sumFin (n - 1) (fun i : Fin (n - 1) =>
            (if (σ.inv ⟨i.val, by have := i.isLt; omega⟩).val < p then 1 else 0) +
            (if (σ.inv ⟨i.val, by have := i.isLt; omega⟩).val < p then 0 else 1)) = n - 1 := by
          rw [sumFin_congr (g := fun _ => 1), sumFin_const, Nat.mul_one]
          intro i; by_cases h : (σ.inv ⟨i.val, by have := i.isLt; omega⟩).val < p <;> simp [h]
        omega
      -- Therefore sumFinInt (n - 1) big = p * (-M * q) + q * (M * p) = 0!
      have hbig_zero : sumFinInt (n - 1) big = 0 := by
        have hde : sumFinInt (n - 1) big =
            sumFinInt (n - 1) (fun i =>
              ((if (σ.inv ⟨i.val, by have := i.isLt; omega⟩).val < p then 1 else 0 : Nat) : Int) *
                (-((M * q : Nat) : Int))) +
            sumFinInt (n - 1) (fun i =>
              ((if (σ.inv ⟨i.val, by have := i.isLt; omega⟩).val < p then 0 else 1 : Nat) : Int) *
                ((M * p : Nat) : Int)) := by
          rw [← sumFinInt_add]
          apply sumFinInt_congr
          intro i; dsimp [big]
          by_cases h : (σ.inv ⟨i.val, by have := i.isLt; omega⟩).val < p <;> simp [h]
        rw [hde, sumFinInt_const_mul, sumFinInt_const_mul, hcnt_lt, hcnt_ge]
        have h1 : (p : Int) * (-((M * q : Nat) : Int)) = -((p * M * q : Nat) : Int) := by
          rw [Int.mul_neg]; simp [Int.natCast_mul, Nat.mul_assoc]
        have h2 : (q : Int) * ((M * p : Nat) : Int) = ((p * M * q : Nat) : Int) := by
          simp only [← Int.natCast_mul]; congr 1; ac_rfl
        omega
      -- Bounds on sumFin (n - 1) small: 0 < sum < M = n * n
      have hsmall_lt : sumFin (n - 1) small < M := by
        have hle : sumFin (n - 1) small ≤ sumFin (n - 1) (fun _ => n - 1) := by
          apply sumFin_le; intro i; dsimp [small]
          have := (σ.inv ⟨i.val, by have := i.isLt; omega⟩).isLt; omega
        rw [sumFin_const] at hle
        have hsq : (n - 1) * (n - 1) < n * n := Nat.mul_lt_mul_of_lt_of_lt (by omega) (by omega)
        dsimp [M]; omega
      have hsmall_pos : 0 < sumFin (n - 1) small := by
        -- Letter y = σ.toFun ⟨n - 1, _⟩ has y ≠ x (since p ≤ n - 2) and small y = n - 1 ≥ 3 > 0!
        let y := σ.toFun ⟨n - 1, by omega⟩
        have hy_lt : y.val < n - 1 := by
          have hy_ne : y ≠ x := by
            intro heq; have h1 := congrArg σ.inv heq; rw [σ.left_inv] at h1
            have := congrArg Fin.val h1; dsimp [p, x] at *; omega
          have hnev : y.val ≠ n - 1 := fun hv => hy_ne (Fin.ext hv)
          have := y.isLt; omega
        have hy_val : small ⟨y.val, hy_lt⟩ = n - 1 := by
          dsimp [small]
          have hinv : σ.inv y = ⟨n - 1, by omega⟩ := by dsimp [y]; exact σ.left_inv _
          rw [hinv]
        have hge : small ⟨y.val, hy_lt⟩ ≤ sumFin (n - 1) small := by
          have h1 := sumFin_single (⟨y.val, hy_lt⟩ : Fin (n - 1)) (small ⟨y.val, hy_lt⟩)
          rw [← h1]
          apply sumFin_le; intro i; by_cases h : i = ⟨y.val, hy_lt⟩
          · subst h; simp
          · simp [h]
        omega
      rw [hv_split, hbig_zero]
      omega
    -- Verify IsSweepOrder ord P u σ
    intro i j
    rw [hdot_eq i, hdot_eq j, ofIntR_lt_iff]
    -- Compare key i and key j (dropping the common - (n - 1) * v0)
    have hM_ge : (n : Int) ≤ (M : Int) := by
      dsimp [M]; have : n ≤ n * n := Nat.le_mul_self n; omega
    have hkey_lt_of_lt : ∀ a : Fin (n - 1),
        (σ.inv ⟨a.val, by have := a.isLt; omega⟩).val < p →
        ((n - 1 : Nat) : Int) * v a < sumFinInt (n - 1) v := by
      intro a ha
      have hva : v a < 0 := by
        dsimp [v]; simp only [ha, ite_true]
        have hMq : (M : Int) ≤ ((M * q : Nat) : Int) := by
          have : M ≤ M * q := Nat.le_mul_of_pos_right M (by omega); omega
        have hr_lt : ((σ.inv ⟨a.val, by have := a.isLt; omega⟩).val : Int) < (M : Int) := by
          have := (σ.inv ⟨a.val, by have := a.isLt; omega⟩).isLt; omega
        omega
      have hmul_neg : ((n - 1 : Nat) : Int) * v a < 0 := by
        have hpos : (0 : Int) < ((n - 1 : Nat) : Int) := by omega
        exact Int.mul_neg_of_pos_of_neg hpos hva
      omega
    have hkey_gt_of_gt : ∀ a : Fin (n - 1),
        p < (σ.inv ⟨a.val, by have := a.isLt; omega⟩).val →
        sumFinInt (n - 1) v < ((n - 1 : Nat) : Int) * v a := by
      intro a ha
      have hnot : ¬ ((σ.inv ⟨a.val, by have := a.isLt; omega⟩).val < p) := by omega
      have hva : (M : Int) ≤ v a := by
        dsimp [v]; simp only [hnot, ite_false]
        have hMp : (M : Int) ≤ ((M * p : Nat) : Int) := by
          have : M ≤ M * p := Nat.le_mul_of_pos_right M (by omega); omega
        omega
      have hmul_big : (M : Int) ≤ ((n - 1 : Nat) : Int) * v a := by
        have h1 : (1 : Int) ≤ ((n - 1 : Nat) : Int) := by omega
        have h2 : (1 : Int) * (M : Int) ≤ ((n - 1 : Nat) : Int) * v a :=
          Int.mul_le_mul h1 hva (by omega) (by omega)
        omega
      omega
    dsimp [key]
    by_cases hi : i.val < n - 1 <;> by_cases hj : j.val < n - 1
    · simp only [hi, hj, dite_true]
      have hri_ne : (σ.inv i).val ≠ p := by
        intro hv
        have h1 := σ.inv_inj (Fin.ext hv)
        have := congrArg Fin.val h1; dsimp [x] at this; omega
      have hrj_ne : (σ.inv j).val ≠ p := by
        intro hv
        have h1 := σ.inv_inj (Fin.ext hv)
        have := congrArg Fin.val h1; dsimp [x] at this; omega
      have hvi_lt_vj : v ⟨i.val, hi⟩ < v ⟨j.val, hj⟩ ↔ (σ.inv i).val < (σ.inv j).val := by
        dsimp [v]
        have hri_lt : (σ.inv i).val < n := (σ.inv i).isLt
        have hrj_lt : (σ.inv j).val < n := (σ.inv j).isLt
        have hMq : (M : Int) ≤ ((M * q : Nat) : Int) := by
          have : M ≤ M * q := Nat.le_mul_of_pos_right M (by omega); omega
        have hMp : (M : Int) ≤ ((M * p : Nat) : Int) := by
          have : M ≤ M * p := Nat.le_mul_of_pos_right M (by omega); omega
        by_cases h1 : (σ.inv i).val < p <;> by_cases h2 : (σ.inv j).val < p <;>
          simp only [h1, h2, ite_true, ite_false] <;> omega
      have hmul_iff : ((n - 1 : Nat) : Int) * v ⟨i.val, hi⟩ < ((n - 1 : Nat) : Int) * v ⟨j.val, hj⟩ ↔
          v ⟨i.val, hi⟩ < v ⟨j.val, hj⟩ := by
        have hpos : (0 : Int) < ((n - 1 : Nat) : Int) := by omega
        constructor
        · intro h
          by_cases hlt : v ⟨i.val, hi⟩ < v ⟨j.val, hj⟩
          · exact hlt
          · have hge : v ⟨j.val, hj⟩ ≤ v ⟨i.val, hi⟩ := by omega
            have := Int.mul_le_mul_of_nonneg_left hge (by omega : (0 : Int) ≤ ((n - 1 : Nat) : Int))
            omega
        · intro h; exact Int.mul_lt_mul_of_pos_left h hpos
      change ((σ.inv i).val < (σ.inv j).val) ↔ _
      constructor
      · intro h; have := hmul_iff.mpr (hvi_lt_vj.mpr h); omega
      · intro h; exact hvi_lt_vj.mp (hmul_iff.mp (by omega))
    · -- i < n - 1, j = x
      simp only [hi, hj, dite_true, dite_false]
      have hjx : j = x := Fin.ext (by dsimp [x]; have := j.isLt; omega)
      subst hjx
      have hri_ne : (σ.inv i).val ≠ p := by
        intro hv; have h1 := σ.inv_inj (Fin.ext hv); have := congrArg Fin.val h1; dsimp [x] at this; omega
      change ((σ.inv i).val < p) ↔ _
      constructor
      · intro hlt
        have h1 := hkey_lt_of_lt ⟨i.val, hi⟩ hlt
        omega
      · intro hlt
        by_cases h : (σ.inv i).val < p
        · exact h
        · have hgt : p < (σ.inv i).val := by omega
          have h1 := hkey_gt_of_gt ⟨i.val, hi⟩ hgt
          omega
    · -- i = x, j < n - 1
      simp only [hi, hj, dite_true, dite_false]
      have hix : i = x := Fin.ext (by dsimp [x]; have := i.isLt; omega)
      subst hix
      have hrj_ne : (σ.inv j).val ≠ p := by
        intro hv; have h1 := σ.inv_inj (Fin.ext hv); have := congrArg Fin.val h1; dsimp [x] at this; omega
      change (p < (σ.inv j).val) ↔ _
      constructor
      · intro hgt
        have h1 := hkey_gt_of_gt ⟨j.val, hj⟩ hgt
        omega
      · intro hlt
        by_cases h : p < (σ.inv j).val
        · exact h
        · have hlt' : (σ.inv j).val < p := by omega
          have h1 := hkey_lt_of_lt ⟨j.val, hj⟩ hlt'
          omega
    · -- i = x, j = x
      simp only [hi, hj, dite_false]
      have hix : i = x := Fin.ext (by dsimp [x]; have := i.isLt; omega)
      have hjx : j = x := Fin.ext (by dsimp [x]; have := j.isLt; omega)
      subst hix; subst hjx
      simp [Int.lt_irrefl]
  · -- Soundness: any u inducing sweep order σ must satisfy σ ∈ W(n, 2)
    rintro ⟨u, hsw⟩ y hy
    have hyx : y = x := Fin.ext (by dsimp [x]; omega)
    subst hyx
    have hnot0 : (σ.inv x).val ≠ 0 := by
      intro h0
      have hall : ∀ i : Fin (n - 1), ord.lt (dotProd ord u (P x))
          (dotProd ord u (P ⟨i.val, by have := i.isLt; omega⟩)) := by
        intro i
        apply (hsw x ⟨i.val, by have := i.isLt; omega⟩).mp
        have hne : σ.inv ⟨i.val, by have := i.isLt; omega⟩ ≠ σ.inv x := by
          intro h; have h1 := σ.inv_inj h; have := congrArg Fin.val h1
          dsimp [x] at this; have := i.isLt; omega
        have hnev : (σ.inv ⟨i.val, by have := i.isLt; omega⟩).val ≠ 0 := by
          intro hv; apply hne; exact Fin.ext (by omega)
        change (σ.inv x).val < (σ.inv ⟨i.val, by have := i.isLt; omega⟩).val
        omega
      have hlt := sumFinR_lt_sumFinR ord (k := n - 1) (by omega) hall
      rw [sumFinR_const, ← hbary u] at hlt
      exact ord.lt_irrefl _ hlt
    have hnot_last : (σ.inv x).val ≠ n - 1 := by
      intro hlast
      have hall : ∀ i : Fin (n - 1), ord.lt (dotProd ord u (P ⟨i.val, by have := i.isLt; omega⟩))
          (dotProd ord u (P x)) := by
        intro i
        apply (hsw ⟨i.val, by have := i.isLt; omega⟩ x).mp
        have hne : σ.inv ⟨i.val, by have := i.isLt; omega⟩ ≠ σ.inv x := by
          intro h; have h1 := σ.inv_inj h; have := congrArg Fin.val h1
          dsimp [x] at this; have := i.isLt; omega
        have hnev : (σ.inv ⟨i.val, by have := i.isLt; omega⟩).val ≠ n - 1 := by
          intro hv; apply hne; exact Fin.ext (by omega)
        have := (σ.inv ⟨i.val, by have := i.isLt; omega⟩).isLt
        change (σ.inv ⟨i.val, by have := i.isLt; omega⟩).val < (σ.inv x).val
        omega
      have hlt := sumFinR_lt_sumFinR ord (k := n - 1) (by omega) hall
      rw [sumFinR_const, ← hbary u] at hlt
      exact ord.lt_irrefl _ hlt
    have := (σ.inv x).isLt
    omega

/-- **Claim 8:** For every `n ≥ 4` and every linearly ordered commutative ring `R` with `0 < 1`,
both `W(n, 1)` (in `R^(n-1)`) and `W(n, 2)` (in `R^(n-2)`) are realizable as exact sweep
permutation sets of point configurations. -/
theorem claim8_realizable_m1_m2_impl (n d1 d2 : Nat)
    (hn : 4 ≤ n) (hd1 : d1 + 1 = n) (hd2 : d2 + 2 = n)
    (R : Type) (ord : LinearOrderedCommRing R) :
    (∃ P : Fin n → Fin d1 → R,
      ∀ σ : Perm n, InWindow n 1 σ ↔ ∃ u : Fin d1 → R, IsSweepOrder ord P u σ) ∧
    (∃ P : Fin n → Fin d2 → R,
      ∀ σ : Perm n, InWindow n 2 σ ↔ ∃ u : Fin d2 → R, IsSweepOrder ord P u σ) :=
  ⟨realizable_m1 n d1 hn hd1 R ord, realizable_m2 n d2 hn hd2 R ord⟩

end SweepAcycloid
