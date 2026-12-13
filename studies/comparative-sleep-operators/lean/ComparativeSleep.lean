import Init

namespace ComparativeSleep

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1200000

/-!
# Comparative Sleep Operators — Pure-`Init` Constructive Formalisation

Constructive integer and cleared-rational proofs (zero Mathlib, empty kernel dependency sets)
covering five operator families:
- Section 1: Variational optimality and AM–GM distortion ceiling of smooth `WT-NREM`
- Section 2: Unihemispheric slow-wave sleep (`USWS`) block-Schur contraction and sparse MoE coupling
- Section 3: Microsleep cadence `T_*`, compute-constrained duty cycle `eta_*`, and local-vs-global resolvent gap
- Section 4: Hysteretic Schmitt-trigger dwell/zero-waste switching and bond-Laplacian Foster leverage
- Section 5: Torpor anti-example and active-replay necessity barrier
-/

/-! ## Section 0: Constructive Pure-`Init` Arithmetic and Finite Linear Algebra -/

private theorem ndis (x y z : Nat) : (x + y) * z = x * z + y * z := by
  rw [Nat.mul_comm, Nat.mul_add, Nat.mul_comm z x, Nat.mul_comm z y]

private theorem nass (x y z : Nat) : x * y * z = x * (y * z) := by
  induction z with
  | zero => rfl
  | succ z ih => rw [Nat.mul_succ, ih, Nat.mul_succ y, Nat.mul_add]

private theorem nlc (x y z : Nat) : x * (y * z) = y * (x * z) := by
  rw [← nass, Nat.mul_comm x y, nass]

private theorem ncut (x y : Nat) : x + y - y = x := by
  induction y with
  | zero => rfl
  | succ y ih => rw [Nat.add_succ, Nat.succ_sub_succ, ih]

private theorem nsub_add_cancel {a b : Nat} (h : b ≤ a) : a - b + b = a := by
  obtain ⟨k, rfl⟩ := Nat.le.dest h
  rw [Nat.add_comm b k, ncut]

private theorem nadd_le_add_left {a b : Nat} (c : Nat) (h : a ≤ b) : c + a ≤ c + b := by
  obtain ⟨k, rfl⟩ := Nat.le.dest h
  rw [← Nat.add_assoc]
  exact Nat.le_add_right _ _

private theorem nadd_le_add_right {a b : Nat} (c : Nat) (h : a ≤ b) : a + c ≤ b + c := by
  rw [Nat.add_comm a, Nat.add_comm b]
  exact nadd_le_add_left c h

private theorem nadd_le_add {a b c d : Nat} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d :=
  Nat.le_trans (nadd_le_add_right c h1) (nadd_le_add_left b h2)

private theorem nmul_le_mul {a b c d : Nat} (h1 : a ≤ b) (h2 : c ≤ d) : a * c ≤ b * d :=
  Nat.le_trans (Nat.mul_le_mul_right c h1) (Nat.mul_le_mul_left b h2)

private theorem nlt_mul_of_pos_right {a b c : Nat} (h : a < b) (hc : 0 < c) : a * c < b * c := by
  obtain ⟨k, rfl⟩ := Nat.le.dest h
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hc)
  have h1 : (a + 1 + k) * (m + 1) = a * (m + 1) + (k + 1) * (m + 1) := by
    rw [Nat.add_assoc, Nat.add_comm 1 k, ndis]
  rw [h1]
  have hpos : 0 < (k + 1) * (m + 1) := Nat.mul_pos (Nat.succ_pos k) (Nat.succ_pos m)
  obtain ⟨t, ht⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hpos)
  rw [ht, Nat.add_succ]
  exact Nat.succ_le_succ (Nat.le_add_right (a * (m + 1)) t)

private theorem nlt_mul_of_pos_left {a b c : Nat} (h : a < b) (hc : 0 < c) : c * a < c * b := by
  rw [Nat.mul_comm c a, Nat.mul_comm c b]
  exact nlt_mul_of_pos_right h hc

private abbrev D := Int.subNatNat

private theorem shift (a b k : Nat) : D (a + k) (b + k) = D a b := by
  induction k with
  | zero => rfl
  | succ k ih =>
    unfold D Int.subNatNat at *
    rw [Nat.add_succ, Nat.add_succ, Nat.succ_sub_succ, Nat.succ_sub_succ, ih]

private theorem dz (a : Nat) : D a 0 = ↑a :=
  Int.subNatNat_of_sub_eq_zero (Nat.zero_sub a)

private theorem zd (a : Nat) : D 0 a = -↑a := by cases a <;> rfl

private theorem diff (a b : Nat) : D a b = (a : Int) - ↑b := by
  cases b with
  | zero => exact dz a
  | succ b => rfl

private theorem rep (x : Int) : ∃ a b, x = D a b := by
  cases x with
  | ofNat a => exact ⟨a, 0, (dz a).symm⟩
  | negSucc b => exact ⟨0, b + 1, rfl⟩

private theorem reducePair (P : Nat → Nat → Prop)
    (up : ∀ a b k, P a b → P (a + k) (b + k))
    (left : ∀ a, P a 0) (right : ∀ b, P 0 b) (a b : Nat) : P a b := by
  cases Nat.le_total a b with
  | inl h =>
    obtain ⟨k, rfl⟩ := Nat.le.dest h
    rw [Nat.add_comm]
    have e := up 0 k a (right k)
    rw [Nat.zero_add] at e
    exact e
  | inr h =>
    obtain ⟨k, rfl⟩ := Nat.le.dest h
    rw [Nat.add_comm]
    have e := up k 0 b (left k)
    rw [Nat.zero_add] at e
    exact e

private theorem da (a b c d : Nat) : D a b + D c d = D (a + c) (b + d) := by
  revert a b c d
  refine reducePair (fun a b => ∀ c d, D a b + D c d = D (a + c) (b + d)) ?_ ?_ ?_
  · intro a b k h c d
    rw [shift, Nat.add_right_comm a, Nat.add_right_comm b, shift, h]
  all_goals
    intro m
    apply reducePair
    · intro c d k h
      rw [shift, ← Nat.add_assoc, ← Nat.add_assoc, shift, h]
  · intro c
    rw [dz, dz, dz]
    rfl
  · intro d
    rw [Nat.zero_add, dz, zd]; exact (diff m d).symm
  · intro c
    rw [Nat.zero_add, zd, dz]
    cases m with
    | zero => rw [dz]; exact congrArg Int.ofNat (Nat.zero_add c)
    | succ m => rfl
  · intro d
    rw [zd, zd, zd]
    exact Int.negOfNat_add m d

private theorem ac (x y : Int) : x + y = y + x := by
  obtain ⟨a, b, rfl⟩ := rep x
  obtain ⟨c, d, rfl⟩ := rep y
  rw [da, da, Nat.add_comm a, Nat.add_comm b]

private theorem aa (x y z : Int) : x + y + z = x + (y + z) := by
  obtain ⟨a, b, rfl⟩ := rep x
  obtain ⟨c, d, rfl⟩ := rep y
  obtain ⟨e, f, rfl⟩ := rep z
  rw [da, da, da, da, Nat.add_assoc, Nat.add_assoc]

private theorem al (x y z : Int) : x + (y + z) = y + (x + z) := by rw [← aa, ac x y, aa]
private theorem za (x : Int) : 0 + x = x := by rw [ac, Int.add_zero]

private theorem an (x : Int) : x + -x = 0 := by
  cases x with
  | ofNat a => exact (diff a a).symm.trans (Int.subNatNat_self a)
  | negSucc b => exact Int.subNatNat_self (b + 1)

private theorem cancel (x y : Int) : x + (-x + y) = y := by rw [← aa, an, za]

private theorem negUnique {x y : Int} (h : x + y = 0) : -x = y := by
  calc
    -x = -x + (x + y) := by rw [h, Int.add_zero]
    _ = y := by rw [← aa, ac (-x), an, za]

private theorem negSum (x y : Int) : -(x + y) = -x + -y := by
  apply negUnique
  rw [aa, al y, cancel, an]

private theorem negD (a b : Nat) : -D a b = D b a := by
  apply negUnique
  rw [da, Nat.add_comm b]; exact Int.subNatNat_self _

private theorem mc (x y : Int) : x * y = y * x := by
  cases x <;> cases y
  · exact congrArg Int.ofNat (Nat.mul_comm ..)
  · exact congrArg Int.negOfNat (Nat.mul_comm ..)
  · exact congrArg Int.negOfNat (Nat.mul_comm ..)
  · exact congrArg Int.ofNat (Nat.mul_comm ..)

private theorem mz (x : Int) : 0 * x = 0 := by rw [mc, Int.mul_zero]
private theorem mo (x : Int) : x * 1 = x := by rw [mc, Int.one_mul]

private theorem mn (x y : Int) : (-x) * y = -(x * y) := by
  cases x with
  | ofNat a =>
    cases a with
    | zero => change 0 * y = -(0 * y); rw [mz]; rfl
    | succ a =>
      cases y with
      | ofNat b => rfl
      | negSucc b => exact (Int.neg_neg (↑((a + 1) * (b + 1) : Nat))).symm
  | negSucc a =>
    cases y with
    | ofNat b => exact (Int.neg_neg (↑((a + 1) * b : Nat))).symm
    | negSucc b => rfl

private theorem nm (x y : Int) : x * (-y) = -(x * y) := by rw [mc, mn, mc y]

private theorem nnm (x y : Int) : (-x) * (-y) = x * y := by
  rw [mn, nm, Int.neg_neg]

private theorem ma (x y z : Int) : x * y * z = x * (y * z) := by
  rcases Int.natAbs_eq x with h | h <;> rw [h]
  all_goals
    rcases Int.natAbs_eq y with g | g <;> rw [g]
    all_goals
      rcases Int.natAbs_eq z with e | e <;> rw [e] <;>
        simp only [-eq_self, mn, nm, ← Int.natCast_mul, nass] <;> rfl

private theorem ml (x y z : Int) : x * (y * z) = y * (x * z) := by rw [← ma, mc x y, ma]

private theorem dm (k a b : Nat) : (k : Int) * D a b = D (k * a) (k * b) := by
  revert a b
  apply reducePair
  · intro a b t h
    rw [shift, Nat.mul_add, Nat.mul_add, shift, h]
  · intro a
    rw [dz, Nat.mul_zero, dz]
    rfl
  · intro b
    rw [zd, Nat.mul_zero, zd, nm]
    rfl

private theorem dist (x y z : Int) : x * (y + z) = x * y + x * z := by
  obtain ⟨a, b, rfl⟩ := rep y
  obtain ⟨c, d, rfl⟩ := rep z
  rcases Int.natAbs_eq x with h | h <;> rw [h] <;>
    simp only [-eq_self, mn, da, dm, Nat.mul_add, negD] <;> rfl

private theorem disr (x y z : Int) : (x + y) * z = x * z + y * z := by
  rw [mc, dist, mc z x, mc z y]

private theorem ds (x y z : Int) : x * (y - z) = x * y - x * z := by
  rw [Int.sub_eq_add_neg, dist, nm]; rfl

private theorem sd (x y z : Int) : (x - y) * z = x * z - y * z := by
  rw [mc, ds, mc z x, mc z y]

private theorem subCancel (x y : Int) : x - (x - y) = y := by
  rw [Int.sub_eq_add_neg, Int.sub_eq_add_neg, negSum, Int.neg_neg, cancel]

private theorem subAdd (x y : Int) : x - y + y = x := by
  rw [Int.sub_eq_add_neg, aa, ac (-y), an, Int.add_zero]

private theorem addSub (x y : Int) : x + y - y = x := by
  rw [Int.sub_eq_add_neg, aa, an, Int.add_zero]

private theorem subSelf (x : Int) : x - x = 0 := by
  rw [Int.sub_eq_add_neg, an]

private theorem subBoth (x y z : Int) : (x + y) - (x + z) = y - z := by
  rw [Int.sub_eq_add_neg, negSum, aa, al y, cancel]; rfl

private theorem zeroSub (x : Int) : 0 - x = -x := za _
private theorem subZero (x : Int) : x - 0 = x := Int.add_zero _

private theorem negSub (x y : Int) : -(x - y) = y - x := by
  rw [Int.sub_eq_add_neg, negSum, Int.neg_neg, ac]; rfl

private theorem twoMul (x : Int) : (2 : Int) * x = x + x := by
  have h2 : (2 : Int) = 1 + 1 := rfl
  rw [h2, disr, Int.one_mul]

private theorem fourMul (x : Int) : (4 : Int) * x = 2 * x + 2 * x := by
  have h4 : (4 : Int) = 2 + 2 := rfl
  rw [h4, disr]

private theorem npow_one (x : Nat) : x ^ 1 = x := Nat.one_mul x

private theorem fin2_all {P : Fin 2 → Prop} (h0 : P ⟨0, Nat.succ_pos 1⟩)
    (h1 : P ⟨1, Nat.lt_succ_self 1⟩) : ∀ i : Fin 2, P i
  | ⟨0, _⟩ => h0
  | ⟨1, _⟩ => h1
  | ⟨_ + 2, h⟩ => False.elim (Nat.not_lt_zero _ (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ h)))

private theorem fin3_all {P : Fin 3 → Prop}
    (h0 : P ⟨0, Nat.succ_pos 2⟩) (h1 : P ⟨1, Nat.le.intro (k := 1) rfl⟩)
    (h2 : P ⟨2, Nat.lt_succ_self 2⟩) : ∀ i : Fin 3, P i
  | ⟨0, _⟩ => h0
  | ⟨1, _⟩ => h1
  | ⟨2, _⟩ => h2
  | ⟨_ + 3, h⟩ => False.elim (Nat.not_lt_zero _
      (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ h))))

private theorem fin4_all {P : Fin 4 → Prop}
    (h0 : P ⟨0, Nat.succ_pos 3⟩) (h1 : P ⟨1, Nat.le.intro (k := 2) rfl⟩)
    (h2 : P ⟨2, Nat.le.intro (k := 1) rfl⟩) (h3 : P ⟨3, Nat.lt_succ_self 3⟩) :
    ∀ i : Fin 4, P i
  | ⟨0, _⟩ => h0
  | ⟨1, _⟩ => h1
  | ⟨2, _⟩ => h2
  | ⟨3, _⟩ => h3
  | ⟨_ + 4, h⟩ => False.elim (Nat.not_lt_zero _
      (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ
        (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ h)))))

private theorem fin5_all {P : Fin 5 → Prop}
    (h0 : P ⟨0, Nat.succ_pos 4⟩) (h1 : P ⟨1, Nat.le.intro (k := 3) rfl⟩)
    (h2 : P ⟨2, Nat.le.intro (k := 2) rfl⟩) (h3 : P ⟨3, Nat.le.intro (k := 1) rfl⟩)
    (h4 : P ⟨4, Nat.lt_succ_self 4⟩) : ∀ i : Fin 5, P i
  | ⟨0, _⟩ => h0
  | ⟨1, _⟩ => h1
  | ⟨2, _⟩ => h2
  | ⟨3, _⟩ => h3
  | ⟨4, _⟩ => h4
  | ⟨_ + 5, h⟩ => False.elim (Nat.not_lt_zero _
      (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ
        (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ h))))))

private theorem ltSub {x y : Int} : x < y ↔ 0 < y - x := by
  change Int.NonNeg (y - (x + 1)) ↔ Int.NonNeg (y - x - 1)
  rw [Int.sub_eq_add_neg, negSum, ← aa]
  exact Iff.rfl

private theorem itePos {α : Type} {c : Prop} [inst : Decidable c] {a b : α} (h : c) :
    (if c then a else b) = a := by
  cases inst with
  | isTrue _ => rfl
  | isFalse hn => exact False.elim (hn h)

private theorem iteNeg {α : Type} {c : Prop} [inst : Decidable c] {a b : α} (h : ¬c) :
    (if c then a else b) = b := by
  cases inst with
  | isTrue hp => exact False.elim (h hp)
  | isFalse _ => rfl

private theorem leSub {x y : Int} : x ≤ y ↔ 0 ≤ y - x := by
  change Int.NonNeg (y - x) ↔ Int.NonNeg (y - x - 0)
  rw [subZero]

private theorem posCast {x : Int} : 0 < x ↔ ∃ k : Nat, x = ↑(k + 1) := by
  constructor
  · intro h
    obtain ⟨k, e⟩ := (Int.nonneg_def (a := x - 1)).mp h
    exact ⟨k, (subAdd x 1).symm.trans (congrArg (· + 1) e)⟩
  · rintro ⟨k, rfl⟩
    change Int.NonNeg ((k : Int) + 1 - 1)
    rw [addSub]
    exact .mk k

private theorem posN {n : Nat} (h : 0 < n) : (0 : Int) < n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt h)
  exact posCast.mpr ⟨k, rfl⟩

private theorem nnCast {x : Int} : 0 ≤ x ↔ ∃ k : Nat, x = ↑k := by
  change Int.NonNeg (x - 0) ↔ _
  rw [subZero]
  exact Int.nonneg_def

private theorem nonneg {x : Int} (h : 0 < x) : 0 ≤ x := by
  obtain ⟨k, e⟩ := posCast.mp h
  exact nnCast.mpr ⟨_, e⟩

private theorem nnAdd {x y : Int} (h : 0 ≤ x) (g : 0 ≤ y) : 0 ≤ x + y := by
  obtain ⟨k, rfl⟩ := nnCast.mp h
  obtain ⟨m, rfl⟩ := nnCast.mp g
  exact nnCast.mpr ⟨k + m, rfl⟩

private theorem nnMul {x y : Int} (h : 0 ≤ x) (g : 0 ≤ y) : 0 ≤ x * y := by
  obtain ⟨k, rfl⟩ := nnCast.mp h
  obtain ⟨m, rfl⟩ := nnCast.mp g
  exact nnCast.mpr ⟨k * m, rfl⟩

private theorem posAdd {x y : Int} (h : 0 < x) (g : 0 < y) : 0 < x + y := by
  obtain ⟨k, rfl⟩ := posCast.mp h
  obtain ⟨m, rfl⟩ := posCast.mp g
  exact posCast.mpr ⟨k + 1 + m, rfl⟩

private theorem posAddNN {x y : Int} (h : 0 < x) (g : 0 ≤ y) : 0 < x + y := by
  obtain ⟨k, rfl⟩ := posCast.mp h
  obtain ⟨m, rfl⟩ := nnCast.mp g
  exact posCast.mpr ⟨k + m, by
    change (↑(k + 1) : Int) + ↑m = ↑(k + m + 1)
    exact congrArg Int.ofNat (Nat.add_right_comm k 1 m)⟩

private theorem nnAddPos {x y : Int} (h : 0 ≤ x) (g : 0 < y) : 0 < x + y := by
  rw [ac]; exact posAddNN g h

private theorem posMul {x y : Int} (h : 0 < x) (g : 0 < y) : 0 < x * y := by
  obtain ⟨k, rfl⟩ := posCast.mp h
  obtain ⟨m, rfl⟩ := posCast.mp g
  exact posN (Nat.mul_pos (Nat.succ_pos k) (Nat.succ_pos m))

private theorem sqNN (x : Int) : 0 ≤ x * x := by
  rcases Int.natAbs_eq x with h | h <;> rw [h]
  · exact nnMul (nnCast.mpr ⟨_, rfl⟩) (nnCast.mpr ⟨_, rfl⟩)
  · rw [nnm]; exact nnMul (nnCast.mpr ⟨_, rfl⟩) (nnCast.mpr ⟨_, rfl⟩)

private theorem sqPos {x : Int} (hx : x ≠ 0) : 0 < x * x := by
  cases x with
  | ofNat n =>
    cases n with
    | zero => exact False.elim (hx rfl)
    | succ k => exact posMul (posCast.mpr ⟨k, rfl⟩) (posCast.mpr ⟨k, rfl⟩)
  | negSucc k =>
    have h : Int.negSucc k = -(↑(k + 1) : Int) := rfl
    rw [h, nnm]
    exact posMul (posCast.mpr ⟨k, rfl⟩) (posCast.mpr ⟨k, rfl⟩)

private theorem ltMul {x y z : Int} (h : x < y) (g : 0 < z) : x * z < y * z := by
  apply ltSub.mpr
  rw [← sd]
  exact posMul (ltSub.mp h) g

private theorem ltMulLeft {x y z : Int} (h : x < y) (g : 0 < z) : z * x < z * y := by
  rw [mc z x, mc z y]; exact ltMul h g

private theorem leMul {x y z : Int} (h : x ≤ y) (g : 0 ≤ z) : x * z ≤ y * z := by
  apply leSub.mpr
  rw [← sd]
  exact nnMul (leSub.mp h) g

private theorem ltChain {x y z : Int} (h : x < y) (g : y < z) : x < z := by
  have e := posAdd (ltSub.mp g) (ltSub.mp h)
  rw [Int.sub_eq_add_neg (a := y), ← aa, subAdd] at e
  exact ltSub.mpr e

private theorem leChain {x y z : Int} (h : x ≤ y) (g : y ≤ z) : x ≤ z := by
  have e := nnAdd (leSub.mp g) (leSub.mp h)
  rw [Int.sub_eq_add_neg (a := y), ← aa, subAdd] at e
  exact leSub.mpr e

private theorem leOfLt {x y : Int} (h : x < y) : x ≤ y :=
  leSub.mpr (nonneg (ltSub.mp h))

private theorem ltOfLeLt {x y z : Int} (h : x ≤ y) (g : y < z) : x < z := by
  have e := posAddNN (ltSub.mp g) (leSub.mp h)
  rw [Int.sub_eq_add_neg (a := y), ← aa, subAdd] at e
  exact ltSub.mpr e

private theorem ltOfLtLe {x y z : Int} (h : x < y) (g : y ≤ z) : x < z := by
  have e := nnAddPos (leSub.mp g) (ltSub.mp h)
  rw [Int.sub_eq_add_neg (a := y), ← aa, subAdd] at e
  exact ltSub.mpr e

private theorem notPos {x : Int} (h : x ≤ 0) (g : 0 < x) : False := by
  obtain ⟨k, rfl⟩ := posCast.mp g
  change Int.NonNeg (0 - (↑(k + 1) : Int)) at h
  rw [zeroSub] at h
  change Int.NonNeg (Int.negSucc k) at h
  cases h

private theorem leZero {x : Int} (h : ¬0 < x) : x ≤ 0 := by
  change Int.NonNeg (0 - x)
  rw [zeroSub]
  cases x with
  | ofNat n =>
    cases n with
    | zero => exact .mk 0
    | succ k => exact False.elim (h (posCast.mpr ⟨k, rfl⟩))
  | negSucc k => exact .mk _

private theorem reflectPos {c x : Int} (hc : 0 < c) (hx : 0 < c * x) : 0 < x := by
  by_cases h : 0 < x
  · exact h
  obtain ⟨n, e⟩ := Int.nonneg_def.mp (leZero h)
  rw [zeroSub] at e
  obtain ⟨k, rfl⟩ := posCast.mp hc
  refine False.elim (notPos ?_ hx)
  change Int.NonNeg (0 - ↑(k + 1) * x)
  rw [zeroSub, ← nm, e]
  exact .mk _

private theorem eqZeroOfMulPos {c x : Int} (hc : 0 < c) (hcx : c * x = 0) : x = 0 := by
  cases x with
  | ofNat n =>
    cases n with
    | zero => rfl
    | succ k =>
      have hp : 0 < c * Int.ofNat (k + 1) := posMul hc (posCast.mpr ⟨k, rfl⟩)
      rw [hcx] at hp
      exact False.elim (notPos (nnCast.mpr ⟨0, rfl⟩) hp)
  | negSucc k =>
    have hneg : Int.negSucc k = -(Int.ofNat (k + 1)) := rfl
    rw [hneg, nm] at hcx
    have h0 : c * Int.ofNat (k + 1) = 0 := by
      have := congrArg (-·) hcx
      rw [Int.neg_neg] at this
      exact this
    have hp : 0 < c * Int.ofNat (k + 1) := posMul hc (posCast.mpr ⟨k, rfl⟩)
    rw [h0] at hp
    exact False.elim (notPos (nnCast.mpr ⟨0, rfl⟩) hp)

private theorem eqZeroOfMulNeZero {c x : Int} (hc : c ≠ 0) (hcx : c * x = 0) : x = 0 := by
  have h : (c * c) * x = 0 := by rw [ma, hcx, Int.mul_zero]
  exact eqZeroOfMulPos (sqPos hc) h

private theorem eqOfSubZero {x y : Int} (h : x - y = 0) : x = y := by
  have := congrArg (· + y) h
  rw [subAdd, za] at this
  exact this

private theorem subNeZero {x y : Int} (h : x ≠ y) : x - y ≠ 0 := by
  intro e; exact h (eqOfSubZero e)

private theorem ltIrrefl {x : Int} (h : x < x) : False := by
  have hp := ltSub.mp h
  rw [subSelf] at hp
  exact notPos (nnCast.mpr ⟨0, rfl⟩) hp

private theorem neOfLt {x y : Int} (h : x < y) : x ≠ y := by
  intro e; rw [e] at h; exact ltIrrefl h

private theorem leAntisymm {x y : Int} (h1 : x ≤ y) (h2 : y ≤ x) : x = y := by
  obtain ⟨a, ha⟩ := nnCast.mp (leSub.mp h1)
  obtain ⟨b, hb⟩ := nnCast.mp (leSub.mp h2)
  have hsum : (a : Int) + (b : Int) = 0 := by
    rw [← ha, ← hb, Int.sub_eq_add_neg, Int.sub_eq_add_neg]
    calc
      (y + -x) + (x + -y) = y + (-x + (x + -y)) := aa _ _ _
      _ = y + ((-x + x) + -y) := by rw [← aa (-x) x (-y)]
      _ = y + (0 + -y) := by rw [ac (-x) x, an]
      _ = y + -y := by rw [za]
      _ = 0 := an y
  cases a with
  | zero => exact (eqOfSubZero ha).symm
  | succ k =>
    have hp : (0 : Int) < ↑(k + 1) + ↑b := posAddNN (posCast.mpr ⟨k, rfl⟩) (nnCast.mpr ⟨b, rfl⟩)
    rw [hsum] at hp
    exact False.elim (notPos (nnCast.mpr ⟨0, rfl⟩) hp)

private theorem leAddRight {x y : Int} (z : Int) (h : x ≤ y) : x + z ≤ y + z := by
  apply leSub.mpr
  have e : (y + z) - (x + z) = y - x := by
    rw [ac y z, ac x z, subBoth]
  rw [e]
  exact leSub.mp h

private theorem leAddLeft {x y : Int} (z : Int) (h : x ≤ y) : z + x ≤ z + y := by
  rw [ac z x, ac z y]; exact leAddRight z h

private theorem ltAddRight {x y : Int} (z : Int) (h : x < y) : x + z < y + z := by
  apply ltSub.mpr
  have e : (y + z) - (x + z) = y - x := by
    rw [ac y z, ac x z, subBoth]
  rw [e]
  exact ltSub.mp h

private theorem ipow_zero (x : Int) : x ^ 0 = 1 := by
  cases x <;> rfl

private theorem powNext (x : Int) (hx : 0 < x) (k : Nat) : x ^ (k + 1) = x ^ k * x := by
  obtain ⟨m, rfl⟩ := posCast.mp hx
  rfl

private theorem powPos {x : Int} (h : 0 < x) (k : Nat) : 0 < x ^ k := by
  obtain ⟨m, rfl⟩ := posCast.mp h
  exact posN (Nat.pow_pos (Nat.succ_pos m))

private theorem sq_expand_add (x y : Int) : (x + y) * (x + y) = x * x + 2 * (x * y) + y * y := by
  rw [dist, disr, disr, twoMul, mc y x]
  simp only [-eq_self, aa, al, ac] <;> rfl

private theorem sq_expand_sub (x y : Int) : (x - y) * (x - y) = x * x - 2 * (x * y) + y * y := by
  rw [Int.sub_eq_add_neg, sq_expand_add, nnm, nm]
  rw [Int.sub_eq_add_neg, nm]

private theorem amgm_sq_identity (x y : Int) : (x + y) * (x + y) - 4 * (x * y) = (x - y) * (x - y) := by
  rw [sq_expand_add, sq_expand_sub, fourMul, Int.sub_eq_add_neg, Int.sub_eq_add_neg, negSum]
  calc
    x * x + 2 * (x * y) + y * y + (-(2 * (x * y)) + -(2 * (x * y)))
        = x * x + (2 * (x * y) + (-(2 * (x * y)) + -(2 * (x * y)))) + y * y := by
            simp only [-eq_self, aa, al, ac] <;> rfl
    _ = x * x + -(2 * (x * y)) + y * y := by rw [cancel]

/-! ### Finite Vectors and Rectangular Matrices -/

abbrev Vec (n : Nat) := Fin n → Int
abbrev Mat (n : Nat) := Fin n → Vec n
abbrev RMat (m n : Nat) := Fin m → Fin n → Int

def vsum : {n : Nat} → Vec n → Int
  | 0, _ => 0
  | k + 1, f => vsum (fun i : Fin k => f i.castSucc) + f ⟨k, Nat.lt_succ_self k⟩

def vecZero (n : Nat) : Vec n := fun _ => 0
def vecAdd {n : Nat} (x y : Vec n) : Vec n := fun i => x i + y i
def vecSub {n : Nat} (x y : Vec n) : Vec n := fun i => x i - y i
def vecScale {n : Nat} (c : Int) (x : Vec n) : Vec n := fun i => c * x i
def dot {n : Nat} (x y : Vec n) : Int := vsum (fun i => x i * y i)
def normSq {n : Nat} (x : Vec n) : Int := dot x x
def matVec {n : Nat} (H : Mat n) (x : Vec n) : Vec n := fun i => dot (H i) x
def quadForm {n : Nat} (H : Mat n) (x : Vec n) : Int := dot x (matVec H x)
def Symmetric {n : Nat} (H : Mat n) : Prop := ∀ i j, H i j = H j i
def MatPSD {n : Nat} (H : Mat n) : Prop := ∀ x : Vec n, 0 ≤ quadForm H x
def MatSPD {n : Nat} (H : Mat n) : Prop := ∀ x : Vec n, (∃ i, x i ≠ 0) → 0 < quadForm H x

def rmatZero (m n : Nat) : RMat m n := fun _ _ => 0
def rmatId (n : Nat) : Mat n := fun i j => if i.val = j.val then 1 else 0
def rmatAdd {m n : Nat} (A B : RMat m n) : RMat m n := fun i j => A i j + B i j
def rmatSub {m n : Nat} (A B : RMat m n) : RMat m n := fun i j => A i j - B i j
def rmatScale {m n : Nat} (c : Int) (A : RMat m n) : RMat m n := fun i j => c * A i j
def rmatTranspose {m n : Nat} (A : RMat m n) : RMat n m := fun j i => A i j
def rmatMul {m k n : Nat} (A : RMat m k) (B : RMat k n) : RMat m n :=
  fun i j => vsum (fun t => A i t * B t j)
def rmatTrace {n : Nat} (A : Mat n) : Int := vsum (fun i => A i i)
def frobInner {m n : Nat} (A B : RMat m n) : Int := vsum (fun i => dot (A i) (B i))
def frobSq {m n : Nat} (A : RMat m n) : Int := frobInner A A
def matTraceQuad {m n : Nat} (H : Mat n) (A : RMat m n) : Int :=
  vsum (fun i => quadForm H (A i))
def commutator {n : Nat} (A B : Mat n) : Mat n := rmatSub (rmatMul A B) (rmatMul B A)
def diagMat {n : Nat} (d : Vec n) : Mat n := fun i j => if i.val = j.val then d i else 0
def MatEq {m n : Nat} (A B : RMat m n) : Prop := ∀ i j, A i j = B i j
def MatNe {m n : Nat} (A B : RMat m n) : Prop := ∃ i j, A i j ≠ B i j

theorem vsum_congr {n : Nat} {f g : Vec n} (h : ∀ i, f i = g i) : vsum f = vsum g := by
  induction n with
  | zero => rfl
  | succ k ih => rw [vsum, vsum, ih (fun i => h i.castSucc), h]

theorem vsum_zero (n : Nat) : vsum (fun _ : Fin n => (0 : Int)) = 0 := by
  induction n with
  | zero => rfl
  | succ k ih => rw [vsum, ih, Int.add_zero]

theorem vsum_const {n : Nat} (c : Int) : vsum (fun _ : Fin n => c) = ↑n * c := by
  induction n with
  | zero => exact (mz c).symm
  | succ k ih => rw [vsum, ih, Int.natCast_succ, disr, Int.one_mul]

theorem vsum_add {n : Nat} (x y : Vec n) : vsum (fun i => x i + y i) = vsum x + vsum y := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [vsum, vsum, vsum, ih (fun i => x i.castSucc) (fun i => y i.castSucc)]
    simp only [-eq_self, aa, al, ac] <;> rfl

theorem vsum_sub {n : Nat} (x y : Vec n) : vsum (fun i => x i - y i) = vsum x - vsum y := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [vsum, vsum, vsum, ih (fun i => x i.castSucc) (fun i => y i.castSucc)]
    simp only [-eq_self, Int.sub_eq_add_neg, negSum, aa, al, ac] <;> rfl

theorem vsum_scale {n : Nat} (c : Int) (x : Vec n) : vsum (fun i => c * x i) = c * vsum x := by
  induction n with
  | zero => exact (Int.mul_zero c).symm
  | succ k ih => rw [vsum, vsum, ih (fun i => x i.castSucc), dist]

theorem vsum_scale_right {n : Nat} (x : Vec n) (c : Int) : vsum (fun i => x i * c) = vsum x * c := by
  calc
    vsum (fun i => x i * c) = vsum (fun i => c * x i) := vsum_congr (fun i => mc (x i) c)
    _ = c * vsum x := vsum_scale c x
    _ = vsum x * c := mc c _

theorem vsum_exchange {n m : Nat} (f : Fin n → Fin m → Int) :
    vsum (fun i => vsum (f i)) = vsum (fun j => vsum (fun i => f i j)) := by
  induction n with
  | zero =>
    change 0 = vsum (fun _ : Fin m => (0 : Int))
    exact (vsum_zero m).symm
  | succ k ih =>
    rw [vsum, ih (fun i => f i.castSucc), ← vsum_add]
    rfl

theorem vsum_nonneg {n : Nat} {f : Vec n} (h : ∀ i, 0 ≤ f i) : 0 ≤ vsum f := by
  induction n with
  | zero => exact nnCast.mpr ⟨0, rfl⟩
  | succ k ih =>
    rw [vsum]
    exact nnAdd (ih (fun i => h i.castSucc)) (h ⟨k, Nat.lt_succ_self k⟩)

theorem vsum_pos_of_nonneg_exists {n : Nat} {f : Vec n}
    (hnn : ∀ i, 0 ≤ f i) (hex : ∃ i, 0 < f i) : 0 < vsum f := by
  induction n with
  | zero =>
    obtain ⟨i, _⟩ := hex
    exact Fin.elim0 i
  | succ k ih =>
    rw [vsum]
    obtain ⟨i, hi⟩ := hex
    cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ i.isLt) with
    | inl hlt =>
      have h1 : 0 < vsum (fun j : Fin k => f j.castSucc) :=
        ih (fun j => hnn j.castSucc) ⟨⟨i.val, hlt⟩, hi⟩
      exact posAddNN h1 (hnn ⟨k, Nat.lt_succ_self k⟩)
    | inr heq =>
      have hi' : i = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext heq
      rw [hi'] at hi
      exact nnAddPos (vsum_nonneg (fun j => hnn j.castSucc)) hi

theorem vsum_single {n : Nat} (i : Fin n) (f : Vec n) :
    vsum (fun j : Fin n => if i.val = j.val then f j else 0) = f i := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ k ih =>
    rw [vsum]
    cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ i.isLt) with
    | inl hlt =>
      have hne : i.val ≠ k := Nat.ne_of_lt hlt
      have hlast : (if i.val = k then f ⟨k, Nat.lt_succ_self k⟩ else 0) = 0 := iteNeg hne
      have hrec := ih ⟨i.val, hlt⟩ (fun j : Fin k => f j.castSucc)
      rw [hlast, Int.add_zero]
      exact hrec
    | inr heq =>
      have hzeros : vsum (fun j : Fin k => if i.val = j.castSucc.val then f j.castSucc else 0) = 0 := by
        rw [vsum_congr (fun j : Fin k => iteNeg (by rw [heq]; exact Nat.ne_of_gt j.isLt))]
        exact vsum_zero k
      have hlast : (if i.val = k then f ⟨k, Nat.lt_succ_self k⟩ else 0) = f ⟨k, Nat.lt_succ_self k⟩ :=
        itePos heq
      rw [hzeros, za, hlast]
      exact congrArg f (Fin.ext heq.symm)

theorem dot_comm {n : Nat} (x y : Vec n) : dot x y = dot y x :=
  vsum_congr (fun _ => mc _ _)

theorem dot_add_right {n : Nat} (x y z : Vec n) :
    dot x (vecAdd y z) = dot x y + dot x z := by
  unfold dot vecAdd
  rw [← vsum_add]
  exact vsum_congr (fun i => dist (x i) (y i) (z i))

theorem dot_add_left {n : Nat} (x y z : Vec n) :
    dot (vecAdd x y) z = dot x z + dot y z := by
  rw [dot_comm, dot_add_right, dot_comm z x, dot_comm z y]

theorem dot_sub_right {n : Nat} (x y z : Vec n) :
    dot x (vecSub y z) = dot x y - dot x z := by
  unfold dot vecSub
  rw [← vsum_sub]
  exact vsum_congr (fun i => ds (x i) (y i) (z i))

theorem dot_scale_right {n : Nat} (x : Vec n) (c : Int) (y : Vec n) :
    dot x (vecScale c y) = c * dot x y := by
  unfold dot vecScale
  rw [← vsum_scale]
  exact vsum_congr (fun i => ml (x i) c (y i))

theorem dot_scale_left {n : Nat} (c : Int) (x y : Vec n) :
    dot (vecScale c x) y = c * dot x y := by
  rw [dot_comm, dot_scale_right, dot_comm]

theorem normSq_nonneg {n : Nat} (x : Vec n) : 0 ≤ normSq x :=
  vsum_nonneg (fun i => sqNN (x i))

theorem normSq_pos {n : Nat} {x : Vec n} (hx : ∃ i, x i ≠ 0) : 0 < normSq x := by
  obtain ⟨i, hi⟩ := hx
  exact vsum_pos_of_nonneg_exists (fun j => sqNN (x j)) ⟨i, sqPos hi⟩

theorem symmetric_dot_exchange {n : Nat} {H : Mat n} (hS : Symmetric H) (x y : Vec n) :
    dot x (matVec H y) = dot y (matVec H x) := by
  unfold dot matVec
  calc
    vsum (fun i => x i * vsum (fun j => H i j * y j))
        = vsum (fun i => vsum (fun j => x i * (H i j * y j))) :=
          vsum_congr (fun i => (vsum_scale (x i) _).symm)
    _ = vsum (fun j => vsum (fun i => x i * (H i j * y j))) := vsum_exchange _
    _ = vsum (fun j => vsum (fun i => y j * (H j i * x i))) :=
          vsum_congr (fun j => vsum_congr (fun i => by
            rw [hS i j]
            simp only [-eq_self, ma, ml, mc] <;> rfl))
    _ = vsum (fun j => y j * vsum (fun i => H j i * x i)) :=
          vsum_congr (fun j => vsum_scale (y j) _)

theorem quadForm_add {n : Nat} {H : Mat n} (hS : Symmetric H) (x y : Vec n) :
    quadForm H (vecAdd x y) = quadForm H x + 2 * dot y (matVec H x) + quadForm H y := by
  unfold quadForm
  have hmv : ∀ i, matVec H (vecAdd x y) i = vecAdd (matVec H x) (matVec H y) i :=
    fun i => dot_add_right (H i) x y
  have h1 : dot (vecAdd x y) (matVec H (vecAdd x y)) =
      dot (vecAdd x y) (vecAdd (matVec H x) (matVec H y)) :=
    vsum_congr (fun i => congrArg (vecAdd x y i * ·) (hmv i))
  rw [h1, dot_add_left, dot_add_right, dot_add_right, symmetric_dot_exchange hS x y, twoMul]
  simp only [-eq_self, aa, al, ac] <;> rfl

theorem normSq_add {n : Nat} (x y : Vec n) :
    normSq (vecAdd x y) = normSq x + 2 * dot y x + normSq y := by
  unfold normSq
  rw [dot_add_left, dot_add_right, dot_add_right, dot_comm x y, twoMul]
  simp only [-eq_self, aa, al, ac] <;> rfl

theorem rmatMul_assoc {m k p n : Nat} (A : RMat m k) (B : RMat k p) (C : RMat p n) :
    MatEq (rmatMul (rmatMul A B) C) (rmatMul A (rmatMul B C)) := by
  intro i j
  unfold rmatMul
  calc
    vsum (fun t => vsum (fun s => A i s * B s t) * C t j)
        = vsum (fun t => vsum (fun s => (A i s * B s t) * C t j)) :=
          vsum_congr (fun t => (vsum_scale_right _ (C t j)).symm)
    _ = vsum (fun s => vsum (fun t => (A i s * B s t) * C t j)) := vsum_exchange _
    _ = vsum (fun s => vsum (fun t => A i s * (B s t * C t j))) :=
          vsum_congr (fun s => vsum_congr (fun t => ma _ _ _))
    _ = vsum (fun s => A i s * vsum (fun t => B s t * C t j)) :=
          vsum_congr (fun s => vsum_scale (A i s) _)

theorem rmatMul_congr {m k n : Nat} {A A' : RMat m k} {B B' : RMat k n}
    (hA : MatEq A A') (hB : MatEq B B') : MatEq (rmatMul A B) (rmatMul A' B') := by
  intro i j
  exact vsum_congr (fun t => by rw [hA i t, hB t j])

theorem rmatMul_id_left {m n : Nat} (A : RMat m n) :
    MatEq (rmatMul (rmatId m) A) A := by
  intro i j
  unfold rmatMul rmatId
  calc
    vsum (fun t => (if i.val = t.val then (1 : Int) else 0) * A t j)
        = vsum (fun t => if i.val = t.val then A t j else 0) :=
          vsum_congr (fun t => by
            by_cases h : i.val = t.val
            · rw [itePos h, itePos h, Int.one_mul]
            · rw [iteNeg h, iteNeg h, mz])
    _ = A i j := vsum_single i (fun t => A t j)

theorem rmatMul_id_right {m n : Nat} (A : RMat m n) :
    MatEq (rmatMul A (rmatId n)) A := by
  intro i j
  unfold rmatMul rmatId
  calc
    vsum (fun t => A i t * (if t.val = j.val then (1 : Int) else 0))
        = vsum (fun t => if j.val = t.val then A i t else 0) :=
          vsum_congr (fun t => by
            by_cases h : j.val = t.val
            · rw [itePos h.symm, itePos h, mo]
            · rw [iteNeg (fun e => h e.symm), iteNeg h, Int.mul_zero])
    _ = A i j := vsum_single j (fun t => A i t)

theorem rmatMul_scale_left {m k n : Nat} (c : Int) (A : RMat m k) (B : RMat k n) :
    MatEq (rmatMul (rmatScale c A) B) (rmatScale c (rmatMul A B)) := by
  intro i j
  unfold rmatMul rmatScale
  rw [← vsum_scale]
  exact vsum_congr (fun t => ma c (A i t) (B t j))

theorem rmatMul_scale_right {m k n : Nat} (A : RMat m k) (c : Int) (B : RMat k n) :
    MatEq (rmatMul A (rmatScale c B)) (rmatScale c (rmatMul A B)) := by
  intro i j
  unfold rmatMul rmatScale
  rw [← vsum_scale]
  exact vsum_congr (fun t => ml (A i t) c (B t j))

theorem rmatMul_add_left {m k n : Nat} (A B : RMat m k) (C : RMat k n) :
    MatEq (rmatMul (rmatAdd A B) C) (rmatAdd (rmatMul A C) (rmatMul B C)) := by
  intro i j
  unfold rmatMul rmatAdd
  rw [← vsum_add]
  exact vsum_congr (fun t => disr (A i t) (B i t) (C t j))

theorem rmatMul_add_right {m k n : Nat} (A : RMat m k) (B C : RMat k n) :
    MatEq (rmatMul A (rmatAdd B C)) (rmatAdd (rmatMul A B) (rmatMul A C)) := by
  intro i j
  unfold rmatMul rmatAdd
  rw [← vsum_add]
  exact vsum_congr (fun t => dist (A i t) (B t j) (C t j))

theorem rmatMul_sub_left {m k n : Nat} (A B : RMat m k) (C : RMat k n) :
    MatEq (rmatMul (rmatSub A B) C) (rmatSub (rmatMul A C) (rmatMul B C)) := by
  intro i j
  unfold rmatMul rmatSub
  rw [← vsum_sub]
  exact vsum_congr (fun t => sd (A i t) (B i t) (C t j))

theorem rmatMul_sub_right {m k n : Nat} (A : RMat m k) (B C : RMat k n) :
    MatEq (rmatMul A (rmatSub B C)) (rmatSub (rmatMul A B) (rmatMul A C)) := by
  intro i j
  unfold rmatMul rmatSub
  rw [← vsum_sub]
  exact vsum_congr (fun t => ds (A i t) (B t j) (C t j))

theorem rmatTrace_mul_comm {m n : Nat} (A : RMat m n) (B : RMat n m) :
    rmatTrace (rmatMul A B) = rmatTrace (rmatMul B A) := by
  unfold rmatTrace rmatMul
  rw [vsum_exchange]
  exact vsum_congr (fun j => vsum_congr (fun i => mc (A i j) (B j i)))

theorem rmatTrace_scale_id (n : Nat) (d : Int) :
    rmatTrace (rmatScale d (rmatId n)) = ↑n * d := by
  unfold rmatTrace rmatScale rmatId
  rw [vsum_congr (fun i : Fin n => by rw [itePos rfl, mo])]
  exact vsum_const d

theorem frobSq_nonneg {m n : Nat} (A : RMat m n) : 0 ≤ frobSq A :=
  vsum_nonneg (fun i => normSq_nonneg (A i))

theorem frobSq_pos {m n : Nat} {A : RMat m n} (hA : MatNe A (rmatZero m n)) :
    0 < frobSq A := by
  obtain ⟨i, j, hij⟩ := hA
  exact vsum_pos_of_nonneg_exists (fun r => normSq_nonneg (A r)) ⟨i, normSq_pos ⟨j, hij⟩⟩

theorem matTraceQuad_nonneg {m n : Nat} {H : Mat n} (hPSD : MatPSD H) (A : RMat m n) :
    0 ≤ matTraceQuad H A :=
  vsum_nonneg (fun i => hPSD (A i))

theorem frobInner_zero_of_eq {m n : Nat} (A B C : RMat m n) (hBC : MatEq B C) :
    frobInner A (rmatSub B C) = 0 := by
  unfold frobInner dot rmatSub
  rw [vsum_congr (fun i => vsum_congr (fun j => by rw [hBC i j, subSelf, Int.mul_zero]))]
  rw [vsum_congr (fun _ => vsum_zero n)]
  exact vsum_zero m

/-! ## Section 1: Variational Optimality of Smooth Woodbury–Tikhonov `WT-NREM` -/

/-- Cleared quadratic synaptic-homeostasis functional
    `L_tilde(X) = a_d * g_d^2 * tr((X - W) H (X - W)^T) + a_n * ||g_d X - g_n W||_F^2`,
    representing `(a_d * g_d^2) * L(X)` for `a = a_n / a_d`, `gamma = g_n / g_d`. -/
def wtClearedObj {m n : Nat} (H : Mat n) (W X : RMat m n) (a_n a_d g_n g_d : Int) : Int :=
  a_d * (g_d * g_d) * matTraceQuad H (rmatSub X W) +
    a_n * frobSq (rmatSub (rmatScale g_d X) (rmatScale g_n W))

/-- Cleared normal equation `g_d * W_* * (a_d * H + a_n * I) = W * (a_d * g_d * H + a_n * g_n * I)`. -/
def WtNormalEq {m n : Nat} (H : Mat n) (W Wstar : RMat m n) (a_n a_d g_n g_d : Int) : Prop :=
  MatEq
    (rmatMul (rmatScale g_d Wstar) (rmatAdd (rmatScale a_d H) (rmatScale a_n (rmatId n))))
    (rmatMul W (rmatAdd (rmatScale (a_d * g_d) H) (rmatScale (a_n * g_n) (rmatId n))))

private theorem row_wt_cross_zero {m n : Nat} {H : Mat n} (hS : Symmetric H)
    {W Wstar : RMat m n} {a_n a_d g_n g_d : Int}
    (hNorm : WtNormalEq H W Wstar a_n a_d g_n g_d) (i : Fin m) (D : Vec n) :
    a_d * g_d * dot D (matVec H (vecSub (Wstar i) (W i))) +
      a_n * dot D (vecSub (vecScale g_d (Wstar i)) (vecScale g_n (W i))) = 0 := by
  have hrow : ∀ j : Fin n,
      a_d * g_d * matVec H (vecSub (Wstar i) (W i)) j +
        a_n * vecSub (vecScale g_d (Wstar i)) (vecScale g_n (W i)) j = 0 := by
    intro j
    have heq := hNorm i j
    unfold rmatMul rmatAdd rmatScale rmatId at heq
    have hL :
        vsum (fun t => g_d * Wstar i t * (a_d * H t j + a_n * (if t.val = j.val then (1 : Int) else 0)))
          = a_d * g_d * matVec H (Wstar i) j + a_n * (g_d * Wstar i j) := by
      have hsplit :
          vsum (fun t => g_d * Wstar i t * (a_d * H t j + a_n * (if t.val = j.val then (1 : Int) else 0)))
            = vsum (fun t => g_d * Wstar i t * (a_d * H t j)) +
              vsum (fun t => g_d * Wstar i t * (a_n * (if t.val = j.val then (1 : Int) else 0))) := by
        rw [← vsum_add]
        exact vsum_congr (fun t => dist _ _ _)
      rw [hsplit]
      have h1 : vsum (fun t => g_d * Wstar i t * (a_d * H t j)) = a_d * g_d * matVec H (Wstar i) j := by
        unfold matVec dot
        rw [← vsum_scale]
        exact vsum_congr (fun t => by
          rw [hS j t]
          simp only [-eq_self, ma, ml, mc] <;> rfl)
      have h2 : vsum (fun t => g_d * Wstar i t * (a_n * (if t.val = j.val then (1 : Int) else 0)))
          = a_n * (g_d * Wstar i j) := by
        calc
          vsum (fun t => g_d * Wstar i t * (a_n * (if t.val = j.val then (1 : Int) else 0)))
              = vsum (fun t => if j.val = t.val then a_n * (g_d * Wstar i t) else 0) :=
                vsum_congr (fun t => by
                  by_cases h : j.val = t.val
                  · rw [itePos h.symm, itePos h, mo, mc]
                  · rw [iteNeg (fun e => h e.symm), iteNeg h, Int.mul_zero, Int.mul_zero])
          _ = a_n * (g_d * Wstar i j) := vsum_single j (fun t => a_n * (g_d * Wstar i t))
      rw [h1, h2]
    have hR :
        vsum (fun t => W i t * (a_d * g_d * H t j + a_n * g_n * (if t.val = j.val then (1 : Int) else 0)))
          = a_d * g_d * matVec H (W i) j + a_n * (g_n * W i j) := by
      have hsplit :
          vsum (fun t => W i t * (a_d * g_d * H t j + a_n * g_n * (if t.val = j.val then (1 : Int) else 0)))
            = vsum (fun t => W i t * (a_d * g_d * H t j)) +
              vsum (fun t => W i t * (a_n * g_n * (if t.val = j.val then (1 : Int) else 0))) := by
        rw [← vsum_add]
        exact vsum_congr (fun t => dist _ _ _)
      rw [hsplit]
      have h1 : vsum (fun t => W i t * (a_d * g_d * H t j)) = a_d * g_d * matVec H (W i) j := by
        unfold matVec dot
        rw [← vsum_scale]
        exact vsum_congr (fun t => by
          rw [hS j t]
          simp only [-eq_self, ma, ml, mc] <;> rfl)
      have h2 : vsum (fun t => W i t * (a_n * g_n * (if t.val = j.val then (1 : Int) else 0)))
          = a_n * (g_n * W i j) := by
        calc
          vsum (fun t => W i t * (a_n * g_n * (if t.val = j.val then (1 : Int) else 0)))
              = vsum (fun t => if j.val = t.val then a_n * (g_n * W i t) else 0) :=
                vsum_congr (fun t => by
                  by_cases h : j.val = t.val
                  · rw [itePos h.symm, itePos h, mo]; simp only [-eq_self, ma, ml, mc] <;> rfl
                  · rw [iteNeg (fun e => h e.symm), iteNeg h, Int.mul_zero, Int.mul_zero])
          _ = a_n * (g_n * W i j) := vsum_single j (fun t => a_n * (g_n * W i t))
      rw [h1, h2]
    rw [hL, hR] at heq
    have hsub : matVec H (vecSub (Wstar i) (W i)) j = matVec H (Wstar i) j - matVec H (W i) j :=
      dot_sub_right (H j) (Wstar i) (W i)
    rw [hsub]
    unfold vecSub vecScale
    rw [ds, ds]
    have hdiff : (a_d * g_d * matVec H (Wstar i) j + a_n * (g_d * Wstar i j)) -
        (a_d * g_d * matVec H (W i) j + a_n * (g_n * W i j)) = 0 := by
      rw [heq, subSelf]
    rw [← hdiff]
    simp only [-eq_self, Int.sub_eq_add_neg, negSum, aa, al, ac] <;> rfl
  calc
    a_d * g_d * dot D (matVec H (vecSub (Wstar i) (W i))) +
        a_n * dot D (vecSub (vecScale g_d (Wstar i)) (vecScale g_n (W i)))
        = vsum (fun j => D j * (a_d * g_d * matVec H (vecSub (Wstar i) (W i)) j +
            a_n * vecSub (vecScale g_d (Wstar i)) (vecScale g_n (W i)) j)) := by
          unfold dot
          rw [← vsum_scale, ← vsum_scale, ← vsum_add]
          exact vsum_congr (fun j => by rw [dist]; simp only [-eq_self, ma, ml, mc] <;> rfl)
    _ = vsum (fun _ => (0 : Int)) :=
          vsum_congr (fun j => by rw [hrow j, Int.mul_zero])
    _ = 0 := vsum_zero n

/-- Exact square-completion identity for smooth `WT-NREM` over arbitrary matrix dimensions `m × n`. -/
theorem wt_square_completion {m n : Nat} {H : Mat n} (hS : Symmetric H)
    (W W' Wstar : RMat m n) (a_n a_d g_n g_d : Int)
    (hNorm : WtNormalEq H W Wstar a_n a_d g_n g_d) :
    wtClearedObj H W W' a_n a_d g_n g_d - wtClearedObj H W Wstar a_n a_d g_n g_d =
      (g_d * g_d) * (a_d * matTraceQuad H (rmatSub W' Wstar) + a_n * frobSq (rmatSub W' Wstar)) := by
  unfold wtClearedObj matTraceQuad frobSq frobInner
  rw [← vsum_scale, ← vsum_scale, ← vsum_scale, ← vsum_scale, ← vsum_add, ← vsum_add,
      ← vsum_sub, ← vsum_scale, ← vsum_scale, ← vsum_add, ← vsum_scale]
  apply vsum_congr
  intro i
  let D : Vec n := vecSub (W' i) (Wstar i)
  have hdecomp1 : ∀ j, rmatSub W' W i j = vecAdd (vecSub (Wstar i) (W i)) D j := by
    intro j
    change W' i j - W i j = (Wstar i j - W i j) + (W' i j - Wstar i j)
    rw [Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.sub_eq_add_neg]
    calc
      W' i j + -W i j = (Wstar i j + (-Wstar i j + W' i j)) + -W i j := by rw [cancel]
      _ = (Wstar i j + -W i j) + (W' i j + -Wstar i j) := by simp only [-eq_self, aa, al, ac] <;> rfl
  have hdecomp2 : ∀ j,
      rmatSub (rmatScale g_d W') (rmatScale g_n W) i j =
        vecAdd (vecSub (vecScale g_d (Wstar i)) (vecScale g_n (W i))) (vecScale g_d D) j := by
    intro j
    change g_d * W' i j - g_n * W i j = (g_d * Wstar i j - g_n * W i j) + g_d * (W' i j - Wstar i j)
    rw [ds]
    rw [Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.sub_eq_add_neg]
    calc
      g_d * W' i j + -(g_n * W i j)
          = (g_d * Wstar i j + (-(g_d * Wstar i j) + g_d * W' i j)) + -(g_n * W i j) := by rw [cancel]
      _ = (g_d * Wstar i j + -(g_n * W i j)) + (g_d * W' i j + -(g_d * Wstar i j)) := by
            simp only [-eq_self, aa, al, ac] <;> rfl
  have hq : quadForm H (rmatSub W' W i) =
      quadForm H (vecSub (Wstar i) (W i)) +
        2 * dot D (matVec H (vecSub (Wstar i) (W i))) + quadForm H D := by
    have hEq : quadForm H (rmatSub W' W i) = quadForm H (vecAdd (vecSub (Wstar i) (W i)) D) := by
      unfold quadForm matVec dot
      exact vsum_congr (fun r => by
        rw [hdecomp1 r]
        exact congrArg (_ * ·) (vsum_congr (fun c => congrArg (_ * ·) (hdecomp1 c))))
    rw [hEq, quadForm_add hS]
  have hn : normSq (rmatSub (rmatScale g_d W') (rmatScale g_n W) i) =
      normSq (vecSub (vecScale g_d (Wstar i)) (vecScale g_n (W i))) +
        2 * g_d * dot D (vecSub (vecScale g_d (Wstar i)) (vecScale g_n (W i))) +
        (g_d * g_d) * normSq D := by
    have hEq : normSq (rmatSub (rmatScale g_d W') (rmatScale g_n W) i) =
        normSq (vecAdd (vecSub (vecScale g_d (Wstar i)) (vecScale g_n (W i))) (vecScale g_d D)) := by
      unfold normSq dot
      exact vsum_congr (fun r => by rw [hdecomp2 r])
    rw [hEq, normSq_add, dot_scale_left]
    have hns : normSq (vecScale g_d D) = (g_d * g_d) * normSq D := by
      unfold normSq
      rw [dot_scale_left, dot_scale_right, ma]
    rw [hns, ← ma 2 g_d]
  have hcross := row_wt_cross_zero hS hNorm i D
  change a_d * (g_d * g_d) * quadForm H (rmatSub W' W i) +
      a_n * normSq (rmatSub (rmatScale g_d W') (rmatScale g_n W) i) -
    (a_d * (g_d * g_d) * quadForm H (vecSub (Wstar i) (W i)) +
      a_n * normSq (vecSub (vecScale g_d (Wstar i)) (vecScale g_n (W i)))) =
    (g_d * g_d) * (a_d * quadForm H D + a_n * normSq D)
  rw [hq, hn]
  have hzero :
      2 * g_d * (a_d * g_d * dot D (matVec H (vecSub (Wstar i) (W i))) +
        a_n * dot D (vecSub (vecScale g_d (Wstar i)) (vecScale g_n (W i)))) = 0 := by
    rw [hcross, Int.mul_zero]
  rw [dist, dist, dist, dist]
  have hcross_eq :
      a_d * (g_d * g_d) * (2 * dot D (matVec H (vecSub (Wstar i) (W i)))) +
        a_n * (2 * g_d * dot D (vecSub (vecScale g_d (Wstar i)) (vecScale g_n (W i)))) = 0 := by
    rw [← hzero, dist]
    have t1 : a_d * (g_d * g_d) * (2 * dot D (matVec H (vecSub (Wstar i) (W i)))) =
        2 * g_d * (a_d * g_d * dot D (matVec H (vecSub (Wstar i) (W i)))) := by
      simp only [-eq_self, ma, ml, mc] <;> rfl
    have t2 : a_n * (2 * g_d * dot D (vecSub (vecScale g_d (Wstar i)) (vecScale g_n (W i)))) =
        2 * g_d * (a_n * dot D (vecSub (vecScale g_d (Wstar i)) (vecScale g_n (W i)))) := by
      simp only [-eq_self, ma, ml, mc] <;> rfl
    rw [t1, t2]
  have hsub_step :
      (a_d * (g_d * g_d) * quadForm H (vecSub (Wstar i) (W i)) +
        a_d * (g_d * g_d) * (2 * dot D (matVec H (vecSub (Wstar i) (W i)))) +
        a_d * (g_d * g_d) * quadForm H D +
        (a_n * normSq (vecSub (vecScale g_d (Wstar i)) (vecScale g_n (W i))) +
          a_n * (2 * g_d * dot D (vecSub (vecScale g_d (Wstar i)) (vecScale g_n (W i)))) +
          a_n * ((g_d * g_d) * normSq D))) -
      (a_d * (g_d * g_d) * quadForm H (vecSub (Wstar i) (W i)) +
        a_n * normSq (vecSub (vecScale g_d (Wstar i)) (vecScale g_n (W i)))) =
      (a_d * (g_d * g_d) * (2 * dot D (matVec H (vecSub (Wstar i) (W i)))) +
        a_n * (2 * g_d * dot D (vecSub (vecScale g_d (Wstar i)) (vecScale g_n (W i))))) +
      (g_d * g_d) * (a_d * quadForm H D + a_n * normSq D) := by
    rw [dist]
    have hrearr :
        a_d * (g_d * g_d) * quadForm H (vecSub (Wstar i) (W i)) +
          a_d * (g_d * g_d) * (2 * dot D (matVec H (vecSub (Wstar i) (W i)))) +
          a_d * (g_d * g_d) * quadForm H D +
          (a_n * normSq (vecSub (vecScale g_d (Wstar i)) (vecScale g_n (W i))) +
            a_n * (2 * g_d * dot D (vecSub (vecScale g_d (Wstar i)) (vecScale g_n (W i)))) +
            a_n * ((g_d * g_d) * normSq D)) =
        ((a_d * (g_d * g_d) * (2 * dot D (matVec H (vecSub (Wstar i) (W i)))) +
          a_n * (2 * g_d * dot D (vecSub (vecScale g_d (Wstar i)) (vecScale g_n (W i))))) +
         ((g_d * g_d) * (a_d * quadForm H D) + (g_d * g_d) * (a_n * normSq D))) +
        (a_d * (g_d * g_d) * quadForm H (vecSub (Wstar i) (W i)) +
          a_n * normSq (vecSub (vecScale g_d (Wstar i)) (vecScale g_n (W i)))) := by
      have s1 : a_d * (g_d * g_d) * quadForm H D = (g_d * g_d) * (a_d * quadForm H D) := by
        simp only [-eq_self, ma, ml, mc] <;> rfl
      have s2 : a_n * ((g_d * g_d) * normSq D) = (g_d * g_d) * (a_n * normSq D) := by
        simp only [-eq_self, ma, ml, mc] <;> rfl
      rw [s1, s2]
      simp only [-eq_self, aa, al, ac] <;> rfl
    rw [hrearr, addSub]
  rw [hsub_step, hcross_eq, za]

/-- Global variational optimality: `L_tilde(W') >= L_tilde(W_*)` for any symmetric PSD `H`. -/
theorem wt_global_min_ge {m n : Nat} {H : Mat n} (hS : Symmetric H) (hPSD : MatPSD H)
    (W W' Wstar : RMat m n) {a_n a_d g_n g_d : Int}
    (han : 0 < a_n) (had : 0 < a_d)
    (hNorm : WtNormalEq H W Wstar a_n a_d g_n g_d) :
    wtClearedObj H W Wstar a_n a_d g_n g_d ≤ wtClearedObj H W W' a_n a_d g_n g_d := by
  apply leSub.mpr
  rw [wt_square_completion hS W W' Wstar a_n a_d g_n g_d hNorm]
  exact nnMul (sqNN g_d)
    (nnAdd (nnMul (nonneg had) (matTraceQuad_nonneg hPSD _))
      (nnMul (nonneg han) (frobSq_nonneg _)))

/-- Strict excess positivity for any perturbation `W' != W_*` when `a_n, a_d, g_d > 0`. -/
theorem wt_strict_excess_pos {m n : Nat} {H : Mat n} (hS : Symmetric H) (hPSD : MatPSD H)
    (W W' Wstar : RMat m n) {a_n a_d g_n g_d : Int}
    (han : 0 < a_n) (had : 0 < a_d) (hgd : 0 < g_d)
    (hNorm : WtNormalEq H W Wstar a_n a_d g_n g_d) (hne : MatNe W' Wstar) :
    wtClearedObj H W Wstar a_n a_d g_n g_d < wtClearedObj H W W' a_n a_d g_n g_d := by
  apply ltSub.mpr
  rw [wt_square_completion hS W W' Wstar a_n a_d g_n g_d hNorm]
  obtain ⟨i, j, hij⟩ := hne
  have hDne : MatNe (rmatSub W' Wstar) (rmatZero m n) := ⟨i, j, subNeZero hij⟩
  exact posMul (posMul hgd hgd)
    (nnAddPos (nnMul (nonneg had) (matTraceQuad_nonneg hPSD _))
      (posMul han (frobSq_pos hDne)))

/-- Uniqueness of the `WT-NREM` global minimizer among all solutions of the normal equation. -/
theorem wt_minimizer_unique {m n : Nat} {H : Mat n} (hS : Symmetric H) (hPSD : MatPSD H)
    (W W1 W2 : RMat m n) {a_n a_d g_n g_d : Int}
    (han : 0 < a_n) (had : 0 < a_d) (hgd : 0 < g_d)
    (h1 : WtNormalEq H W W1 a_n a_d g_n g_d)
    (h2 : WtNormalEq H W W2 a_n a_d g_n g_d) :
    MatEq W1 W2 := by
  intro i j
  by_cases hij : W1 i j = W2 i j
  · exact hij
  · have hlt1 := wt_strict_excess_pos hS hPSD W W1 W2 han had hgd h2 ⟨i, j, hij⟩
    have hlt2 := wt_strict_excess_pos hS hPSD W W2 W1 han had hgd h1 ⟨i, j, fun e => hij e.symm⟩
    exact False.elim (ltIrrefl (ltChain hlt1 hlt2))

/-- Exact AM–GM mode distortion ceiling residual:
    `(g_d - g_n)^2 * a_n * (a_d * lam + a_n)^2 - 4 * (g_d - g_n)^2 * a_n^2 * (a_d * lam)`
    `= (g_d - g_n)^2 * a_n * (a_d * lam - a_n)^2`. -/
theorem wt_mode_ceiling_residual (lam a_n a_d g_n g_d : Int) :
    (g_d - g_n) * (g_d - g_n) * a_n * ((a_d * lam + a_n) * (a_d * lam + a_n)) -
      4 * ((g_d - g_n) * (g_d - g_n) * (a_n * a_n) * (a_d * lam)) =
    (g_d - g_n) * (g_d - g_n) * a_n * ((a_d * lam - a_n) * (a_d * lam - a_n)) := by
  have hbase := amgm_sq_identity (a_d * lam) a_n
  have hterm :
      4 * ((g_d - g_n) * (g_d - g_n) * (a_n * a_n) * (a_d * lam)) =
        (g_d - g_n) * (g_d - g_n) * a_n * (4 * (a_d * lam * a_n)) := by
    simp only [-eq_self, ma, ml, mc] <;> rfl
  rw [hterm, ← ds, hbase]

/-- Universal mode distortion ceiling `lambda * (1 - F_WT(lambda))^2 <= (1 - gamma)^2 * a / 4`. -/
theorem wt_mode_ceiling_le (lam a_n a_d g_n g_d : Int) (han : 0 < a_n) :
    4 * ((g_d - g_n) * (g_d - g_n) * (a_n * a_n) * (a_d * lam)) ≤
      (g_d - g_n) * (g_d - g_n) * a_n * ((a_d * lam + a_n) * (a_d * lam + a_n)) := by
  apply leSub.mpr
  rw [wt_mode_ceiling_residual]
  exact nnMul (nnMul (sqNN (g_d - g_n)) (nonneg han)) (sqNN (a_d * lam - a_n))

/-- Exact attainment of the distortion ceiling at `a_d * lam = a_n` (i.e. `lambda = a`). -/
theorem wt_mode_ceiling_attained {lam a_n a_d g_n g_d : Int} (hEq : a_d * lam = a_n) :
    4 * ((g_d - g_n) * (g_d - g_n) * (a_n * a_n) * (a_d * lam)) =
      (g_d - g_n) * (g_d - g_n) * a_n * ((a_d * lam + a_n) * (a_d * lam + a_n)) := by
  have hr := wt_mode_ceiling_residual lam a_n a_d g_n g_d
  have hr0 : (g_d - g_n) * (g_d - g_n) * a_n * ((a_d * lam - a_n) * (a_d * lam - a_n)) = 0 := by
    rw [hEq, subSelf, Int.mul_zero, Int.mul_zero]
  rw [hr0] at hr
  exact (eqOfSubZero hr).symm

/-- Strict inequality below the ceiling whenever `lambda != a` and `gamma != 1, a > 0`. -/
theorem wt_mode_ceiling_strict_lt {lam a_n a_d g_n g_d : Int}
    (han : 0 < a_n) (hgne : g_d ≠ g_n) (hlne : a_d * lam ≠ a_n) :
    4 * ((g_d - g_n) * (g_d - g_n) * (a_n * a_n) * (a_d * lam)) <
      (g_d - g_n) * (g_d - g_n) * a_n * ((a_d * lam + a_n) * (a_d * lam + a_n)) := by
  apply ltSub.mpr
  rw [wt_mode_ceiling_residual]
  exact posMul (posMul (sqPos (subNeZero hgne)) han) (sqPos (subNeZero hlne))

/-- Characterization of ceiling attainment: for `gamma != 1` and `a > 0`, equality holds iff `lambda = a`. -/
theorem wt_mode_ceiling_iff {lam a_n a_d g_n g_d : Int}
    (han : 0 < a_n) (hgne : g_d ≠ g_n) :
    4 * ((g_d - g_n) * (g_d - g_n) * (a_n * a_n) * (a_d * lam)) =
      (g_d - g_n) * (g_d - g_n) * a_n * ((a_d * lam + a_n) * (a_d * lam + a_n)) ↔
    a_d * lam = a_n := by
  constructor
  · intro heq
    by_cases hl : a_d * lam = a_n
    · exact hl
    · exact False.elim (neOfLt (wt_mode_ceiling_strict_lt han hgne hl) heq)
  · exact wt_mode_ceiling_attained

/-- Exact cleared mode total objective minimum:
    `lam * (1 - F)^2 + a * (F - gamma)^2 = (1 - gamma)^2 * a * lam / (lam + a)`. -/
theorem wt_mode_min_objective (lam a_n a_d g_n g_d : Int) :
    (a_d * lam) * ((g_d - g_n) * a_n * ((g_d - g_n) * a_n)) +
      a_n * ((g_d - g_n) * (a_d * lam) * ((g_d - g_n) * (a_d * lam))) =
    (g_d - g_n) * (g_d - g_n) * a_n * (a_d * lam) * (a_d * lam + a_n) := by
  rw [dist]
  have t1 : (a_d * lam) * ((g_d - g_n) * a_n * ((g_d - g_n) * a_n)) =
      (g_d - g_n) * (g_d - g_n) * a_n * (a_d * lam) * a_n := by
    simp only [-eq_self, ma, ml, mc] <;> rfl
  have t2 : a_n * ((g_d - g_n) * (a_d * lam) * ((g_d - g_n) * (a_d * lam))) =
      (g_d - g_n) * (g_d - g_n) * a_n * (a_d * lam) * (a_d * lam) := by
    simp only [-eq_self, ma, ml, mc] <;> rfl
  rw [t1, t2, ac]

/-! ### Section 1 Concrete 2×2 Witness -/

def wtH2 : Mat 2 := fun i j =>
  match i.val, j.val with
  | 0, 0 => 2
  | 0, 1 => 1
  | 1, 0 => 1
  | _, _ => 2

def wtW2Scaled : RMat 2 2 := fun i j =>
  match i.val, j.val with
  | 0, 0 => 30
  | 0, 1 => 15
  | 1, 0 => -15
  | _, _ => 60

def wtWstar2Scaled : RMat 2 2 := fun i j =>
  match i.val, j.val with
  | 0, 0 => 22
  | 0, 1 => 13
  | 1, 0 => -5
  | _, _ => 40

def wtD2Scaled : RMat 2 2 := fun i j =>
  match i.val, j.val with
  | 0, 0 => 15
  | 0, 1 => -15
  | 1, 0 => 0
  | _, _ => 15

theorem wt_witness_2x2_normal_and_excess :
    WtNormalEq wtH2 wtW2Scaled wtWstar2Scaled 3 2 1 3 ∧
    wtClearedObj wtH2 wtW2Scaled (rmatAdd wtWstar2Scaled wtD2Scaled) 3 2 1 3 -
      wtClearedObj wtH2 wtW2Scaled wtWstar2Scaled 3 2 1 3 = 153 * 225 := by
  constructor
  · exact fin2_all (fin2_all rfl rfl) (fin2_all rfl rfl)
  · rfl

/-! ## Section 2: Unihemispheric Slow-Wave Sleep (`USWS`) and Sparse MoE Coupling -/

/-- Block quadratic form for symmetric block matrix `[[A, B], [B^T, C]]` on `(x, y)`. -/
def blockQuad {nA nB : Nat} (A : Mat nA) (B : RMat nA nB) (C : Mat nB)
    (x : Vec nA) (y : Vec nB) : Int :=
  quadForm A x + 2 * vsum (fun i => x i * dot (B i) y) + quadForm C y

/-- General `nA × nB` cleared Schur-complement quadratic identity:
    if `A z = - d * B y`, then `Q_H(z, d y) = d^2 y^T C y + d z^T B y`. -/
theorem usws_block_schur_identity {nA nB : Nat} (A : Mat nA) (B : RMat nA nB) (C : Mat nB)
    (z : Vec nA) (y : Vec nB) (d : Int)
    (hSolve : ∀ i : Fin nA, matVec A z i = -(d * dot (B i) y)) :
    blockQuad A B C z (vecScale d y) =
      (d * d) * quadForm C y + d * vsum (fun i => z i * dot (B i) y) := by
  unfold blockQuad
  have h1 : quadForm A z = -(d * vsum (fun i => z i * dot (B i) y)) := by
    unfold quadForm dot
    calc
      vsum (fun i => z i * matVec A z i)
          = vsum (fun i => z i * -(d * dot (B i) y)) :=
            vsum_congr (fun i => congrArg (z i * ·) (hSolve i))
      _ = vsum (fun i => (-d) * (z i * dot (B i) y)) :=
            vsum_congr (fun i => by rw [nm, mn, ml (z i) d])
      _ = (-d) * vsum (fun i => z i * dot (B i) y) := vsum_scale (-d) _
      _ = -(d * vsum (fun i => z i * dot (B i) y)) := mn d _
  have h2 : vsum (fun i => z i * dot (B i) (vecScale d y)) =
      d * vsum (fun i => z i * dot (B i) y) := by
    calc
      vsum (fun i => z i * dot (B i) (vecScale d y))
          = vsum (fun i => d * (z i * dot (B i) y)) :=
            vsum_congr (fun i => by rw [dot_scale_right, ml])
      _ = d * vsum (fun i => z i * dot (B i) y) := vsum_scale d _
  have h3 : quadForm C (vecScale d y) = (d * d) * quadForm C y := by
    unfold quadForm
    have hmv : ∀ i, matVec C (vecScale d y) i = vecScale d (matVec C y) i :=
      fun i => dot_scale_right (C i) d y
    calc
      dot (vecScale d y) (matVec C (vecScale d y))
          = dot (vecScale d y) (vecScale d (matVec C y)) :=
            vsum_congr (fun i => congrArg (_ * ·) (hmv i))
      _ = (d * d) * dot y (matVec C y) := by rw [dot_scale_left, dot_scale_right, ma]
  rw [h1, h2, h3, twoMul]
  calc
    -(d * vsum (fun i => z i * dot (B i) y)) +
        (d * vsum (fun i => z i * dot (B i) y) + d * vsum (fun i => z i * dot (B i) y)) +
        d * d * quadForm C y
        = (-(d * vsum (fun i => z i * dot (B i) y)) + d * vsum (fun i => z i * dot (B i) y)) +
            d * vsum (fun i => z i * dot (B i) y) + d * d * quadForm C y := by
          simp only [-eq_self, aa, al, ac] <;> rfl
    _ = 0 + d * vsum (fun i => z i * dot (B i) y) + d * d * quadForm C y := by rw [ac (-(d * _)), an]
    _ = d * d * quadForm C y + d * vsum (fun i => z i * dot (B i) y) := by rw [za, ac]

/-- General `nA × nB` block Schur-complement strict positivity from full block SPD. -/
theorem usws_block_schur_pos {nA nB : Nat} {A : Mat nA} {B : RMat nA nB} {C : Mat nB}
    (hSPD : ∀ x : Vec nA, ∀ y : Vec nB, ((∃ i, x i ≠ 0) ∨ (∃ j, y j ≠ 0)) →
      0 < blockQuad A B C x y)
    {z : Vec nA} {y : Vec nB} {d : Int} (hd : 0 < d) (hy : ∃ j, y j ≠ 0)
    (hSolve : ∀ i : Fin nA, matVec A z i = -(d * dot (B i) y)) :
    0 < (d * d) * quadForm C y + d * vsum (fun i => z i * dot (B i) y) := by
  rw [← usws_block_schur_identity A B C z y d hSolve]
  obtain ⟨j, hj⟩ := hy
  refine hSPD z (vecScale d y) (Or.inr ⟨j, ?_⟩)
  intro h0
  exact hj (eqZeroOfMulPos hd h0)

/-- General block-A update exact energy drop:
    if `A x_new = - B y`, then `Q_H(x, y) - Q_H(x_new, y) = (x - x_new)^T A (x - x_new)`. -/
theorem usws_block_stepA_energy_drop {nA nB : Nat} {A : Mat nA} (hSA : Symmetric A)
    (B : RMat nA nB) (C : Mat nB) (x xNew : Vec nA) (y : Vec nB)
    (hOpt : ∀ i : Fin nA, matVec A xNew i = -(dot (B i) y)) :
    blockQuad A B C x y - blockQuad A B C xNew y = quadForm A (vecSub x xNew) := by
  unfold blockQuad
  let dx : Vec nA := vecSub x xNew
  have hdec : ∀ i, x i = vecAdd xNew dx i := fun i => by
    change x i = xNew i + (x i - xNew i)
    rw [ac, subAdd]
  have hq : quadForm A x = quadForm A xNew + 2 * dot dx (matVec A xNew) + quadForm A dx := by
    have hEq : quadForm A x = quadForm A (vecAdd xNew dx) := by
      unfold quadForm matVec dot
      exact vsum_congr (fun r => by
        rw [hdec r]
        exact congrArg (_ * ·) (vsum_congr (fun c => congrArg (_ * ·) (hdec c))))
    rw [hEq, quadForm_add hSA]
  have hlin : vsum (fun i => x i * dot (B i) y) =
      vsum (fun i => xNew i * dot (B i) y) + vsum (fun i => dx i * dot (B i) y) := by
    rw [← vsum_add]
    exact vsum_congr (fun i => by rw [hdec i]; exact disr (xNew i) (dx i) (dot (B i) y))
  have hcan : dot dx (matVec A xNew) + vsum (fun i => dx i * dot (B i) y) = 0 := by
    have hsum : dot dx (matVec A xNew) + vsum (fun i => dx i * dot (B i) y) =
        vsum (fun i => dx i * matVec A xNew i + dx i * dot (B i) y) := (vsum_add _ _).symm
    rw [hsum]
    rw [vsum_congr (fun i => by rw [hOpt i, nm, ac, an])]
    exact vsum_zero nA
  rw [hq, hlin, dist]
  have h2zero : 2 * dot dx (matVec A xNew) + 2 * vsum (fun i => dx i * dot (B i) y) = 0 := by
    rw [← dist, hcan, Int.mul_zero]
  have hrearr :
      quadForm A xNew + 2 * dot dx (matVec A xNew) + quadForm A dx +
        (2 * vsum (fun i => xNew i * dot (B i) y) + 2 * vsum (fun i => dx i * dot (B i) y)) +
        quadForm C y =
      quadForm A dx +
        (2 * dot dx (matVec A xNew) + 2 * vsum (fun i => dx i * dot (B i) y)) +
        (quadForm A xNew + 2 * vsum (fun i => xNew i * dot (B i) y) + quadForm C y) := by
    simp only [-eq_self, aa, al, ac] <;> rfl
  rw [hrearr, addSub, h2zero, Int.add_zero]

/-- 2×2 scalar SPD quadratic form `a*x^2 + 2*b*x*y + c*y^2`. -/
def quad2 (a b c x y : Int) : Int := a * (x * x) + 2 * b * (x * y) + c * (y * y)

theorem usws_2x2_c_pos {a b c : Int} (ha : 0 < a) (hdet : 0 < a * c - b * b) : 0 < c := by
  have hac : 0 < a * c := by
    have h1 : 0 ≤ b * b := sqNN b
    have h2 : a * c = (a * c - b * b) + b * b := (subAdd (a * c) (b * b)).symm
    rw [h2]; exact posAddNN hdet h1
  exact reflectPos ha hac

theorem usws_2x2_rho_lt_one {a b c : Int} (hdet : 0 < a * c - b * b) : b * b < a * c :=
  ltSub.mpr hdet

/-- Exact 2×2 cleared USWS block-alternating cycle energy drop:
    with cleared half-steps `a * x1 = -b * y0` and `c * y1 = -b * x1`,
    `(a*c)^2 * Q(x0,y0) - Q_scaled = a*(a*c*x0 - a*c*x1)^2 + c*(a*c*y0 - a*c*y1)^2`
    (stated directly at the rational-compatible integer level `x1 = x_next`, `y1 = y_next`). -/
theorem usws_2x2_energy_drop {a b c x0 y0 x1 y1 : Int}
    (hx : a * x1 = -(b * y0)) (hy : c * y1 = -(b * x1)) :
    quad2 a b c x0 y0 - quad2 a b c x1 y1 =
      a * ((x0 - x1) * (x0 - x1)) + c * ((y0 - y1) * (y0 - y1)) := by
  unfold quad2
  rw [sq_expand_sub, sq_expand_sub, dist, dist, ds, ds]
  have hx' : a * (2 * (x0 * x1)) = -(2 * b * (x0 * y0)) := by
    calc
      a * (2 * (x0 * x1)) = 2 * x0 * (a * x1) := by simp only [-eq_self, ma, ml, mc] <;> rfl
      _ = 2 * x0 * -(b * y0) := by rw [hx]
      _ = -(2 * b * (x0 * y0)) := by rw [nm]; exact congrArg (-·) (by simp only [-eq_self, ma, ml, mc] <;> rfl)
  have hx1 : a * (x1 * x1) = -(b * (x1 * y0)) := by
    calc
      a * (x1 * x1) = x1 * (a * x1) := by simp only [-eq_self, ma, ml, mc] <;> rfl
      _ = x1 * -(b * y0) := by rw [hx]
      _ = -(b * (x1 * y0)) := by rw [nm]; exact congrArg (-·) (by simp only [-eq_self, ma, ml, mc] <;> rfl)
  have hy' : c * (2 * (y0 * y1)) = -(2 * b * (x1 * y0)) := by
    calc
      c * (2 * (y0 * y1)) = 2 * y0 * (c * y1) := by simp only [-eq_self, ma, ml, mc] <;> rfl
      _ = 2 * y0 * -(b * x1) := by rw [hy]
      _ = -(2 * b * (x1 * y0)) := by rw [nm]; exact congrArg (-·) (by simp only [-eq_self, ma, ml, mc] <;> rfl)
  have hy1 : c * (y1 * y1) = -(b * (x1 * y1)) := by
    calc
      c * (y1 * y1) = y1 * (c * y1) := by simp only [-eq_self, ma, ml, mc] <;> rfl
      _ = y1 * -(b * x1) := by rw [hy]
      _ = -(b * (x1 * y1)) := by rw [nm]; exact congrArg (-·) (by simp only [-eq_self, ma, ml, mc] <;> rfl)
  have h2b1 : 2 * b * (x1 * y0) = b * (x1 * y0) + b * (x1 * y0) := by
    rw [ma, twoMul]
  have h2b2 : 2 * b * (x1 * y1) = b * (x1 * y1) + b * (x1 * y1) := by
    rw [ma, twoMul]
  rw [hx', hy', Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.sub_eq_add_neg,
      Int.neg_neg, Int.neg_neg, h2b1, h2b2, negSum, negSum, negSum]
  have hl3 : -(a * (x1 * x1)) = b * (x1 * y0) := by rw [hx1, Int.neg_neg]
  have hl4 : -(c * (y1 * y1)) = b * (x1 * y1) := by rw [hy1, Int.neg_neg]
  rw [hl3, hl4]
  calc
    a * (x0 * x0) + 2 * b * (x0 * y0) + c * (y0 * y0) +
        (b * (x1 * y0) + (-(b * (x1 * y1)) + -(b * (x1 * y1))) + b * (x1 * y1))
        = a * (x0 * x0) + 2 * b * (x0 * y0) + c * (y0 * y0) +
            b * (x1 * y0) + (b * (x1 * y1) + (-(b * (x1 * y1)) + -(b * (x1 * y1)))) := by
          simp only [-eq_self, aa, al, ac] <;> rfl
    _ = a * (x0 * x0) + 2 * b * (x0 * y0) + c * (y0 * y0) +
          b * (x1 * y0) + -(b * (x1 * y1)) := by rw [cancel]
    _ = a * (x0 * x0) + 2 * b * (x0 * y0) + a * (x1 * x1) +
          (c * (y0 * y0) + (b * (x1 * y0) + b * (x1 * y0)) + c * (y1 * y1)) := by
          rw [hx1, hy1]
          calc
            a * (x0 * x0) + 2 * b * (x0 * y0) + c * (y0 * y0) + b * (x1 * y0) + -(b * (x1 * y1))
                = a * (x0 * x0) + 2 * b * (x0 * y0) + c * (y0 * y0) +
                    (b * (x1 * y0) + (-(b * (x1 * y0)) + b * (x1 * y0))) + -(b * (x1 * y1)) := by
                  rw [cancel]
            _ = a * (x0 * x0) + 2 * b * (x0 * y0) + -(b * (x1 * y0)) +
                  (c * (y0 * y0) + (b * (x1 * y0) + b * (x1 * y0)) + -(b * (x1 * y1))) := by
                  simp only [-eq_self, aa, al, ac] <;> rfl

/-- Exact cleared 2×2 USWS geometric contraction per cycle after an aligned state `c * y0 = -b * x0`:
    `(a * c)^2 * Q(x1, y1) = (b^2)^2 * Q(x0, y0)` (i.e. `Q_{j+1} = rho^2 * Q_j` for all `j >= 1`). -/
theorem usws_2x2_energy_ratio_aligned {a b c x0 y0 x1 y1 : Int}
    (ha : 0 < a) (hc : 0 < c)
    (hAlign : c * y0 = -(b * x0))
    (hx : a * x1 = -(b * y0)) (hy : c * y1 = -(b * x1)) :
    (a * c) * (a * c) * quad2 a b c x1 y1 = (b * b) * (b * b) * quad2 a b c x0 y0 := by
  have hQ0 : c * quad2 a b c x0 y0 = (a * c - b * b) * (x0 * x0) := by
    unfold quad2
    rw [dist, dist, sd]
    have t1 : c * (2 * b * (x0 * y0)) = -(2 * (b * b) * (x0 * x0)) := by
      calc
        c * (2 * b * (x0 * y0)) = 2 * b * x0 * (c * y0) := by simp only [-eq_self, ma, ml, mc] <;> rfl
        _ = 2 * b * x0 * -(b * x0) := by rw [hAlign]
        _ = -(2 * (b * b) * (x0 * x0)) := by
              rw [nm]; exact congrArg (-·) (by simp only [-eq_self, ma, ml, mc] <;> rfl)
    have t2 : c * (c * (y0 * y0)) = (b * b) * (x0 * x0) := by
      calc
        c * (c * (y0 * y0)) = (c * y0) * (c * y0) := by simp only [-eq_self, ma, ml, mc] <;> rfl
        _ = (-(b * x0)) * (-(b * x0)) := by rw [hAlign]
        _ = (b * b) * (x0 * x0) := by rw [nnm]; simp only [-eq_self, ma, ml, mc] <;> rfl
    have h2 : 2 * (b * b) * (x0 * x0) = (b * b) * (x0 * x0) + (b * b) * (x0 * x0) := by
      rw [ma, twoMul]
    rw [t1, t2, h2, negSum, Int.sub_eq_add_neg]
    have t0 : c * (a * (x0 * x0)) = a * c * (x0 * x0) := by simp only [-eq_self, ma, ml, mc] <;> rfl
    rw [t0]
    calc
      a * c * (x0 * x0) + (-(b * b * (x0 * x0)) + -(b * b * (x0 * x0))) + b * b * (x0 * x0)
          = a * c * (x0 * x0) + (b * b * (x0 * x0) + (-(b * b * (x0 * x0)) + -(b * b * (x0 * x0)))) := by
            simp only [-eq_self, aa, al, ac] <;> rfl
      _ = a * c * (x0 * x0) + -(b * b * (x0 * x0)) := by rw [cancel]
  have hQ1 : c * quad2 a b c x1 y1 = (a * c - b * b) * (x1 * x1) := by
    unfold quad2
    rw [dist, dist, sd]
    have t1 : c * (2 * b * (x1 * y1)) = -(2 * (b * b) * (x1 * x1)) := by
      calc
        c * (2 * b * (x1 * y1)) = 2 * b * x1 * (c * y1) := by simp only [-eq_self, ma, ml, mc] <;> rfl
        _ = 2 * b * x1 * -(b * x1) := by rw [hy]
        _ = -(2 * (b * b) * (x1 * x1)) := by
              rw [nm]; exact congrArg (-·) (by simp only [-eq_self, ma, ml, mc] <;> rfl)
    have t2 : c * (c * (y1 * y1)) = (b * b) * (x1 * x1) := by
      calc
        c * (c * (y1 * y1)) = (c * y1) * (c * y1) := by simp only [-eq_self, ma, ml, mc] <;> rfl
        _ = (-(b * x1)) * (-(b * x1)) := by rw [hy]
        _ = (b * b) * (x1 * x1) := by rw [nnm]; simp only [-eq_self, ma, ml, mc] <;> rfl
    have h2 : 2 * (b * b) * (x1 * x1) = (b * b) * (x1 * x1) + (b * b) * (x1 * x1) := by
      rw [ma, twoMul]
    rw [t1, t2, h2, negSum, Int.sub_eq_add_neg]
    have t0 : c * (a * (x1 * x1)) = a * c * (x1 * x1) := by simp only [-eq_self, ma, ml, mc] <;> rfl
    rw [t0]
    calc
      a * c * (x1 * x1) + (-(b * b * (x1 * x1)) + -(b * b * (x1 * x1))) + b * b * (x1 * x1)
          = a * c * (x1 * x1) + (b * b * (x1 * x1) + (-(b * b * (x1 * x1)) + -(b * b * (x1 * x1)))) := by
            simp only [-eq_self, aa, al, ac] <;> rfl
      _ = a * c * (x1 * x1) + -(b * b * (x1 * x1)) := by rw [cancel]
  have hlink : a * c * x1 = b * b * x0 := by
    calc
      a * c * x1 = c * (a * x1) := by simp only [-eq_self, ma, ml, mc] <;> rfl
      _ = c * -(b * y0) := by rw [hx]
      _ = -(b * (c * y0)) := by rw [nm]; exact congrArg (-·) (by simp only [-eq_self, ma, ml, mc] <;> rfl)
      _ = -(b * -(b * x0)) := by rw [hAlign]
      _ = b * b * x0 := by rw [nm, Int.neg_neg]; simp only [-eq_self, ma, ml, mc] <;> rfl
  have hmul : c * ((a * c) * (a * c) * quad2 a b c x1 y1 - (b * b) * (b * b) * quad2 a b c x0 y0) = 0 := by
    rw [ds]
    have lhs : c * ((a * c) * (a * c) * quad2 a b c x1 y1) =
        (a * c - b * b) * ((a * c * x1) * (a * c * x1)) := by
      calc
        c * ((a * c) * (a * c) * quad2 a b c x1 y1)
            = (a * c) * (a * c) * (c * quad2 a b c x1 y1) := by simp only [-eq_self, ma, ml, mc] <;> rfl
        _ = (a * c) * (a * c) * ((a * c - b * b) * (x1 * x1)) := by rw [hQ1]
        _ = (a * c - b * b) * ((a * c * x1) * (a * c * x1)) := by simp only [-eq_self, ma, ml, mc] <;> rfl
    have rhs : c * ((b * b) * (b * b) * quad2 a b c x0 y0) =
        (a * c - b * b) * ((b * b * x0) * (b * b * x0)) := by
      calc
        c * ((b * b) * (b * b) * quad2 a b c x0 y0)
            = (b * b) * (b * b) * (c * quad2 a b c x0 y0) := by simp only [-eq_self, ma, ml, mc] <;> rfl
        _ = (b * b) * (b * b) * ((a * c - b * b) * (x0 * x0)) := by rw [hQ0]
        _ = (a * c - b * b) * ((b * b * x0) * (b * b * x0)) := by simp only [-eq_self, ma, ml, mc] <;> rfl
    rw [lhs, rhs, hlink, subSelf]
  have _ := ha
  exact eqOfSubZero (eqZeroOfMulPos hc hmul)

/-- Cleared exact `m`-cycle USWS recurrence: `y_m = rho^m * y_0` with `rho = b^2 / (a*c)`. -/
def uswsYNum (b : Int) (m : Nat) (y0 : Int) : Int := (b * b) ^ m * y0
def uswsYDen (a c : Int) (m : Nat) : Int := (a * c) ^ m

theorem usws_2x2_y_step (a b c y0 : Int) (ha : 0 < a) (hc : 0 < c) (m : Nat) :
    uswsYNum b (m + 1) y0 = (b * b) * uswsYNum b m y0 ∧
    uswsYDen a c (m + 1) = (a * c) * uswsYDen a c m := by
  constructor
  · unfold uswsYNum
    rcases Int.natAbs_eq b with hb | hb
    · rw [hb]
      have : ((b.natAbs : Int) * (b.natAbs : Int)) ^ (m + 1) =
          ((b.natAbs : Int) * (b.natAbs : Int)) * ((b.natAbs : Int) * (b.natAbs : Int)) ^ m := by
        rw [← Int.natCast_mul, ← Int.natCast_pow, Nat.pow_succ, Nat.mul_comm,
            Int.natCast_mul, Int.natCast_pow]
      rw [this, ma]
    · rw [hb, nnm]
      have : ((b.natAbs : Int) * (b.natAbs : Int)) ^ (m + 1) =
          ((b.natAbs : Int) * (b.natAbs : Int)) * ((b.natAbs : Int) * (b.natAbs : Int)) ^ m := by
        rw [← Int.natCast_mul, ← Int.natCast_pow, Nat.pow_succ, Nat.mul_comm,
            Int.natCast_mul, Int.natCast_pow]
      rw [this, ma]
  · unfold uswsYDen
    rw [powNext (a * c) (posMul ha hc) m, mc]

/-- Arbitrary rational alternating Gauss-Seidel trajectory in cleared integer form:
    for `x_j = xNum j / xDen j` and `y_j = yNum j / yDen j` with positive denominators,
    solving `a * x_{j+1} = -b * y_j` and `c * y_{j+1} = -b * x_{j+1}` at every cycle
    implies the exact closed-form contraction `(a*c)^m * y_m = (b^2)^m * y_0`. -/
theorem usws_2x2_gs_trace_closed_form {a b c : Int} (ha : 0 < a) (hc : 0 < c)
    (xNum xDen yNum yDen : Nat → Int)
    (hxDen : ∀ j, 0 < xDen j) (hyDen : ∀ j, 0 < yDen j)
    (hstepX : ∀ j, a * xNum (j + 1) * yDen j = -(b * yNum j * xDen (j + 1)))
    (hstepY : ∀ j, c * yNum (j + 1) * xDen (j + 1) = -(b * xNum (j + 1) * yDen (j + 1))) :
    ∀ m : Nat, (a * c) ^ m * yNum m * yDen 0 = (b * b) ^ m * yNum 0 * yDen m := by
  have hstep1 : ∀ j, a * c * yNum (j + 1) * yDen j = b * b * yNum j * yDen (j + 1) := by
    intro j
    have hmul : xDen (j + 1) * (a * c * yNum (j + 1) * yDen j - b * b * yNum j * yDen (j + 1)) = 0 := by
      rw [ds]
      have hL : xDen (j + 1) * (a * c * yNum (j + 1) * yDen j) =
          a * yDen j * (c * yNum (j + 1) * xDen (j + 1)) := by
        simp only [-eq_self, ma, ml, mc] <;> rfl
      rw [hL, hstepY j, nm]
      have hM : a * yDen j * (b * xNum (j + 1) * yDen (j + 1)) =
          b * yDen (j + 1) * (a * xNum (j + 1) * yDen j) := by
        simp only [-eq_self, ma, ml, mc] <;> rfl
      rw [hM, hstepX j, nm, Int.neg_neg]
      have hR : b * yDen (j + 1) * (b * yNum j * xDen (j + 1)) =
          xDen (j + 1) * (b * b * yNum j * yDen (j + 1)) := by
        simp only [-eq_self, ma, ml, mc] <;> rfl
      rw [hR, subSelf]
    exact eqOfSubZero (eqZeroOfMulPos (hxDen (j + 1)) hmul)
  have hpowB : ∀ m : Nat, (b * b) ^ (m + 1) = (b * b) * (b * b) ^ m := by
    intro m
    rcases Int.natAbs_eq b with hb | hb
    · rw [hb, ← Int.natCast_mul, ← Int.natCast_pow, Nat.pow_succ, Nat.mul_comm,
          Int.natCast_mul, Int.natCast_pow]
    · rw [hb, nnm, ← Int.natCast_mul, ← Int.natCast_pow, Nat.pow_succ, Nat.mul_comm,
          Int.natCast_mul, Int.natCast_pow]
  intro m
  induction m with
  | zero =>
    rw [ipow_zero, ipow_zero]
  | succ k ih =>
    have hmul : yDen k * ((a * c) ^ (k + 1) * yNum (k + 1) * yDen 0 -
        (b * b) ^ (k + 1) * yNum 0 * yDen (k + 1)) = 0 := by
      rw [ds, powNext (a * c) (posMul ha hc) k, hpowB k]
      have hL : yDen k * ((a * c) ^ k * (a * c) * yNum (k + 1) * yDen 0) =
          (a * c) ^ k * yDen 0 * (a * c * yNum (k + 1) * yDen k) := by
        simp only [-eq_self, ma, ml, mc] <;> rfl
      rw [hL, hstep1 k]
      have hM : (a * c) ^ k * yDen 0 * (b * b * yNum k * yDen (k + 1)) =
          b * b * yDen (k + 1) * ((a * c) ^ k * yNum k * yDen 0) := by
        simp only [-eq_self, ma, ml, mc] <;> rfl
      rw [hM, ih]
      have hR : b * b * yDen (k + 1) * ((b * b) ^ k * yNum 0 * yDen k) =
          yDen k * (b * b * (b * b) ^ k * yNum 0 * yDen (k + 1)) := by
        simp only [-eq_self, ma, ml, mc] <;> rfl
      rw [hR, subSelf]
    exact eqOfSubZero (eqZeroOfMulPos (hyDen k) hmul)

/-- Matching exact `x_{m+1}` closed form for an arbitrary rational Gauss-Seidel trace:
    `a * (a*c)^m * x_{m+1} = -b * (b^2)^m * y_0`. -/
theorem usws_2x2_gs_trace_x_closed_form {a b c : Int} (ha : 0 < a) (hc : 0 < c)
    (xNum xDen yNum yDen : Nat → Int)
    (hxDen : ∀ j, 0 < xDen j) (hyDen : ∀ j, 0 < yDen j)
    (hstepX : ∀ j, a * xNum (j + 1) * yDen j = -(b * yNum j * xDen (j + 1)))
    (hstepY : ∀ j, c * yNum (j + 1) * xDen (j + 1) = -(b * xNum (j + 1) * yDen (j + 1)))
    (m : Nat) :
    a * (a * c) ^ m * xNum (m + 1) * yDen 0 =
      -(b * (b * b) ^ m * yNum 0 * xDen (m + 1)) := by
  have hy := usws_2x2_gs_trace_closed_form ha hc xNum xDen yNum yDen hxDen hyDen hstepX hstepY m
  have hmul : yDen m * (a * (a * c) ^ m * xNum (m + 1) * yDen 0 -
      -(b * (b * b) ^ m * yNum 0 * xDen (m + 1))) = 0 := by
    rw [ds]
    have hL : yDen m * (a * (a * c) ^ m * xNum (m + 1) * yDen 0) =
        (a * c) ^ m * yDen 0 * (a * xNum (m + 1) * yDen m) := by
      simp only [-eq_self, ma, ml, mc] <;> rfl
    rw [hL, hstepX m, nm]
    have hM : (a * c) ^ m * yDen 0 * (b * yNum m * xDen (m + 1)) =
        b * xDen (m + 1) * ((a * c) ^ m * yNum m * yDen 0) := by
      simp only [-eq_self, ma, ml, mc] <;> rfl
    rw [hM, hy]
    have hR : -(b * xDen (m + 1) * ((b * b) ^ m * yNum 0 * yDen m)) =
        yDen m * -(b * (b * b) ^ m * yNum 0 * xDen (m + 1)) := by
      rw [nm]
      exact congrArg (-·) (by simp only [-eq_self, ma, ml, mc] <;> rfl)
    rw [hR, subSelf]
  exact eqOfSubZero (eqZeroOfMulPos (hyDen m) hmul)

/-- Regularized damping strictly reduces the USWS contraction rate when `alpha > 0` and `b != 0`:
    `b^2 / ((a + alpha)(c + alpha)) < b^2 / (a * c)`. -/
theorem usws_damping_gap_identity (a b c alpha : Int) :
    (b * b) * ((a + alpha) * (c + alpha)) - (b * b) * (a * c) =
      (b * b) * alpha * (a + c + alpha) := by
  rw [dist, disr, disr, dist, dist, dist, dist, dist]
  have hrearr :
      b * b * (a * c) + b * b * (alpha * c) + (b * b * (a * alpha) + b * b * (alpha * alpha)) -
        b * b * (a * c) =
      b * b * (alpha * c) + b * b * (a * alpha) + b * b * (alpha * alpha) := by
    have h0 :
        b * b * (a * c) + b * b * (alpha * c) + (b * b * (a * alpha) + b * b * (alpha * alpha)) =
        (b * b * (alpha * c) + b * b * (a * alpha) + b * b * (alpha * alpha)) + b * b * (a * c) := by
      simp only [-eq_self, aa, al, ac] <;> rfl
    rw [h0, addSub]
  rw [hrearr]
  have t1 : b * b * alpha * a = b * b * (a * alpha) := by simp only [-eq_self, ma, ml, mc] <;> rfl
  have t2 : b * b * alpha * c = b * b * (alpha * c) := by simp only [-eq_self, ma, ml, mc] <;> rfl
  have t3 : b * b * alpha * alpha = b * b * (alpha * alpha) := by simp only [-eq_self, ma, ml, mc] <;> rfl
  rw [t1, t2, t3]
  simp only [-eq_self, aa, al, ac] <;> rfl

theorem usws_damping_strictly_improves {a b c alpha : Int}
    (ha : 0 < a) (hc : 0 < c) (halpha : 0 < alpha) (hb : b ≠ 0) :
    (b * b) * (a * c) < (b * b) * ((a + alpha) * (c + alpha)) := by
  apply ltSub.mpr
  rw [usws_damping_gap_identity]
  exact posMul (posMul (sqPos hb) halpha) (posAdd (posAdd ha hc) halpha)

/-- Constructive Bernoulli gap: for naturals `p < q`, `(p + n + 1) * p^n <= q^(n+1)`. -/
theorem bernoulli_pow_gap {p q : Nat} (hpq : p < q) (n : Nat) :
    (p + n + 1) * p ^ n ≤ q ^ (n + 1) := by
  induction n with
  | zero =>
    rw [Nat.add_zero, Nat.pow_zero, Nat.mul_one, npow_one]
    exact hpq
  | succ k ih =>
    have hqge : p + 1 ≤ q := hpq
    rw [Nat.pow_succ p k, Nat.pow_succ q (k + 1)]
    have h1 : (p + (k + 1) + 1) * (p ^ k * p) ≤ (p + k + 1) * p ^ k * (p + 1) := by
      have hl : (p + (k + 1) + 1) * (p ^ k * p) = (p + k + 1) * p ^ k * p + p ^ k * p := by
        rw [← Nat.add_assoc p k 1, ndis, Nat.one_mul, nass]
      have hr : (p + k + 1) * p ^ k * (p + 1) = (p + k + 1) * p ^ k * p + (p + k + 1) * p ^ k := by
        rw [Nat.mul_add, Nat.mul_one]
      rw [hl, hr]
      apply nadd_le_add_left
      rw [Nat.mul_comm (p ^ k) p]
      exact Nat.mul_le_mul_right (p ^ k) (Nat.le_add_right p (k + 1))
    exact Nat.le_trans h1 (nmul_le_mul ih hqge)

/-- Constructive quantitative geometric decay: cleared `K * p^m < q^m` (giving
    `rho^m < 1 / K` for `K > 0`) with explicit cycle count `m = K * p + 1` for all `p < q` and `K`. -/
theorem usws_geometric_decay {p q : Nat} (hpq : p < q) (K : Nat) :
    K * p ^ (K * p + 1) < q ^ (K * p + 1) := by
  cases p with
  | zero =>
    rw [Nat.mul_zero, Nat.zero_add, npow_one, Nat.mul_zero, npow_one]
    exact hpq
  | succ r =>
    let p := r + 1
    have hpowPos : 0 < p ^ (K * p) := Nat.pow_pos (Nat.succ_pos r)
    have hltCoeff : K * p < p + K * p + 1 := by
      have h1 : K * p ≤ p + K * p := Nat.le_add_left (K * p) p
      exact Nat.lt_succ_of_le h1
    have hstep1 : K * p ^ (K * p + 1) < (p + K * p + 1) * p ^ (K * p) := by
      have heq : K * p ^ (K * p + 1) = (K * p) * p ^ (K * p) := by
        calc
          K * p ^ (K * p + 1) = K * (p ^ (K * p) * p) := by rw [Nat.pow_succ]
          _ = K * (p * p ^ (K * p)) := by rw [Nat.mul_comm (p ^ (K * p)) p]
          _ = (K * p) * p ^ (K * p) := (nass K p _).symm
      rw [heq]
      exact nlt_mul_of_pos_right hltCoeff hpowPos
    exact Nat.lt_of_lt_of_le hstep1 (bernoulli_pow_gap hpq (K * p))

/-- Eventual geometric decay for EVERY cycle index `m >= K * p + 1`:
    for `p < q` and all `m >= K * p + 1`, `K * p^m < q^m`
    (equivalently `(p/q)^m < 1/K` whenever `K > 0`). -/
theorem usws_geometric_decay_all {p q : Nat} (hpq : p < q) (K m : Nat) (hm : K * p + 1 ≤ m) :
    K * p ^ m < q ^ m := by
  obtain ⟨d, rfl⟩ := Nat.le.dest hm
  clear hm
  induction d with
  | zero =>
    rw [Nat.add_zero]
    exact usws_geometric_decay hpq K
  | succ r ih =>
    rw [Nat.add_succ, Nat.pow_succ p, Nat.pow_succ q]
    have hqpos : 0 < q := Nat.lt_of_le_of_lt (Nat.zero_le p) hpq
    have h1 : K * (p ^ (K * p + 1 + r) * p) = (K * p ^ (K * p + 1 + r)) * p := (nass K _ p).symm
    rw [h1]
    have hle : (K * p ^ (K * p + 1 + r)) * p ≤ (K * p ^ (K * p + 1 + r)) * q :=
      Nat.mul_le_mul_left _ (Nat.le_of_lt hpq)
    exact Nat.lt_of_le_of_lt hle (nlt_mul_of_pos_right ih hqpos)

/-- Sparse top-`k` MoE unordered pairs `choose2 n = sum_{j < n} j = n * (n - 1) / 2`. -/
def choose2 : Nat → Nat
  | 0 => 0
  | k + 1 => choose2 k + k

theorem two_mul_choose2 (n : Nat) : 2 * choose2 n = n * (n - 1) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    cases k with
    | zero => rfl
    | succ m =>
      have ih' : 2 * choose2 (m + 1) = (m + 1) * m := ih
      change 2 * (choose2 (m + 1) + (m + 1)) = (m + 2) * (m + 1)
      rw [Nat.mul_add, ih']
      rw [Nat.mul_comm (m + 2) (m + 1), Nat.mul_add (m + 1) m 2, Nat.mul_comm (m + 1) 2]

/-- Exact cleared equality `choose2 k / choose2 E = k(k-1) / (E(E-1))`. -/
theorem moe_coactivation_ratio_eq (k E : Nat) :
    choose2 k * (E * (E - 1)) = choose2 E * (k * (k - 1)) := by
  have h1 := two_mul_choose2 k
  have h2 := two_mul_choose2 E
  have hmul : 2 * (choose2 k * (E * (E - 1))) = 2 * (choose2 E * (k * (k - 1))) := by
    calc
      2 * (choose2 k * (E * (E - 1))) = (2 * choose2 k) * (E * (E - 1)) := (nass 2 _ _).symm
      _ = (k * (k - 1)) * (2 * choose2 E) := by rw [h1, h2]
      _ = 2 * (choose2 E * (k * (k - 1))) := by rw [nlc, Nat.mul_comm (k * (k - 1))]
  exact Nat.eq_of_mul_eq_mul_left (Nat.succ_pos 1) hmul

/-- Exact strict increase of MoE co-activation density as active top-`k` grows. -/
theorem moe_coactivation_inc_k {k : Nat} (hk : 1 ≤ k) :
    (k + 1) * k - k * (k - 1) = 2 * k := by
  obtain ⟨m, rfl⟩ := Nat.le.dest hk
  have h1 : (1 + m + 1) * (1 + m) = (1 + m) * (1 + m - 1) + 2 * (1 + m) := by
    have hsub : 1 + m - 1 = m := by rw [Nat.add_comm 1 m, ncut]
    rw [hsub, Nat.mul_comm (1 + m + 1) (1 + m), Nat.add_comm 1 m, Nat.add_assoc m 1 1]
    rw [Nat.mul_add (m + 1) m 2, Nat.mul_comm (m + 1) 2]
  rw [h1, Nat.add_comm, ncut]

/-- Exact strict decrease of MoE co-activation density as total experts `E` grows:
    `k(k-1) * (E+1) * E - k(k-1) * E * (E-1) = 2 * k * (k-1) * E`. -/
theorem moe_coactivation_dec_E {k E : Nat} (hE : 1 ≤ E) :
    k * (k - 1) * ((E + 1) * E) - k * (k - 1) * (E * (E - 1)) = 2 * k * (k - 1) * E := by
  have hinc := moe_coactivation_inc_k hE
  have hadd : (E + 1) * E = 2 * E + E * (E - 1) := by
    have hle : E * (E - 1) ≤ (E + 1) * E := by
      rw [Nat.mul_comm (E + 1) E]
      exact Nat.mul_le_mul_left E (Nat.le_trans (Nat.sub_le E 1) (Nat.le_succ E))
    have := nsub_add_cancel hle
    rw [hinc] at this
    exact this.symm
  rw [hadd, Nat.mul_add, ncut]
  calc
    k * (k - 1) * (2 * E) = 2 * (k * (k - 1) * E) := by
      rw [Nat.mul_comm (k * (k - 1)) (2 * E), nass, Nat.mul_comm E (k * (k - 1))]
    _ = 2 * k * (k - 1) * E := by
      rw [← nass 2 (k * (k - 1)) E, ← nass 2 k (k - 1)]

/-- General exact cross-multiplied witness helper for `choose2 k / choose2 E = p / q`. -/
theorem choose2_ratio_witness {k E p q : Nat}
    (h : k * (k - 1) * q = p * (E * (E - 1))) :
    choose2 k * q = p * choose2 E := by
  have hmul : 2 * (choose2 k * q) = 2 * (p * choose2 E) := by
    calc
      2 * (choose2 k * q) = (2 * choose2 k) * q := (nass 2 _ _).symm
      _ = k * (k - 1) * q := by rw [two_mul_choose2 k]
      _ = p * (E * (E - 1)) := h
      _ = p * (2 * choose2 E) := by rw [← two_mul_choose2 E]
      _ = 2 * (p * choose2 E) := nlc p 2 _
  exact Nat.eq_of_mul_eq_mul_left (Nat.succ_pos 1) hmul

/-- Sparse top-`k` MoE exact rational witnesses:
    `8/256 -> 7/8160 < 0.00086`, `8/128 -> 7/2032 < 0.00345`, `k/k -> 1`. -/
theorem moe_witness_bounds :
    choose2 8 * 8160 = 7 * choose2 256 ∧
    7 * 100000 < 86 * 8160 ∧
    85 * 8160 < 7 * 100000 ∧
    choose2 8 * 2032 = 7 * choose2 128 ∧
    7 * 100000 < 345 * 2032 ∧
    344 * 2032 < 7 * 100000 ∧
    choose2 8 = 28 ∧ choose2 2 = 1 := by
  exact ⟨choose2_ratio_witness rfl, Nat.le.intro (k := 1759) rfl, Nat.le.intro (k := 6399) rfl,
    choose2_ratio_witness rfl, Nat.le.intro (k := 1039) rfl, Nat.le.intro (k := 991) rfl, rfl, rfl⟩

/-! ### Section 2 Concrete 4×4 Block Witness -/

def uswsA2 : Mat 2 := fun i j =>
  match i.val, j.val with
  | 0, 0 => 3
  | 0, 1 => 1
  | 1, 0 => 1
  | _, _ => 3

def uswsB2 : RMat 2 2 := fun i j =>
  match i.val, j.val with
  | 0, 0 => 1
  | 0, 1 => 1
  | 1, 0 => -1
  | _, _ => 1

def uswsC2 : Mat 2 := fun i j =>
  match i.val, j.val with
  | 0, 0 => 3
  | 0, 1 => 0
  | 1, 0 => 0
  | _, _ => 2

def uswsRA2 : Mat 2 := fun i j =>
  match i.val, j.val with
  | 0, 0 => 3
  | 0, 1 => -1
  | 1, 0 => -1
  | _, _ => 3

def uswsRC2 : Mat 2 := fun i j =>
  match i.val, j.val with
  | 0, 0 => 2
  | 0, 1 => 0
  | 1, 0 => 0
  | _, _ => 3

def uswsJ48 : Mat 2 :=
  rmatMul (rmatMul uswsRA2 uswsB2) (rmatMul uswsRC2 (rmatTranspose uswsB2))

def uswsEig1 : Vec 2 := fun i => match i.val with | 0 => 1 | _ => -1
def uswsEig2 : Vec 2 := fun i => match i.val with | 0 => 1 | _ => 1
def uswsY : Vec 2 := fun i => match i.val with | 0 => 1 | _ => -2
def uswsZ : Vec 2 := fun i => match i.val with | 0 => 0 | _ => 4

/-- Concrete 4×4 block USWS witness verifying:
    `A * R_A = 8 I`, `C * R_C = 6 I`, exact eigenpairs of `48 * J` (`16/48 = 1/3` and `12/48 = 1/4 < 1`),
    and cleared Schur-complement positivity `Q_H(z, 4 y) = 128 > 0`. -/
theorem usws_block_4x4_witness :
    MatEq (rmatMul uswsA2 uswsRA2) (rmatScale 8 (rmatId 2)) ∧
    MatEq (rmatMul uswsC2 uswsRC2) (rmatScale 6 (rmatId 2)) ∧
    (∀ i : Fin 2, matVec uswsJ48 uswsEig1 i = 16 * uswsEig1 i) ∧
    (∀ i : Fin 2, matVec uswsJ48 uswsEig2 i = 12 * uswsEig2 i) ∧
    (∀ i : Fin 2, matVec uswsA2 uswsZ i = -(4 * dot (uswsB2 i) uswsY)) ∧
    blockQuad uswsA2 uswsB2 uswsC2 uswsZ (vecScale 4 uswsY) = 128 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, rfl⟩
  · exact fin2_all (fin2_all rfl rfl) (fin2_all rfl rfl)
  · exact fin2_all (fin2_all rfl rfl) (fin2_all rfl rfl)
  · exact fin2_all rfl rfl
  · exact fin2_all rfl rfl
  · exact fin2_all rfl rfl

/-! ## Section 3: Microsleep Cadence, Duty Cycle, & Resolvent Gap -/

private theorem notLeOfLt {x y : Int} (h : x < y) (g : y ≤ x) : False :=
  ltIrrefl (ltOfLtLe h g)

private theorem natCast_succ_eq (k : Nat) : ((k + 1 : Nat) : Int) = (k : Int) + 1 := rfl

private theorem natCast_zero_eq : ((0 : Nat) : Int) = 0 := rfl

private theorem rmatMul_zero_right {m k n : Nat} (A : RMat m k) :
    MatEq (rmatMul A (rmatZero k n)) (rmatZero m n) := by
  intro i j
  change vsum (fun t => A i t * 0) = 0
  rw [vsum_congr (fun t => Int.mul_zero (A i t)), vsum_zero]

private theorem rmatMul_zero_left {m k n : Nat} (B : RMat k n) :
    MatEq (rmatMul (rmatZero m k) B) (rmatZero m n) := by
  intro i j
  change vsum (fun t => 0 * B t j) = 0
  rw [vsum_congr (fun t => mz (B t j)), vsum_zero]

private theorem rmatMul_eq_zero_right {m k n : Nat} (A : RMat m k) {B : RMat k n}
    (hB : MatEq B (rmatZero k n)) :
    MatEq (rmatMul A B) (rmatZero m n) := by
  intro i j
  rw [rmatMul_congr (fun _ _ => rfl : MatEq A A) hB i j]
  exact rmatMul_zero_right A i j

private theorem rmatMul_eq_zero_left {m k n : Nat} {A : RMat m k} (B : RMat k n)
    (hA : MatEq A (rmatZero m k)) :
    MatEq (rmatMul A B) (rmatZero m n) := by
  intro i j
  rw [rmatMul_congr hA (fun _ _ => rfl : MatEq B B) i j]
  exact rmatMul_zero_left B i j

/-! ### 6a. Optimal Microsleep Cadence `T_* = sqrt(beta / alpha)` -/

/-- Exact square-free AM–GM identity for the microsleep cadence cost
    `J(T) = alpha * T + beta / T` in cleared form `T * J(T) = alpha * T^2 + beta`. -/
theorem cadence_amgm_square_free (alpha beta T : Int) :
    (alpha * (T * T) + beta) * (alpha * (T * T) + beta) -
      4 * alpha * beta * (T * T) =
    (alpha * (T * T) - beta) * (alpha * (T * T) - beta) := by
  have h4 : 4 * alpha * beta * (T * T) = 4 * (alpha * (T * T) * beta) := by
    simp only [-eq_self, ma, ml, mc] <;> rfl
  rw [h4]
  exact amgm_sq_identity (alpha * (T * T)) beta

/-- Global AM–GM lower bound `(T * J(T))^2 >= 4 * alpha * beta * T^2`. -/
theorem cadence_amgm_ge (alpha beta T : Int) :
    4 * alpha * beta * (T * T) ≤
      (alpha * (T * T) + beta) * (alpha * (T * T) + beta) := by
  exact leSub.mpr (by rw [cadence_amgm_square_free]; exact sqNN _)

/-- Exact rational cadence excess identity: for `alpha * s^2 = beta`,
    `T * (J(T) - J(s)) = (alpha * T^2 + beta) - 2 * alpha * s * T = alpha * (T - s)^2`. -/
theorem cadence_exact_excess {alpha beta s : Int} (T : Int)
    (hs : alpha * (s * s) = beta) :
    (alpha * (T * T) + beta) - 2 * alpha * s * T =
      alpha * ((T - s) * (T - s)) := by
  rw [← hs, sq_expand_sub, dist, ds]
  have hmid : 2 * alpha * s * T = alpha * (2 * (T * s)) := by
    simp only [-eq_self, ma, ml, mc] <;> rfl
  rw [hmid]
  simp only [-eq_self, Int.sub_eq_add_neg, aa, al, ac] <;> rfl

/-- Strict cadence optimality: any `T != s` incurs strictly positive excess. -/
theorem cadence_strict_excess_pos {alpha beta s T : Int}
    (halpha : 0 < alpha) (hs : alpha * (s * s) = beta) (hne : T ≠ s) :
    2 * alpha * s * T < alpha * (T * T) + beta := by
  exact ltSub.mpr (by rw [cadence_exact_excess T hs]; exact posMul halpha (sqPos (subNeZero hne)))

/-- Exact rational fraction form of cadence excess for `T = Tn / Td`, `s = sn / sd`
    with `alpha * sn^2 = beta * sd^2`. -/
theorem cadence_rat_excess {alpha beta sn sd : Int} (Tn Td : Int)
    (hs : alpha * (sn * sn) = beta * (sd * sd)) :
    sd * sd * (alpha * (Tn * Tn) + beta * (Td * Td)) -
      2 * alpha * sn * sd * Tn * Td =
    alpha * ((Tn * sd - sn * Td) * (Tn * sd - sn * Td)) := by
  have h1 : sd * sd * (alpha * (Tn * Tn) + beta * (Td * Td)) =
      alpha * ((Tn * sd) * (Tn * sd)) + alpha * ((sn * Td) * (sn * Td)) := by
    rw [dist]
    have hl : sd * sd * (alpha * (Tn * Tn)) = alpha * ((Tn * sd) * (Tn * sd)) := by
      simp only [-eq_self, ma, ml, mc] <;> rfl
    have hr : sd * sd * (beta * (Td * Td)) = alpha * ((sn * Td) * (sn * Td)) := by
      have ha : sd * sd * (beta * (Td * Td)) = beta * (sd * sd) * (Td * Td) := by
        simp only [-eq_self, ma, ml, mc] <;> rfl
      rw [ha, ← hs]
      simp only [-eq_self, ma, ml, mc] <;> rfl
    rw [hl, hr]
  have h2 : 2 * alpha * sn * sd * Tn * Td =
      2 * alpha * (sn * Td) * (Tn * sd) := by
    simp only [-eq_self, ma, ml, mc] <;> rfl
  rw [h1, h2]
  exact cadence_exact_excess (Tn * sd) rfl

/-- Concrete cadence witness: `alpha = 2, beta = 18, s = 3, T = 2` gives
    `J(3) = 12`, `J(2) = 13`, cleared excess `2 = 2*(2-3)^2` (ordinary excess `1`), square-free residual `100`. -/
theorem cadence_witness :
    (2 : Int) * (3 * 3) = 18 ∧
    (2 : Int) * (3 * 3) + 18 = 36 ∧
    (2 : Int) * (2 * 2) + 18 = 26 ∧
    ((2 : Int) * (2 * 2) + 18) - 2 * 2 * 3 * 2 = 2 ∧
    ((2 : Int) * (2 * 2) + 18) * ((2 : Int) * (2 * 2) + 18) - 4 * 2 * 18 * (2 * 2) = 100 :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-! ### 6b. Compute-Constrained Optimal Duty Cycle `eta_* = min(1, sqrt(u / (c * kappa)))` -/

/-- Cleared numerator of `c * en * ed * J(en / ed)` where
    `J(eta) = u * (1 - eta) / (c * eta) + kappa * eta` (`u = w * d`). -/
def dutyClearedNum (u c kappa en ed : Int) : Int :=
  u * ed * (ed - en) + c * kappa * (en * en)

/-- Exact square-free AM–GM identity for the duty-cycle objective (including
    the constant `-u/c` shift as `+ u * ed * en` in cleared form). -/
theorem duty_amgm_square_free (u c kappa en ed : Int) :
    (dutyClearedNum u c kappa en ed + u * ed * en) *
      (dutyClearedNum u c kappa en ed + u * ed * en) -
      4 * c * kappa * u * ((en * ed) * (en * ed)) =
    (c * kappa * (en * en) - u * (ed * ed)) *
      (c * kappa * (en * en) - u * (ed * ed)) := by
  have hshift : dutyClearedNum u c kappa en ed + u * ed * en =
      c * kappa * (en * en) + u * (ed * ed) := by
    unfold dutyClearedNum
    rw [ds (u * ed) ed en, ac (u * ed * ed - u * ed * en) (c * kappa * (en * en))]
    rw [aa, subAdd, ma u ed ed]
  have h4 : 4 * c * kappa * u * ((en * ed) * (en * ed)) =
      4 * (c * kappa * (en * en) * (u * (ed * ed))) := by
    simp only [-eq_self, ma, ml, mc] <;> rfl
  rw [hshift, h4]
  exact amgm_sq_identity (c * kappa * (en * en)) (u * (ed * ed))

/-- Exact rational interior excess identity: for `c * kappa * sn^2 = u * sd^2`,
    `c * en * ed * sd^2 * (J(en/ed) - J(sn/sd)) = c * kappa * (en * sd - sn * ed)^2`. -/
theorem duty_exact_excess {u c kappa sn sd : Int} (en ed : Int)
    (hs : c * kappa * (sn * sn) = u * (sd * sd)) :
    sd * sd * dutyClearedNum u c kappa en ed -
      en * ed * sd * (2 * c * kappa * sn - u * sd) =
    c * kappa * ((en * sd - sn * ed) * (en * sd - sn * ed)) := by
  unfold dutyClearedNum
  have hcancel : sd * sd * (u * ed * (ed - en) + c * kappa * (en * en)) -
      en * ed * sd * (2 * c * kappa * sn - u * sd) =
      sd * sd * (c * kappa * (en * en) + u * (ed * ed)) -
      2 * (c * kappa) * sn * sd * en * ed := by
    rw [dist, ds (u * ed) ed en, ds (sd * sd), ma u ed ed]
    rw [ds (en * ed * sd) (2 * c * kappa * sn) (u * sd)]
    have hmid : sd * sd * (u * ed * en) = en * ed * sd * (u * sd) := by
      simp only [-eq_self, ma, ml, mc] <;> rfl
    have h2 : en * ed * sd * (2 * c * kappa * sn) = 2 * (c * kappa) * sn * sd * en * ed := by
      simp only [-eq_self, ma, ml, mc] <;> rfl
    rw [hmid, h2, dist (sd * sd) (c * kappa * (en * en)) (u * (ed * ed))]
    have hrear : ∀ A B C D : Int, (A - B + C) - (D - B) = (C + A) - D := by
      intro A B C D
      have h1 : (A - B + C) - (D - B) = (C + A) + (-D + (-B + B)) := by
        simp only [-eq_self, Int.sub_eq_add_neg, negSum, Int.neg_neg, aa, al, ac] <;> rfl
      rw [h1, ac (-B) B, an, Int.add_zero]
      rw [← Int.sub_eq_add_neg]
    exact hrear _ _ _ _
  rw [hcancel]
  exact cadence_rat_excess en ed hs

/-- Strict interior duty-cycle optimality for any `eta != eta_*`. -/
theorem duty_strict_excess_pos {u c kappa sn sd en ed : Int}
    (hc : 0 < c) (hkappa : 0 < kappa)
    (hs : c * kappa * (sn * sn) = u * (sd * sd))
    (hne : en * sd ≠ sn * ed) :
    en * ed * sd * (2 * c * kappa * sn - u * sd) <
      sd * sd * dutyClearedNum u c kappa en ed := by
  exact ltSub.mpr (by rw [duty_exact_excess en ed hs]; exact posMul (posMul hc hkappa) (sqPos (subNeZero hne)))

/-- Exact boundary excess identity comparing `eta = en / ed` against `eta = 1`
    (`J(1) = kappa`): `c * en * ed * (J(eta) - J(1)) = (ed - en) * (u * ed - c * kappa * en)`. -/
theorem duty_boundary_excess (u c kappa en ed : Int) :
    dutyClearedNum u c kappa en ed - c * kappa * (en * ed) =
      (ed - en) * (u * ed - c * kappa * en) := by
  unfold dutyClearedNum
  rw [sd ed en (u * ed - c * kappa * en)]
  rw [ds ed (u * ed) (c * kappa * en), ds en (u * ed) (c * kappa * en)]
  have h1 : u * ed * (ed - en) = ed * (u * ed) - en * (u * ed) := by
    rw [ds (u * ed) ed en, mc (u * ed) ed, mc (u * ed) en]
  have h2 : ed * (c * kappa * en) = c * kappa * (en * ed) := by
    simp only [-eq_self, ma, ml, mc] <;> rfl
  have h3 : en * (c * kappa * en) = c * kappa * (en * en) := by
    simp only [-eq_self, ma, ml, mc] <;> rfl
  rw [h1, h2, h3]
  simp only [-eq_self, Int.sub_eq_add_neg, negSum, Int.neg_neg, aa, al, ac] <;> rfl

/-- In the saturated regime `c * kappa <= u`, the boundary `eta = 1` is the
    unique global minimizer on `(0, 1]`: every `0 < en < ed` has strictly higher cost. -/
theorem duty_boundary_strict_opt {u c kappa en ed : Int}
    (hc : 0 < c) (hkappa : 0 < kappa) (hsat : c * kappa ≤ u)
    (hen : 0 < en) (hlt : en < ed) :
    c * kappa * (en * ed) < dutyClearedNum u c kappa en ed := by
  have hgap : 0 < ed - en := ltSub.mp hlt
  have hck : 0 < c * kappa := posMul hc hkappa
  have h1 : c * kappa * en < c * kappa * ed := ltMulLeft hlt hck
  have h2 : c * kappa * ed ≤ u * ed := leMul hsat (nonneg (ltChain hen hlt))
  have h3 : 0 < u * ed - c * kappa * en := ltSub.mp (ltOfLtLe h1 h2)
  exact ltSub.mpr (by rw [duty_boundary_excess]; exact posMul hgap h3)

/-- Interior duty-cycle strict monotonicity in `kappa`: if `kappa1 < kappa2`,
    then the interior optimal duty cycle strictly decreases (`s2 / d2 < s1 / d1`). -/
theorem duty_interior_kappa_monotone {u c kappa1 kappa2 s1 d1 s2 d2 : Int}
    (hc : 0 < c) (hk1 : 0 < kappa1) (hklt : kappa1 < kappa2)
    (hs1 : 0 < s1) (hd1 : 0 < d1) (hs2 : 0 < s2) (hd2 : 0 < d2)
    (heq1 : c * kappa1 * (s1 * s1) = u * (d1 * d1))
    (heq2 : c * kappa2 * (s2 * s2) = u * (d2 * d2)) :
    s2 * d1 < s1 * d2 := by
  have hk2 : 0 < kappa2 := ltChain hk1 hklt
  have hck2 : 0 < c * kappa2 := posMul hc hk2
  have hsq : c * kappa2 * ((s2 * d1) * (s2 * d1)) <
      c * kappa2 * ((s1 * d2) * (s1 * d2)) := by
    have hL : c * kappa2 * ((s2 * d1) * (s2 * d1)) = u * ((d1 * d2) * (d1 * d2)) := by
      have ha : c * kappa2 * ((s2 * d1) * (s2 * d1)) = c * kappa2 * (s2 * s2) * (d1 * d1) := by
        simp only [-eq_self, ma, ml, mc] <;> rfl
      rw [ha, heq2]
      simp only [-eq_self, ma, ml, mc] <;> rfl
    have hR1 : c * kappa1 * ((s1 * d2) * (s1 * d2)) = u * ((d1 * d2) * (d1 * d2)) := by
      have ha : c * kappa1 * ((s1 * d2) * (s1 * d2)) = c * kappa1 * (s1 * s1) * (d2 * d2) := by
        simp only [-eq_self, ma, ml, mc] <;> rfl
      rw [ha, heq1]
      simp only [-eq_self, ma, ml, mc] <;> rfl
    rw [hL, ← hR1]
    exact ltMul (ltMulLeft hklt hc) (posMul (posMul hs1 hd2) (posMul hs1 hd2))
  have hsq' : (s2 * d1) * (s2 * d1) < (s1 * d2) * (s1 * d2) := by
    have hsub : 0 < c * kappa2 * ((s1 * d2) * (s1 * d2) - (s2 * d1) * (s2 * d1)) := by
      rw [ds]; exact ltSub.mp hsq
    exact ltSub.mpr (reflectPos hck2 hsub)
  have hfac : (s1 * d2 - s2 * d1) * (s1 * d2 + s2 * d1) =
      (s1 * d2) * (s1 * d2) - (s2 * d1) * (s2 * d1) := by
    rw [sd, dist, dist, mc (s2 * d1) (s1 * d2)]
    rw [ac ((s1 * d2) * (s1 * d2)), subBoth]
  have hsum_pos : 0 < s1 * d2 + s2 * d1 := posAdd (posMul hs1 hd2) (posMul hs2 hd1)
  have hprod_pos : 0 < (s1 * d2 + s2 * d1) * (s1 * d2 - s2 * d1) := by
    rw [mc, hfac]; exact ltSub.mp hsq'
  exact ltSub.mpr (reflectPos hsum_pos hprod_pos)

/-- Interior minimum objective value strictly increases in `kappa`:
    `d2 * (2*c*kappa1*s1 - u*d1) < d1 * (2*c*kappa2*s2 - u*d2)`. -/
theorem duty_min_obj_strict_inc_kappa {u c kappa1 kappa2 s1 d1 s2 d2 : Int}
    (hu : 0 < u) (hc : 0 < c) (hk1 : 0 < kappa1) (hklt : kappa1 < kappa2)
    (hs1 : 0 < s1) (hd1 : 0 < d1) (hs2 : 0 < s2) (hd2 : 0 < d2)
    (heq1 : c * kappa1 * (s1 * s1) = u * (d1 * d1))
    (heq2 : c * kappa2 * (s2 * s2) = u * (d2 * d2)) :
    d2 * (2 * c * kappa1 * s1 - u * d1) <
      d1 * (2 * c * kappa2 * s2 - u * d2) := by
  have hk2 : 0 < kappa2 := ltChain hk1 hklt
  have h1sq : (c * kappa1 * s1 * d2) * (c * kappa1 * s1 * d2) =
      c * kappa1 * u * ((d1 * d2) * (d1 * d2)) := by
    have ha : (c * kappa1 * s1 * d2) * (c * kappa1 * s1 * d2) =
        c * kappa1 * (c * kappa1 * (s1 * s1)) * (d2 * d2) := by
      simp only [-eq_self, ma, ml, mc] <;> rfl
    rw [ha, heq1]
    simp only [-eq_self, ma, ml, mc] <;> rfl
  have h2sq : (c * kappa2 * s2 * d1) * (c * kappa2 * s2 * d1) =
      c * kappa2 * u * ((d1 * d2) * (d1 * d2)) := by
    have ha : (c * kappa2 * s2 * d1) * (c * kappa2 * s2 * d1) =
        c * kappa2 * (c * kappa2 * (s2 * s2)) * (d1 * d1) := by
      simp only [-eq_self, ma, ml, mc] <;> rfl
    rw [ha, heq2]
    simp only [-eq_self, ma, ml, mc] <;> rfl
  have hsq_lt : (c * kappa1 * s1 * d2) * (c * kappa1 * s1 * d2) <
      (c * kappa2 * s2 * d1) * (c * kappa2 * s2 * d1) := by
    rw [h1sq, h2sq]
    exact ltMul (ltMul (ltMulLeft hklt hc) hu) (posMul (posMul hd1 hd2) (posMul hd1 hd2))
  have hApos : 0 < c * kappa1 * s1 * d2 := posMul (posMul (posMul hc hk1) hs1) hd2
  have hBpos : 0 < c * kappa2 * s2 * d1 := posMul (posMul (posMul hc hk2) hs2) hd1
  have hAB : c * kappa1 * s1 * d2 < c * kappa2 * s2 * d1 := by
    have hfac : (c * kappa2 * s2 * d1 + c * kappa1 * s1 * d2) *
        (c * kappa2 * s2 * d1 - c * kappa1 * s1 * d2) =
        (c * kappa2 * s2 * d1) * (c * kappa2 * s2 * d1) -
        (c * kappa1 * s1 * d2) * (c * kappa1 * s1 * d2) := by
      rw [mc, sd, dist, dist, mc (c * kappa1 * s1 * d2) (c * kappa2 * s2 * d1)]
      rw [ac ((c * kappa2 * s2 * d1) * (c * kappa2 * s2 * d1)), subBoth]
    have hprod : 0 < (c * kappa2 * s2 * d1 + c * kappa1 * s1 * d2) *
        (c * kappa2 * s2 * d1 - c * kappa1 * s1 * d2) := by
      rw [hfac]; exact ltSub.mp hsq_lt
    exact ltSub.mpr (reflectPos (posAdd hBpos hApos) hprod)
  have h2AB : 2 * (c * kappa1 * s1 * d2) < 2 * (c * kappa2 * s2 * d1) :=
    ltMulLeft hAB (posN (Nat.succ_pos 1))
  rw [ds d2 (2 * c * kappa1 * s1) (u * d1), ds d1 (2 * c * kappa2 * s2) (u * d2)]
  have hL : d2 * (2 * c * kappa1 * s1) = 2 * (c * kappa1 * s1 * d2) := by
    simp only [-eq_self, ma, ml, mc] <;> rfl
  have hR : d1 * (2 * c * kappa2 * s2) = 2 * (c * kappa2 * s2 * d1) := by
    simp only [-eq_self, ma, ml, mc] <;> rfl
  have hU : d2 * (u * d1) = d1 * (u * d2) := by
    simp only [-eq_self, ma, ml, mc] <;> rfl
  rw [hL, hR, hU]
  exact ltAddRight (-(d1 * (u * d2))) h2AB

/-- Saturated-regime minimum objective (`J(1) = kappa`) strictly increases in `kappa`. -/
theorem duty_saturated_obj_strict_inc_kappa {c kappa1 kappa2 : Int}
    (hc : 0 < c) (hklt : kappa1 < kappa2) :
    c * kappa1 < c * kappa2 :=
  ltMulLeft hklt hc

/-- Cross-regime monotonicity across the saturated-to-interior transition:
    if `c * kappa1 <= u < c * kappa2` with interior optimum `eta_2 = s2 / d2`
    satisfying `c * kappa2 * s2^2 = u * d2^2`, then (1) `eta_2 < 1` (`s2 < d2`)
    and (2) the optimal objective strictly increases (`kappa1 < J(eta_2)`). -/
theorem duty_cross_regime_monotone {u c kappa1 kappa2 s2 d2 : Int}
    (hu : 0 < u) (hc : 0 < c) (hk1 : 0 < kappa1)
    (hsat1 : c * kappa1 ≤ u) (hint2 : u < c * kappa2)
    (hs2 : 0 < s2) (hd2 : 0 < d2)
    (heq2 : c * kappa2 * (s2 * s2) = u * (d2 * d2)) :
    s2 < d2 ∧ c * kappa1 * d2 < 2 * c * kappa2 * s2 - u * d2 := by
  have hk2 : 0 < kappa2 := by
    have hck2 : 0 < c * kappa2 := ltChain hu hint2
    exact reflectPos hc hck2
  have hck2 : 0 < c * kappa2 := posMul hc hk2
  have hs2lt : s2 < d2 := by
    have hsq : c * kappa2 * (s2 * s2) < c * kappa2 * (d2 * d2) := by
      rw [heq2]
      exact ltMul hint2 (posMul hd2 hd2)
    have hdiff : 0 < c * kappa2 * (d2 * d2 - s2 * s2) := by
      rw [ds]; exact ltSub.mp hsq
    have hsq' : 0 < d2 * d2 - s2 * s2 := reflectPos hck2 hdiff
    have hfac : (d2 + s2) * (d2 - s2) = d2 * d2 - s2 * s2 := by
      rw [mc, sd, dist, dist, mc s2 d2, ac (d2 * d2), subBoth]
    rw [← hfac] at hsq'
    exact ltSub.mpr (reflectPos (posAdd hd2 hs2) hsq')
  have hud2_lt : u * d2 < c * kappa2 * s2 := by
    have hL : (u * d2) * (u * d2) = u * (u * (d2 * d2)) := by
      simp only [-eq_self, ma, ml, mc] <;> rfl
    have hR : (c * kappa2 * s2) * (c * kappa2 * s2) = (c * kappa2) * (c * kappa2 * (s2 * s2)) := by
      simp only [-eq_self, ma, ml, mc] <;> rfl
    have hsq : (u * d2) * (u * d2) < (c * kappa2 * s2) * (c * kappa2 * s2) := by
      rw [hL, hR, ← heq2]
      exact ltMul hint2 (posMul hck2 (posMul hs2 hs2))
    have hfac : (c * kappa2 * s2 + u * d2) * (c * kappa2 * s2 - u * d2) =
        (c * kappa2 * s2) * (c * kappa2 * s2) - (u * d2) * (u * d2) := by
      rw [mc, sd, dist, dist, mc (u * d2) (c * kappa2 * s2),
          ac ((c * kappa2 * s2) * (c * kappa2 * s2)), subBoth]
    have hprod : 0 < (c * kappa2 * s2 + u * d2) * (c * kappa2 * s2 - u * d2) := by
      rw [hfac]; exact ltSub.mp hsq
    exact ltSub.mpr (reflectPos (posAdd (posMul hck2 hs2) (posMul hu hd2)) hprod)
  have hobj : c * kappa1 * d2 < 2 * c * kappa2 * s2 - u * d2 := by
    have h1 : c * kappa1 * d2 ≤ u * d2 := leMul hsat1 (nonneg hd2)
    have h2 : c * kappa1 * d2 + u * d2 ≤ u * d2 + u * d2 := leAddRight (u * d2) h1
    have h3 : u * d2 + u * d2 < c * kappa2 * s2 + c * kappa2 * s2 := by
      have ha : u * d2 + u * d2 < c * kappa2 * s2 + u * d2 := ltAddRight (u * d2) hud2_lt
      have hb : c * kappa2 * s2 + u * d2 < c * kappa2 * s2 + c * kappa2 * s2 := by
        rw [ac (c * kappa2 * s2) (u * d2), ac (c * kappa2 * s2) (c * kappa2 * s2)]
        exact ltAddRight (c * kappa2 * s2) hud2_lt
      exact ltChain ha hb
    have h4 : c * kappa1 * d2 + u * d2 < 2 * c * kappa2 * s2 := by
      have h2x : c * kappa2 * s2 + c * kappa2 * s2 = 2 * c * kappa2 * s2 := by
        rw [← twoMul]; simp only [-eq_self, ma, ml, mc] <;> rfl
      rw [← h2x]
      exact ltOfLeLt h2 h3
    have hsub := ltAddRight (-(u * d2)) h4
    have hsimpL : c * kappa1 * d2 + u * d2 + -(u * d2) = c * kappa1 * d2 := by
      rw [← Int.sub_eq_add_neg, addSub]
    rw [hsimpL] at hsub
    exact hsub
  have _ := hk1
  exact ⟨hs2lt, hobj⟩

/-- Concrete duty-cycle witnesses across interior (`u=3`), boundary-critical
    (`u=12`), and boundary-saturated (`u=15`) regimes with `c=3, kappa=4`. -/
theorem duty_witness :
    (3 * 4) * (1 * 1) = (3 : Int) * (2 * 2) ∧
    dutyClearedNum 3 3 4 1 2 = 18 ∧
    dutyClearedNum 3 3 4 1 4 = 48 ∧
    (2 * 2) * dutyClearedNum 3 3 4 1 4 - 1 * 4 * 2 * (2 * 3 * 4 * 1 - 3 * 2) = 48 ∧
    (dutyClearedNum 3 3 4 1 4 + 3 * 4 * 1) * (dutyClearedNum 3 3 4 1 4 + 3 * 4 * 1) -
      4 * 3 * 4 * 3 * ((1 * 4) * (1 * 4)) = 1296 ∧
    dutyClearedNum 12 3 4 1 2 - 3 * 4 * (1 * 2) = 12 ∧
    dutyClearedNum 15 3 4 1 2 - 3 * 4 * (1 * 2) = 18 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ### 6c. Cephalopod Local-vs-Global Resolvent Gap & Commutator Equivalence -/

/-- Exact cleared matrix resolvent identity:
    with `V = U + Hoff`, `R*U = d1*I`, `V*S = d2*I`,
    `d2 * R - d1 * S = R * Hoff * S`. -/
theorem resolvent_gap_identity {n : Nat} (U V Hoff R S : Mat n) (d1 d2 : Int)
    (hV : MatEq V (rmatAdd U Hoff))
    (hRU : MatEq (rmatMul R U) (rmatScale d1 (rmatId n)))
    (hVS : MatEq (rmatMul V S) (rmatScale d2 (rmatId n))) :
    MatEq (rmatSub (rmatScale d2 R) (rmatScale d1 S))
      (rmatMul (rmatMul R Hoff) S) := by
  intro i j
  have hHoff : MatEq Hoff (rmatSub V U) := by
    intro r c
    have h := hV r c
    change V r c = U r c + Hoff r c at h
    change Hoff r c = V r c - U r c
    rw [h, ac (U r c) (Hoff r c), addSub]
  have h2 := rmatMul_congr (rmatMul_congr (fun _ _ => rfl : MatEq R R) hHoff)
    (fun _ _ => rfl : MatEq S S) i j
  have h4 := rmatMul_congr (rmatMul_sub_right R V U) (fun _ _ => rfl : MatEq S S) i j
  have h5 := rmatMul_sub_left (rmatMul R V) (rmatMul R U) S i j
  have hRVS : rmatMul (rmatMul R V) S i j = d2 * R i j := by
    rw [rmatMul_assoc R V S i j]
    rw [rmatMul_congr (fun _ _ => rfl : MatEq R R) hVS i j]
    rw [rmatMul_scale_right R d2 (rmatId n) i j]
    change d2 * rmatMul R (rmatId n) i j = d2 * R i j
    rw [rmatMul_id_right R i j]
  have hRUS : rmatMul (rmatMul R U) S i j = d1 * S i j := by
    rw [rmatMul_congr hRU (fun _ _ => rfl : MatEq S S) i j]
    rw [rmatMul_scale_left d1 (rmatId n) S i j]
    change d1 * rmatMul (rmatId n) S i j = d1 * S i j
    rw [rmatMul_id_left S i j]
  change d2 * R i j - d1 * S i j = rmatMul (rmatMul R Hoff) S i j
  rw [h2, h4, h5]
  change d2 * R i j - d1 * S i j = rmatMul (rmatMul R V) S i j - rmatMul (rmatMul R U) S i j
  rw [hRVS, hRUS]

/-- Zero off-block coupling yields zero local-vs-global resolvent gap. -/
theorem resolvent_zero_off_eq {n : Nat} (U V Hoff R S : Mat n) (d1 d2 : Int)
    (hV : MatEq V (rmatAdd U Hoff))
    (hRU : MatEq (rmatMul R U) (rmatScale d1 (rmatId n)))
    (hVS : MatEq (rmatMul V S) (rmatScale d2 (rmatId n)))
    (hz : MatEq Hoff (rmatZero n n)) :
    MatEq (rmatScale d2 R) (rmatScale d1 S) := by
  have hgap := resolvent_gap_identity U V Hoff R S d1 d2 hV hRU hVS
  have hRH0 := rmatMul_eq_zero_right R hz
  have hRHS0 := rmatMul_eq_zero_left S hRH0
  intro i j
  have hg := hgap i j
  change rmatScale d2 R i j - rmatScale d1 S i j = rmatMul (rmatMul R Hoff) S i j at hg
  rw [hRHS0 i j] at hg
  exact eqOfSubZero hg

/-- Nonzero off-block coupling forces a strictly nonzero local-vs-global resolvent gap
    (constructive contrapositive: `d2 * R != d1 * S`). -/
theorem resolvent_nonzero_off_gap {n : Nat} (U V Hoff R S : Mat n) (d1 d2 : Int)
    (hd1 : 0 < d1) (hd2 : 0 < d2)
    (hV : MatEq V (rmatAdd U Hoff))
    (hUR : MatEq (rmatMul U R) (rmatScale d1 (rmatId n)))
    (hRU : MatEq (rmatMul R U) (rmatScale d1 (rmatId n)))
    (hVS : MatEq (rmatMul V S) (rmatScale d2 (rmatId n)))
    (hSV : MatEq (rmatMul S V) (rmatScale d2 (rmatId n)))
    (hne : MatNe Hoff (rmatZero n n)) :
    ¬ MatEq (rmatScale d2 R) (rmatScale d1 S) := by
  intro hzero
  obtain ⟨i0, j0, hij⟩ := hne
  have hgap := resolvent_gap_identity U V Hoff R S d1 d2 hV hRU hVS
  have hRHS0 : MatEq (rmatMul (rmatMul R Hoff) S) (rmatZero n n) := by
    intro i j
    have hg := hgap i j
    change d2 * R i j - d1 * S i j = rmatMul (rmatMul R Hoff) S i j at hg
    have heq := hzero i j
    change d2 * R i j = d1 * S i j at heq
    rw [heq, subSelf] at hg
    exact hg.symm
  have hmul0 : rmatMul (rmatMul U (rmatMul (rmatMul R Hoff) S)) V i0 j0 = 0 :=
    rmatMul_eq_zero_left V (rmatMul_eq_zero_right U hRHS0) i0 j0
  have hURHoff : MatEq (rmatMul U (rmatMul R Hoff)) (rmatScale d1 Hoff) := by
    intro p q
    rw [← rmatMul_assoc U R Hoff p q]
    rw [rmatMul_congr hUR (fun _ _ => rfl : MatEq Hoff Hoff) p q]
    rw [rmatMul_scale_left d1 (rmatId n) Hoff p q]
    change d1 * rmatMul (rmatId n) Hoff p q = d1 * Hoff p q
    rw [rmatMul_id_left Hoff p q]
  have h1 : MatEq (rmatMul U (rmatMul (rmatMul R Hoff) S))
      (rmatScale d1 (rmatMul Hoff S)) := by
    intro r c
    rw [← rmatMul_assoc U (rmatMul R Hoff) S r c]
    rw [rmatMul_congr hURHoff (fun _ _ => rfl : MatEq S S) r c]
    exact rmatMul_scale_left d1 Hoff S r c
  have hmulD : rmatMul (rmatMul U (rmatMul (rmatMul R Hoff) S)) V i0 j0 =
      (d1 * d2) * Hoff i0 j0 := by
    rw [rmatMul_congr h1 (fun _ _ => rfl : MatEq V V) i0 j0]
    rw [rmatMul_scale_left d1 (rmatMul Hoff S) V i0 j0]
    change d1 * rmatMul (rmatMul Hoff S) V i0 j0 = (d1 * d2) * Hoff i0 j0
    rw [rmatMul_assoc Hoff S V i0 j0]
    rw [rmatMul_congr (fun _ _ => rfl : MatEq Hoff Hoff) hSV i0 j0]
    rw [rmatMul_scale_right Hoff d2 (rmatId n) i0 j0]
    change d1 * (d2 * rmatMul Hoff (rmatId n) i0 j0) = (d1 * d2) * Hoff i0 j0
    rw [rmatMul_id_right Hoff i0 j0]
    exact (ma d1 d2 (Hoff i0 j0)).symm
  rw [hmulD] at hmul0
  exact hij (eqZeroOfMulPos (posMul hd1 hd2) hmul0)

/-- Exact cleared WT local-vs-global operator gap (with minus sign):
    `F_blk - F_tot = -(1 - gamma) * a * (R * Hoff * S) / (d1 * d2)`. -/
theorem wt_local_global_gap {n : Nat} (U V Hoff R S : Mat n) (d1 d2 a g_n g_d : Int)
    (hV : MatEq V (rmatAdd U Hoff))
    (hRU : MatEq (rmatMul R U) (rmatScale d1 (rmatId n)))
    (hVS : MatEq (rmatMul V S) (rmatScale d2 (rmatId n))) :
    let Fblk := rmatSub (rmatScale (d1 * g_d) (rmatId n)) (rmatScale ((g_d - g_n) * a) R)
    let Ftot := rmatSub (rmatScale (d2 * g_d) (rmatId n)) (rmatScale ((g_d - g_n) * a) S)
    MatEq (rmatSub (rmatScale d2 Fblk) (rmatScale d1 Ftot))
      (rmatScale (-((g_d - g_n) * a)) (rmatMul (rmatMul R Hoff) S)) := by
  intro Fblk Ftot i j
  have hgap := resolvent_gap_identity U V Hoff R S d1 d2 hV hRU hVS i j
  change d2 * R i j - d1 * S i j = rmatMul (rmatMul R Hoff) S i j at hgap
  change d2 * (d1 * g_d * rmatId n i j - (g_d - g_n) * a * R i j) -
      d1 * (d2 * g_d * rmatId n i j - (g_d - g_n) * a * S i j) =
    -((g_d - g_n) * a) * rmatMul (rmatMul R Hoff) S i j
  rw [← hgap, ds d2, ds d1]
  have hid : d2 * (d1 * g_d * rmatId n i j) = d1 * (d2 * g_d * rmatId n i j) := by
    simp only [-eq_self, ma, ml, mc] <;> rfl
  rw [hid]
  have hrear : ∀ X A B : Int, (X - A) - (X - B) = B - A := by
    intro X A B
    have h1 : (X - A) - (X - B) = (B + -A) + (X + -X) := by
      simp only [-eq_self, Int.sub_eq_add_neg, negSum, Int.neg_neg, aa, al, ac] <;> rfl
    rw [h1, an, Int.add_zero]
    rw [← Int.sub_eq_add_neg]
  rw [hrear]
  rw [ml d1 ((g_d - g_n) * a) (S i j), ml d2 ((g_d - g_n) * a) (R i j)]
  rw [← ds ((g_d - g_n) * a) (d1 * S i j) (d2 * R i j)]
  rw [mn ((g_d - g_n) * a), ← nm ((g_d - g_n) * a), negSub]

/-- Exact cleared commutator identity for resolvents:
    `[H_blk, H_off] * R * S = U * V * [R, S]`, where `U = H_blk + a*I` and `V = U + H_off`. -/
theorem resolvent_commutator_identity {n : Nat} (Hblk Hoff U V R S : Mat n) (a d1 d2 : Int)
    (hU : MatEq U (rmatAdd Hblk (rmatScale a (rmatId n))))
    (hV : MatEq V (rmatAdd U Hoff))
    (hUR : MatEq (rmatMul U R) (rmatScale d1 (rmatId n)))
    (hVS : MatEq (rmatMul V S) (rmatScale d2 (rmatId n))) :
    MatEq (rmatMul (rmatMul (commutator Hblk Hoff) R) S)
      (rmatMul (rmatMul U V) (commutator R S)) := by
  have hCommEq : MatEq (commutator Hblk Hoff) (commutator U V) := by
    intro i j
    have hUV : MatEq (rmatMul U V) (rmatAdd (rmatMul U U) (rmatMul U Hoff)) := by
      intro r c
      rw [rmatMul_congr (fun _ _ => rfl : MatEq U U) hV r c]
      exact rmatMul_add_right U U Hoff r c
    have hVU : MatEq (rmatMul V U) (rmatAdd (rmatMul U U) (rmatMul Hoff U)) := by
      intro r c
      rw [rmatMul_congr hV (fun _ _ => rfl : MatEq U U) r c]
      exact rmatMul_add_left U Hoff U r c
    have hUHoff : MatEq (rmatMul U Hoff)
        (rmatAdd (rmatMul Hblk Hoff) (rmatScale a Hoff)) := by
      intro r c
      rw [rmatMul_congr hU (fun _ _ => rfl : MatEq Hoff Hoff) r c]
      rw [rmatMul_add_left Hblk (rmatScale a (rmatId n)) Hoff r c]
      change rmatMul Hblk Hoff r c + rmatMul (rmatScale a (rmatId n)) Hoff r c =
        rmatMul Hblk Hoff r c + a * Hoff r c
      rw [rmatMul_scale_left a (rmatId n) Hoff r c]
      change rmatMul Hblk Hoff r c + a * rmatMul (rmatId n) Hoff r c =
        rmatMul Hblk Hoff r c + a * Hoff r c
      rw [rmatMul_id_left Hoff r c]
    have hHoffU : MatEq (rmatMul Hoff U)
        (rmatAdd (rmatMul Hoff Hblk) (rmatScale a Hoff)) := by
      intro r c
      rw [rmatMul_congr (fun _ _ => rfl : MatEq Hoff Hoff) hU r c]
      rw [rmatMul_add_right Hoff Hblk (rmatScale a (rmatId n)) r c]
      change rmatMul Hoff Hblk r c + rmatMul Hoff (rmatScale a (rmatId n)) r c =
        rmatMul Hoff Hblk r c + a * Hoff r c
      rw [rmatMul_scale_right Hoff a (rmatId n) r c]
      change rmatMul Hoff Hblk r c + a * rmatMul Hoff (rmatId n) r c =
        rmatMul Hoff Hblk r c + a * Hoff r c
      rw [rmatMul_id_right Hoff r c]
    change rmatMul Hblk Hoff i j - rmatMul Hoff Hblk i j =
      rmatMul U V i j - rmatMul V U i j
    rw [hUV i j, hVU i j]
    change rmatMul Hblk Hoff i j - rmatMul Hoff Hblk i j =
      (rmatMul U U i j + rmatMul U Hoff i j) - (rmatMul U U i j + rmatMul Hoff U i j)
    rw [subBoth, hUHoff i j, hHoffU i j]
    change rmatMul Hblk Hoff i j - rmatMul Hoff Hblk i j =
      (rmatMul Hblk Hoff i j + a * Hoff i j) - (rmatMul Hoff Hblk i j + a * Hoff i j)
    rw [ac (rmatMul Hblk Hoff i j), ac (rmatMul Hoff Hblk i j), subBoth]
  intro i j
  rw [rmatMul_congr (rmatMul_congr hCommEq (fun _ _ => rfl : MatEq R R))
    (fun _ _ => rfl : MatEq S S) i j]
  have hLHS : rmatMul (rmatMul (commutator U V) R) S i j =
      rmatMul (rmatMul (rmatMul U V) R) S i j - (d1 * d2) * rmatId n i j := by
    unfold commutator
    rw [rmatMul_congr (rmatMul_sub_left (rmatMul U V) (rmatMul V U) R)
      (fun _ _ => rfl : MatEq S S) i j]
    rw [rmatMul_sub_left (rmatMul (rmatMul U V) R) (rmatMul (rmatMul V U) R) S i j]
    change rmatMul (rmatMul (rmatMul U V) R) S i j -
        rmatMul (rmatMul (rmatMul V U) R) S i j = _
    have hVUR : MatEq (rmatMul (rmatMul V U) R) (rmatScale d1 V) := by
      intro r c
      rw [rmatMul_assoc V U R r c]
      rw [rmatMul_congr (fun _ _ => rfl : MatEq V V) hUR r c]
      rw [rmatMul_scale_right V d1 (rmatId n) r c]
      change d1 * rmatMul V (rmatId n) r c = d1 * V r c
      rw [rmatMul_id_right V r c]
    have hVURS : rmatMul (rmatMul (rmatMul V U) R) S i j = (d1 * d2) * rmatId n i j := by
      rw [rmatMul_congr hVUR (fun _ _ => rfl : MatEq S S) i j]
      rw [rmatMul_scale_left d1 V S i j]
      change d1 * rmatMul V S i j = (d1 * d2) * rmatId n i j
      rw [hVS i j]
      exact (ma d1 d2 (rmatId n i j)).symm
    rw [hVURS]
  have hRHS : rmatMul (rmatMul U V) (commutator R S) i j =
      rmatMul (rmatMul (rmatMul U V) R) S i j - (d1 * d2) * rmatId n i j := by
    unfold commutator
    rw [rmatMul_sub_right (rmatMul U V) (rmatMul R S) (rmatMul S R) i j]
    change rmatMul (rmatMul U V) (rmatMul R S) i j -
        rmatMul (rmatMul U V) (rmatMul S R) i j = _
    rw [← rmatMul_assoc (rmatMul U V) R S i j]
    have hUVS : MatEq (rmatMul (rmatMul U V) S) (rmatScale d2 U) := by
      intro r c
      rw [rmatMul_assoc U V S r c]
      rw [rmatMul_congr (fun _ _ => rfl : MatEq U U) hVS r c]
      rw [rmatMul_scale_right U d2 (rmatId n) r c]
      change d2 * rmatMul U (rmatId n) r c = d2 * U r c
      rw [rmatMul_id_right U r c]
    have hUVSR : rmatMul (rmatMul U V) (rmatMul S R) i j = (d1 * d2) * rmatId n i j := by
      rw [← rmatMul_assoc (rmatMul U V) S R i j]
      rw [rmatMul_congr hUVS (fun _ _ => rfl : MatEq R R) i j]
      rw [rmatMul_scale_left d2 U R i j]
      change d2 * rmatMul U R i j = (d1 * d2) * rmatId n i j
      rw [hUR i j]
      change d2 * (d1 * rmatId n i j) = d1 * d2 * rmatId n i j
      rw [← ma d2 d1 (rmatId n i j), mc d2 d1]
    rw [hUVSR]
  rw [hLHS, hRHS]

/-- Constructive equivalence: the local and global resolvents commute iff
    the block-diagonal curvature commutes with the off-block coupling. -/
theorem resolvent_commute_iff {n : Nat} (Hblk Hoff U V R S : Mat n) (a d1 d2 : Int)
    (hd1 : 0 < d1) (hd2 : 0 < d2)
    (hU : MatEq U (rmatAdd Hblk (rmatScale a (rmatId n))))
    (hV : MatEq V (rmatAdd U Hoff))
    (hUR : MatEq (rmatMul U R) (rmatScale d1 (rmatId n)))
    (hRU : MatEq (rmatMul R U) (rmatScale d1 (rmatId n)))
    (hVS : MatEq (rmatMul V S) (rmatScale d2 (rmatId n)))
    (hSV : MatEq (rmatMul S V) (rmatScale d2 (rmatId n))) :
    MatEq (commutator Hblk Hoff) (rmatZero n n) ↔
      MatEq (commutator R S) (rmatZero n n) := by
  have hid := resolvent_commutator_identity Hblk Hoff U V R S a d1 d2 hU hV hUR hVS
  constructor
  · intro hC i j
    have hUVC0 : MatEq (rmatMul (rmatMul U V) (commutator R S)) (rmatZero n n) := by
      intro r c
      rw [← hid r c]
      exact rmatMul_eq_zero_left S (rmatMul_eq_zero_left R hC) r c
    have h0 : rmatMul S (rmatMul R (rmatMul (rmatMul U V) (commutator R S))) i j = 0 :=
      rmatMul_eq_zero_right S (rmatMul_eq_zero_right R hUVC0) i j
    have hRUV1 : MatEq (rmatMul R (rmatMul U V)) (rmatScale d1 V) := by
      intro p q
      rw [← rmatMul_assoc R U V p q]
      rw [rmatMul_congr hRU (fun _ _ => rfl : MatEq V V) p q]
      rw [rmatMul_scale_left d1 (rmatId n) V p q]
      change d1 * rmatMul (rmatId n) V p q = d1 * V p q
      rw [rmatMul_id_left V p q]
    have hRUV : MatEq (rmatMul R (rmatMul (rmatMul U V) (commutator R S)))
        (rmatScale d1 (rmatMul V (commutator R S))) := by
      intro r c
      rw [← rmatMul_assoc R (rmatMul U V) (commutator R S) r c]
      rw [rmatMul_congr hRUV1 (fun _ _ => rfl : MatEq (commutator R S) (commutator R S)) r c]
      exact rmatMul_scale_left d1 V (commutator R S) r c
    have hD : rmatMul S (rmatMul R (rmatMul (rmatMul U V) (commutator R S))) i j =
        (d1 * d2) * commutator R S i j := by
      rw [rmatMul_congr (fun _ _ => rfl : MatEq S S) hRUV i j]
      rw [rmatMul_scale_right S d1 (rmatMul V (commutator R S)) i j]
      change d1 * rmatMul S (rmatMul V (commutator R S)) i j = _
      rw [← rmatMul_assoc S V (commutator R S) i j]
      rw [rmatMul_congr hSV (fun _ _ => rfl : MatEq (commutator R S) (commutator R S)) i j]
      rw [rmatMul_scale_left d2 (rmatId n) (commutator R S) i j]
      change d1 * (d2 * rmatMul (rmatId n) (commutator R S) i j) = _
      rw [rmatMul_id_left (commutator R S) i j]
      exact (ma d1 d2 (commutator R S i j)).symm
    rw [hD] at h0
    exact eqZeroOfMulPos (posMul hd1 hd2) h0
  · intro hC i j
    have hCRS0 : MatEq (rmatMul (rmatMul (commutator Hblk Hoff) R) S) (rmatZero n n) := by
      intro r c
      rw [hid r c]
      exact rmatMul_eq_zero_right (rmatMul U V) hC r c
    have h0 : rmatMul (rmatMul (rmatMul (rmatMul (commutator Hblk Hoff) R) S) V) U i j = 0 :=
      rmatMul_eq_zero_left U (rmatMul_eq_zero_left V hCRS0) i j
    have hSVstep : MatEq (rmatMul (rmatMul (rmatMul (commutator Hblk Hoff) R) S) V)
        (rmatScale d2 (rmatMul (commutator Hblk Hoff) R)) := by
      intro r c
      rw [rmatMul_assoc (rmatMul (commutator Hblk Hoff) R) S V r c]
      rw [rmatMul_congr (fun _ _ => rfl) hSV r c]
      rw [rmatMul_scale_right _ d2 (rmatId n) r c]
      change d2 * rmatMul (rmatMul (commutator Hblk Hoff) R) (rmatId n) r c = _
      rw [rmatMul_id_right _ r c]
      rfl
    have hD : rmatMul (rmatMul (rmatMul (rmatMul (commutator Hblk Hoff) R) S) V) U i j =
        (d2 * d1) * commutator Hblk Hoff i j := by
      rw [rmatMul_congr hSVstep (fun _ _ => rfl : MatEq U U) i j]
      rw [rmatMul_scale_left d2 (rmatMul (commutator Hblk Hoff) R) U i j]
      change d2 * rmatMul (rmatMul (commutator Hblk Hoff) R) U i j = _
      rw [rmatMul_assoc (commutator Hblk Hoff) R U i j]
      rw [rmatMul_congr (fun _ _ => rfl) hRU i j]
      rw [rmatMul_scale_right _ d1 (rmatId n) i j]
      change d2 * (d1 * rmatMul (commutator Hblk Hoff) (rmatId n) i j) = _
      rw [rmatMul_id_right _ i j]
      exact (ma d2 d1 _).symm
    rw [hD] at h0
    exact eqZeroOfMulPos (posMul hd2 hd1) h0

/-! ### Section 3c Concrete 2×2 and 4×4 Noncommuting Resolvent Witnesses -/

def res2Hblk : Mat 2 := fun i j =>
  match i.val, j.val with | 0, 0 => 2 | 1, 1 => 3 | _, _ => 0

def res2Hoff : Mat 2 := fun i j =>
  match i.val, j.val with | 0, 1 => -1 | 1, 0 => -1 | _, _ => 0

def res2U : Mat 2 := rmatAdd res2Hblk (rmatId 2)
def res2V : Mat 2 := rmatAdd res2U res2Hoff

def res2R : Mat 2 := fun i j =>
  match i.val, j.val with | 0, 0 => 4 | 1, 1 => 3 | _, _ => 0

def res2S : Mat 2 := fun i j =>
  match i.val, j.val with | 0, 0 => 4 | 0, 1 => 1 | 1, 0 => 1 | _, _ => 3

/-- Concrete 2×2 cephalopod resolvent witness (`a = 1`, `d1 = 12`, `d2 = 11`,
    noncommuting `[H_blk, H_off] != 0` and `[R, S] != 0`). -/
theorem resolvent_witness_2x2 :
    MatEq (rmatMul res2U res2R) (rmatScale 12 (rmatId 2)) ∧
    MatEq (rmatMul res2R res2U) (rmatScale 12 (rmatId 2)) ∧
    MatEq (rmatMul res2V res2S) (rmatScale 11 (rmatId 2)) ∧
    MatEq (rmatMul res2S res2V) (rmatScale 11 (rmatId 2)) ∧
    MatEq (rmatSub (rmatScale 11 res2R) (rmatScale 12 res2S))
      (rmatMul (rmatMul res2R res2Hoff) res2S) ∧
    commutator res2Hblk res2Hoff ⟨0, Nat.succ_pos 1⟩ ⟨1, Nat.le.intro (k := 0) rfl⟩ = 1 ∧
    commutator res2R res2S ⟨0, Nat.succ_pos 1⟩ ⟨1, Nat.le.intro (k := 0) rfl⟩ = 1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, rfl, rfl⟩
  · exact fin2_all (fin2_all rfl rfl) (fin2_all rfl rfl)
  · exact fin2_all (fin2_all rfl rfl) (fin2_all rfl rfl)
  · exact fin2_all (fin2_all rfl rfl) (fin2_all rfl rfl)
  · exact fin2_all (fin2_all rfl rfl) (fin2_all rfl rfl)
  · exact fin2_all (fin2_all rfl rfl) (fin2_all rfl rfl)

def res4Hblk : Mat 4 := fun i j =>
  match i.val, j.val with
  | 0, 0 => 3 | 0, 1 => 1 | 1, 0 => 1 | 1, 1 => 3
  | 2, 2 => 3 | 3, 3 => 2 | _, _ => 0

def res4Hoff : Mat 4 := fun i j =>
  match i.val, j.val with
  | 0, 2 => 1 | 0, 3 => 1 | 1, 2 => -1 | 1, 3 => 1
  | 2, 0 => 1 | 2, 1 => -1 | 3, 0 => 1 | 3, 1 => 1
  | _, _ => 0

def res4U : Mat 4 := rmatAdd res4Hblk (rmatId 4)
def res4V : Mat 4 := rmatAdd res4U res4Hoff

def res4R : Mat 4 := fun i j =>
  match i.val, j.val with
  | 0, 0 => 16 | 0, 1 => -4 | 1, 0 => -4 | 1, 1 => 16
  | 2, 2 => 15 | 3, 3 => 20 | _, _ => 0

def res4S : Mat 4 := fun i j =>
  match i.val, j.val with
  | 0, 0 => 41  | 0, 1 => -11 | 0, 2 => -13 | 0, 3 => -10
  | 1, 0 => -11 | 1, 1 => 41  | 1, 2 => 13  | 1, 3 => -10
  | 2, 0 => -13 | 2, 1 => 13  | 2, 2 => 39  | 2, 3 => 0
  | 3, 0 => -10 | 3, 1 => -10 | 3, 2 => 0   | _, _ => 50

/-- Concrete 4×4 cephalopod resolvent witness reusing Section 2's block Hessian
    (`a = 1`, `d1 = 60`, `d2 = 130`, explicit noncommuting off-block coupling). -/
theorem resolvent_witness_4x4 :
    MatEq (rmatMul res4U res4R) (rmatScale 60 (rmatId 4)) ∧
    MatEq (rmatMul res4R res4U) (rmatScale 60 (rmatId 4)) ∧
    MatEq (rmatMul res4V res4S) (rmatScale 130 (rmatId 4)) ∧
    MatEq (rmatMul res4S res4V) (rmatScale 130 (rmatId 4)) ∧
    MatEq (rmatSub (rmatScale 130 res4R) (rmatScale 60 res4S))
      (rmatMul (rmatMul res4R res4Hoff) res4S) ∧
    commutator res4Hblk res4Hoff ⟨0, Nat.succ_pos 3⟩ ⟨2, Nat.le.intro (k := 1) rfl⟩ = -1 ∧
    commutator res4R res4S ⟨0, Nat.succ_pos 3⟩ ⟨2, Nat.le.intro (k := 1) rfl⟩ = -65 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, rfl, rfl⟩
  · exact fin4_all (fin4_all rfl rfl rfl rfl) (fin4_all rfl rfl rfl rfl)
      (fin4_all rfl rfl rfl rfl) (fin4_all rfl rfl rfl rfl)
  · exact fin4_all (fin4_all rfl rfl rfl rfl) (fin4_all rfl rfl rfl rfl)
      (fin4_all rfl rfl rfl rfl) (fin4_all rfl rfl rfl rfl)
  · exact fin4_all (fin4_all rfl rfl rfl rfl) (fin4_all rfl rfl rfl rfl)
      (fin4_all rfl rfl rfl rfl) (fin4_all rfl rfl rfl rfl)
  · exact fin4_all (fin4_all rfl rfl rfl rfl) (fin4_all rfl rfl rfl rfl)
      (fin4_all rfl rfl rfl rfl) (fin4_all rfl rfl rfl rfl)
  · exact fin4_all (fin4_all rfl rfl rfl rfl) (fin4_all rfl rfl rfl rfl)
      (fin4_all rfl rfl rfl rfl) (fin4_all rfl rfl rfl rfl)

/-! ## Section 4: Drosophila Schmitt Switch & Cnidarian Bond-Laplacian -/

/-! ### 7a. Constructive Ceiling Division & Hysteretic Schmitt-Trigger Switch -/

/-- Structural fuel-bounded positive ceiling division `ceil(gap / D)`. -/
def ceilDivAux : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | fuel + 1, gap, D =>
    if gap ≤ D then 1 else 1 + ceilDivAux fuel (gap - D) D

def ceilDivPos (gap D : Nat) : Nat := ceilDivAux gap gap D

private theorem ceilDivAux_spec : ∀ fuel gap D : Nat,
    0 < gap → 0 < D → gap ≤ fuel →
    0 < ceilDivAux fuel gap D ∧
    (ceilDivAux fuel gap D - 1) * D < gap ∧
    gap ≤ ceilDivAux fuel gap D * D
  | 0, gap, _, hgap, _, hle => False.elim (Nat.not_lt_zero _ (Nat.lt_of_lt_of_le hgap hle))
  | fuel + 1, gap, D, hgap, hD, hle => by
    unfold ceilDivAux
    by_cases hgd : gap ≤ D
    · rw [itePos hgd]
      refine ⟨Nat.succ_pos 0, ?_, ?_⟩
      · change 0 * D < gap
        rw [Nat.zero_mul]
        exact hgap
      · rw [Nat.one_mul]
        exact hgd
    · rw [iteNeg hgd]
      have hDlt : D < gap := by
        cases Nat.lt_or_ge D gap with
        | inl h => exact h
        | inr h => exact False.elim (hgd h)
      have hgap' : 0 < gap - D := by
        obtain ⟨k, hk⟩ := Nat.le.dest hDlt
        have heq : gap - D = k + 1 := by
          have hk' : gap = (k + 1) + D := by
            rw [← hk]
            change D + 1 + k = k + 1 + D
            rw [Nat.add_comm D 1, Nat.add_assoc 1 D k, Nat.add_comm D k, ← Nat.add_assoc 1 k D, Nat.add_comm 1 k]
          rw [hk', ncut]
        rw [heq]
        exact Nat.succ_pos k
      have hle' : gap - D ≤ fuel := by
        have hsub1 : gap - D ≤ gap - 1 := by
          obtain ⟨m, hm⟩ := Nat.le.dest hD
          obtain ⟨r, hr⟩ := Nat.le.dest (Nat.le_of_lt hDlt)
          have hgapEq : gap = r + D := by rw [← hr, Nat.add_comm]
          have hD1 : D = m + 1 := by rw [← hm, Nat.add_comm]
          have hsubD : gap - D = r := by rw [hgapEq, ncut]
          have hsubOne : gap - 1 = r + m := by
            rw [hgapEq, hD1, ← Nat.add_assoc, ncut]
          rw [hsubD, hsubOne]
          exact Nat.le_add_right r m
        have hle1 : gap - 1 ≤ fuel := by
          cases gap with
          | zero => exact False.elim (Nat.not_lt_zero 0 hgap)
          | succ g' =>
            have : g' + 1 - 1 = g' := ncut g' 1
            rw [this]
            exact Nat.le_of_succ_le_succ hle
        exact Nat.le_trans hsub1 hle1
      have hrec := ceilDivAux_spec fuel (gap - D) D hgap' hD hle'
      have hpos := hrec.1
      have hlt := hrec.2.1
      have hup := hrec.2.2
      refine ⟨Nat.lt_of_lt_of_le (Nat.succ_pos 0) (Nat.le_add_right 1 (ceilDivAux fuel (gap - D) D)), ?_, ?_⟩
      · have hsub : 1 + ceilDivAux fuel (gap - D) D - 1 = ceilDivAux fuel (gap - D) D := by
          rw [Nat.add_comm 1, ncut]
        rw [hsub]
        have hk1 : ceilDivAux fuel (gap - D) D = (ceilDivAux fuel (gap - D) D - 1) + 1 :=
          (nsub_add_cancel hpos).symm
        have hmul : ceilDivAux fuel (gap - D) D * D =
            (ceilDivAux fuel (gap - D) D - 1) * D + D := by
          conv => lhs; rw [hk1]
          rw [ndis _ 1 D, Nat.one_mul]
        rw [hmul]
        have hadd : (ceilDivAux fuel (gap - D) D - 1) * D + D < (gap - D) + D := by
          obtain ⟨t, ht⟩ := Nat.le.dest hlt
          exact Nat.le.intro (k := t) (by
            have hre : ((ceilDivAux fuel (gap - D) D - 1) * D + 1 + t) + D =
                ((ceilDivAux fuel (gap - D) D - 1) * D + D) + 1 + t := by
              rw [Nat.add_assoc ((ceilDivAux fuel (gap - D) D - 1) * D + 1) t D, Nat.add_comm t D]
              rw [← Nat.add_assoc ((ceilDivAux fuel (gap - D) D - 1) * D + 1) D t]
              rw [Nat.add_assoc ((ceilDivAux fuel (gap - D) D - 1) * D) 1 D, Nat.add_comm 1 D]
              rw [← Nat.add_assoc]
            rw [← hre, ht])
        rw [nsub_add_cancel (Nat.le_of_lt hDlt)] at hadd
        exact hadd
      · have hmul : (1 + ceilDivAux fuel (gap - D) D) * D = D + ceilDivAux fuel (gap - D) D * D := by
          rw [ndis 1 _ D, Nat.one_mul]
        rw [hmul, Nat.add_comm D]
        have hadd := nadd_le_add_right D hup
        rw [nsub_add_cancel (Nat.le_of_lt hDlt)] at hadd
        exact hadd

/-- Exact constructive specification of `ceilDivPos gap D`:
    `0 < K ∧ (K - 1) * D < gap ∧ gap ≤ K * D`. -/
theorem ceilDivPos_spec {gap D : Nat} (hgap : 0 < gap) (hD : 0 < D) :
    0 < ceilDivPos gap D ∧
    (ceilDivPos gap D - 1) * D < gap ∧
    gap ≤ ceilDivPos gap D * D :=
  ceilDivAux_spec gap gap D hgap hD (Nat.le_refl gap)

/-- Uniqueness of the integer ceiling characterization `(K - 1) * D < gap <= K * D`. -/
theorem ceilDiv_unique {gap D K1 K2 : Nat}
    (h1a : (K1 - 1) * D < gap) (h1b : gap ≤ K1 * D)
    (h2a : (K2 - 1) * D < gap) (h2b : gap ≤ K2 * D) : K1 = K2 := by
  cases Nat.lt_or_ge K1 K2 with
  | inl hlt =>
    have hle : K1 ≤ K2 - 1 := by
      cases K2 with
      | zero => exact False.elim (Nat.not_lt_zero K1 hlt)
      | succ m =>
        have : m + 1 - 1 = m := ncut m 1
        rw [this]
        exact Nat.le_of_succ_le_succ hlt
    have hmul : K1 * D ≤ (K2 - 1) * D := Nat.mul_le_mul_right D hle
    exact False.elim (Nat.lt_irrefl gap (Nat.lt_of_le_of_lt (Nat.le_trans h1b hmul) h2a))
  | inr hge =>
    cases Nat.lt_or_ge K2 K1 with
    | inl hlt =>
      have hle : K2 ≤ K1 - 1 := by
        cases K1 with
        | zero => exact False.elim (Nat.not_lt_zero K2 hlt)
        | succ m =>
          have : m + 1 - 1 = m := ncut m 1
          rw [this]
          exact Nat.le_of_succ_le_succ hlt
      have hmul : K2 * D ≤ (K1 - 1) * D := Nat.mul_le_mul_right D hle
      exact False.elim (Nat.lt_irrefl gap (Nat.lt_of_le_of_lt (Nat.le_trans h2b hmul) h1a))
    | inr hge2 => exact Nat.le_antisymm hge2 hge

/-- Dual-threshold Schmitt-trigger transition (`false` = awake, `true` = asleep):
    awake enters sleep at `s >= h`; sleeping exits at `s <= l`. -/
def schmittStep (l h : Int) (st : Bool) (s : Int) : Bool :=
  match st with
  | false => if h ≤ s then true else false
  | true => if s ≤ l then false else true

def schmittRun (l h : Int) (st0 : Bool) (seq : Nat → Int) : Nat → Bool
  | 0 => st0
  | t + 1 => schmittStep l h (schmittRun l h st0 seq t) (seq t)

def wakeToSleepInc (prev next : Bool) : Nat :=
  match prev, next with
  | false, false => 0
  | false, true => 1
  | true, false => 0
  | true, true => 0

def flipInc (prev next : Bool) : Nat :=
  match prev, next with
  | false, false => 0
  | false, true => 1
  | true, false => 1
  | true, true => 0

def schmittTriggers (l h : Int) (st0 : Bool) (seq : Nat → Int) : Nat → Nat
  | 0 => 0
  | t + 1 => schmittTriggers l h st0 seq t +
      wakeToSleepInc (schmittRun l h st0 seq t) (schmittRun l h st0 seq (t + 1))

def schmittFlips (l h : Int) (st0 : Bool) (seq : Nat → Int) : Nat → Nat
  | 0 => 0
  | t + 1 => schmittFlips l h st0 seq t +
      flipInc (schmittRun l h st0 seq t) (schmittRun l h st0 seq (t + 1))

def singleStep (theta s : Int) : Bool :=
  if theta ≤ s then true else false

def singleRun (theta : Int) (st0 : Bool) (seq : Nat → Int) : Nat → Bool
  | 0 => st0
  | t + 1 => singleStep theta (seq t)

def singleFlips (theta : Int) (st0 : Bool) (seq : Nat → Int) : Nat → Nat
  | 0 => 0
  | t + 1 => singleFlips theta st0 seq t +
      flipInc (singleRun theta st0 seq t) (singleRun theta st0 seq (t + 1))

/-- Zero-waste theorem (state): if `seq t < h` for all `t < N`, starting awake
    never enters sleep through step `N`. -/
theorem schmitt_zero_waste_state (l h : Int) (seq : Nat → Int) :
    ∀ N : Nat, (∀ t, t < N → seq t < h) →
    ∀ t, t ≤ N → schmittRun l h false seq t = false := by
  intro N hlt t ht
  induction t with
  | zero => rfl
  | succ k ih =>
    have hk_le : k ≤ N := Nat.le_trans (Nat.le_succ k) ht
    have hprev := ih hk_le
    have hsk : seq k < h := hlt k ht
    have hnot : ¬ (h ≤ seq k) := fun hge => notLeOfLt hsk hge
    change schmittStep l h (schmittRun l h false seq k) (seq k) = false
    rw [hprev]
    unfold schmittStep
    exact iteNeg hnot

/-- Zero-waste theorem (triggers & flips): sub-threshold inputs cause `0` triggers and `0` flips. -/
theorem schmitt_zero_waste_triggers (l h : Int) (seq : Nat → Int) :
    ∀ N : Nat, (∀ t, t < N → seq t < h) →
    schmittTriggers l h false seq N = 0 ∧ schmittFlips l h false seq N = 0 := by
  intro N hlt
  induction N with
  | zero => exact ⟨rfl, rfl⟩
  | succ k ih =>
    have hlt_k : ∀ t, t < k → seq t < h := fun t ht => hlt t (Nat.lt_trans ht (Nat.lt_succ_self k))
    have ⟨htrig, hflip⟩ := ih hlt_k
    have hs1 := schmitt_zero_waste_state l h seq (k + 1) hlt k (Nat.le_succ k)
    have hs2 := schmitt_zero_waste_state l h seq (k + 1) hlt (k + 1) (Nat.le_refl (k + 1))
    constructor
    · change schmittTriggers l h false seq k +
        wakeToSleepInc (schmittRun l h false seq k) (schmittRun l h false seq (k + 1)) = 0
      rw [htrig, hs1, hs2]; rfl
    · change schmittFlips l h false seq k +
        flipInc (schmittRun l h false seq k) (schmittRun l h false seq (k + 1)) = 0
      rw [hflip, hs1, hs2]; rfl

/-- Downward Lipschitz telescoping: `seq (t0 + j) - seq (t0 + j + 1) <= D`
    implies `seq t0 - m * D <= seq (t0 + m)`. -/
theorem schmitt_lipschitz_lower (seq : Nat → Int) (t0 : Nat) (D : Int) :
    ∀ m : Nat, (∀ j, j < m → seq (t0 + j) - seq (t0 + j + 1) ≤ D) →
    seq t0 - (m : Int) * D ≤ seq (t0 + m) := by
  intro m hlip
  induction m with
  | zero =>
    rw [natCast_zero_eq, mz, subZero, Nat.add_zero]
    exact leSub.mpr (by rw [subSelf]; exact nnCast.mpr ⟨0, rfl⟩)
  | succ k ih =>
    have hprev := ih (fun j hj => hlip j (Nat.lt_trans hj (Nat.lt_succ_self k)))
    have hstep := hlip k (Nat.lt_succ_self k)
    have hcast : ((k + 1 : Nat) : Int) * D = (k : Int) * D + D := by
      rw [natCast_succ_eq, disr, Int.one_mul]
    rw [hcast]
    have hsub1 : seq t0 - ((k : Int) * D + D) = (seq t0 - (k : Int) * D) - D := by
      simp only [-eq_self, Int.sub_eq_add_neg, negSum, aa, al, ac] <;> rfl
    rw [hsub1]
    have hstep' : seq (t0 + k) - D ≤ seq (t0 + k + 1) := by
      have heq : seq (t0 + k + 1) - (seq (t0 + k) - D) = D - (seq (t0 + k) - seq (t0 + k + 1)) := by
        simp only [-eq_self, Int.sub_eq_add_neg, negSum, Int.neg_neg, aa, al, ac] <;> rfl
      exact leSub.mpr (by rw [heq]; exact leSub.mp hstep)
    exact leChain (leAddRight (-D) hprev) hstep'

/-- Upward Lipschitz telescoping: `seq (t0 + j + 1) - seq (t0 + j) <= D`
    implies `seq (t0 + m) <= seq t0 + m * D`. -/
theorem schmitt_lipschitz_upper (seq : Nat → Int) (t0 : Nat) (D : Int) :
    ∀ m : Nat, (∀ j, j < m → seq (t0 + j + 1) - seq (t0 + j) ≤ D) →
    seq (t0 + m) ≤ seq t0 + (m : Int) * D := by
  intro m hlip
  induction m with
  | zero =>
    rw [natCast_zero_eq, mz, Int.add_zero, Nat.add_zero]
    exact leSub.mpr (by rw [subSelf]; exact nnCast.mpr ⟨0, rfl⟩)
  | succ k ih =>
    have hprev := ih (fun j hj => hlip j (Nat.lt_trans hj (Nat.lt_succ_self k)))
    have hstep := hlip k (Nat.lt_succ_self k)
    have hcast : ((k + 1 : Nat) : Int) * D = (k : Int) * D + D := by
      rw [natCast_succ_eq, disr, Int.one_mul]
    rw [hcast, ← aa]
    have hstep' : seq (t0 + k + 1) ≤ seq (t0 + k) + D := by
      have heq : seq (t0 + k) + D - seq (t0 + k + 1) = D - (seq (t0 + k + 1) - seq (t0 + k)) := by
        simp only [-eq_self, Int.sub_eq_add_neg, negSum, Int.neg_neg, aa, al, ac] <;> rfl
      exact leSub.mpr (by rw [heq]; exact leSub.mp hstep)
    exact leChain hstep' (leAddRight D hprev)

/-- Minimum sleep dwell / zero-chattering theorem:
    after entering sleep at `t0` (`seq t0 >= h`), with downward step bound `D > 0`
    and `K` satisfying `(K - 1) * D < h - l`, the switch stays asleep for all
    `j < K` (cannot exit sleep in fewer than `K` steps after `t0`). -/
theorem schmitt_min_sleep_dwell {l h D : Int} {K t0 : Nat} {st0 : Bool} {seq : Nat → Int}
    (hD : 0 < D) (hK : ((K - 1 : Nat) : Int) * D < h - l)
    (hEnter : schmittRun l h st0 seq (t0 + 1) = true)
    (hStart : h ≤ seq t0)
    (hlip : ∀ j, j + 1 < K → seq (t0 + j) - seq (t0 + j + 1) ≤ D) :
    ∀ j, j < K → schmittRun l h st0 seq (t0 + 1 + j) = true := by
  intro j hj
  induction j with
  | zero => exact hEnter
  | succ m ih =>
    have hprev := ih (Nat.lt_trans (Nat.lt_succ_self m) hj)
    have hlip_m : ∀ i, i < m + 1 → seq (t0 + i) - seq (t0 + i + 1) ≤ D :=
      fun i hi => hlip i (Nat.lt_of_le_of_lt hi hj)
    have hlow := schmitt_lipschitz_lower seq t0 D (m + 1) hlip_m
    have hm_le : m + 1 ≤ K - 1 := by
      cases K with
      | zero => exact False.elim (Nat.not_lt_zero _ hj)
      | succ k' =>
        have : k' + 1 - 1 = k' := ncut k' 1
        rw [this]; exact Nat.le_of_succ_le_succ hj
    have hm_int : ((m + 1 : Nat) : Int) ≤ ((K - 1 : Nat) : Int) := by
      obtain ⟨r, hr⟩ := Nat.le.dest hm_le
      rw [← hr]
      exact leSub.mpr (nnCast.mpr ⟨r, by
        have hcast : ((m + 1 + r : Nat) : Int) = ((m + 1 : Nat) : Int) + (r : Int) := by
          rw [← dz, ← dz, ← dz, da, Nat.add_zero]
        rw [hcast, ac (((m + 1 : Nat) : Int)) (r : Int), addSub]⟩)
    have hmD : ((m + 1 : Nat) : Int) * D ≤ ((K - 1 : Nat) : Int) * D :=
      leMul hm_int (nonneg hD)
    have hgt_l : l < seq (t0 + (m + 1)) := by
      have h1 : ((m + 1 : Nat) : Int) * D < h - l := ltOfLeLt hmD hK
      have h2 : l < h - ((m + 1 : Nat) : Int) * D := by
        have heq : h - ((m + 1 : Nat) : Int) * D - l = (h - l) - ((m + 1 : Nat) : Int) * D := by
          simp only [-eq_self, Int.sub_eq_add_neg, aa, al, ac] <;> rfl
        exact ltSub.mpr (by rw [heq]; exact ltSub.mp h1)
      have h3 : h - ((m + 1 : Nat) : Int) * D ≤ seq t0 - ((m + 1 : Nat) : Int) * D :=
        leAddRight (-(((m + 1 : Nat) : Int) * D)) hStart
      exact ltOfLtLe h2 (leChain h3 hlow)
    have hnotle : ¬ (seq (t0 + (m + 1)) ≤ l) := fun hle => notLeOfLt hgt_l hle
    have hidx : t0 + 1 + (m + 1) = (t0 + 1 + m) + 1 := Nat.add_assoc (t0 + 1) m 1
    have hidx2 : t0 + 1 + m = t0 + (m + 1) := by rw [Nat.add_assoc t0 1 m, Nat.add_comm 1 m]
    rw [hidx]
    change schmittStep l h (schmittRun l h st0 seq (t0 + 1 + m)) (seq (t0 + 1 + m)) = true
    rw [hprev, hidx2]
    unfold schmittStep
    exact iteNeg hnotle

/-- Sharpness ramp `max(l, h - j * D)` entering at `0`, staying asleep for `j < K`,
    and exiting at exactly step `K` when `h - l <= K * D`. -/
def sleepSharpSeq (l h D : Int) (j : Nat) : Int :=
  if l ≤ h - (j : Int) * D then h - (j : Int) * D else l

theorem schmitt_sleep_dwell_sharp {l h D : Int} {K : Nat}
    (hD : 0 < D) (hKlo : ((K - 1 : Nat) : Int) * D < h - l)
    (hKhi : h - l ≤ (K : Int) * D) (hKpos : 0 < K) :
    schmittRun l h false (sleepSharpSeq l h D) 1 = true ∧
    (∀ j, j < K → schmittRun l h false (sleepSharpSeq l h D) (1 + j) = true) ∧
    schmittRun l h false (sleepSharpSeq l h D) (1 + K) = false := by
  have hlt : l < h := by
    have h0 : (0 : Int) ≤ ((K - 1 : Nat) : Int) * D := nnMul (nnCast.mpr ⟨K - 1, rfl⟩) (nonneg hD)
    exact ltSub.mpr (ltOfLeLt h0 hKlo)
  have h0val : sleepSharpSeq l h D 0 = h := by
    unfold sleepSharpSeq
    rw [natCast_zero_eq, mz, subZero, itePos (leOfLt hlt)]
  have hEnter : schmittRun l h false (sleepSharpSeq l h D) 1 = true := by
    change schmittStep l h false (sleepSharpSeq l h D 0) = true
    rw [h0val]
    unfold schmittStep
    exact itePos (leSub.mpr (by rw [subSelf]; exact nnCast.mpr ⟨0, rfl⟩))
  have hlip : ∀ j, j + 1 < K → sleepSharpSeq l h D (0 + j) - sleepSharpSeq l h D (0 + j + 1) ≤ D := by
    intro j _
    rw [Nat.zero_add]
    unfold sleepSharpSeq
    have hle1 : h - ((j + 1 : Nat) : Int) * D = (h - (j : Int) * D) - D := by
      rw [natCast_succ_eq, disr, Int.one_mul]
      simp only [-eq_self, Int.sub_eq_add_neg, negSum, aa, al, ac] <;> rfl
    by_cases ha : l ≤ h - (j : Int) * D
    · rw [itePos ha]
      by_cases hb : l ≤ h - ((j + 1 : Nat) : Int) * D
      · rw [itePos hb, hle1]
        have heq : (h - (j : Int) * D) - ((h - (j : Int) * D) - D) = D := subCancel _ _
        rw [heq]
        exact leSub.mpr (by rw [subSelf]; exact nnCast.mpr ⟨0, rfl⟩)
      · rw [iteNeg hb]
        have hblt : h - ((j + 1 : Nat) : Int) * D < l := by
          have hnot0 : ¬ (0 ≤ (h - ((j + 1 : Nat) : Int) * D) - l) := fun h0 => hb (leSub.mpr h0)
          cases hx : (h - ((j + 1 : Nat) : Int) * D) - l with
          | ofNat n => exact False.elim (hnot0 (nnCast.mpr ⟨n, hx⟩))
          | negSucc n =>
            have hneg : l - (h - ((j + 1 : Nat) : Int) * D) = -((h - ((j + 1 : Nat) : Int) * D) - l) :=
              (negSub _ _).symm
            exact ltSub.mpr (by rw [hneg, hx]; exact posCast.mpr ⟨n, rfl⟩)
        rw [hle1] at hblt
        have hsub : (h - (j : Int) * D) - l < D := by
          have heq : D - ((h - (j : Int) * D) - l) = l - ((h - (j : Int) * D) - D) := by
            simp only [-eq_self, Int.sub_eq_add_neg, negSum, Int.neg_neg, aa, al, ac] <;> rfl
          exact ltSub.mpr (by rw [heq]; exact ltSub.mp hblt)
        exact leOfLt hsub
    · rw [iteNeg ha]
      have hnb : ¬ (l ≤ h - ((j + 1 : Nat) : Int) * D) := by
        intro hb
        rw [hle1] at hb
        have hle : h - (j : Int) * D - D ≤ h - (j : Int) * D := by
          have : (h - (j : Int) * D) - ((h - (j : Int) * D) - D) = D := subCancel _ _
          exact leSub.mpr (by rw [this]; exact nonneg hD)
        exact ha (leChain hb hle)
      rw [iteNeg hnb, subSelf]
      exact nonneg hD
  have hstay : ∀ j, j < K → schmittRun l h false (sleepSharpSeq l h D) (1 + j) = true := by
    intro j hj
    have h := schmitt_min_sleep_dwell hD hKlo (t0 := 0) hEnter
      (by rw [h0val]; exact leSub.mpr (by rw [subSelf]; exact nnCast.mpr ⟨0, rfl⟩)) hlip j hj
    rw [Nat.zero_add] at h
    exact h
  have hprevK : schmittRun l h false (sleepSharpSeq l h D) K = true := by
    have hk1 : K = 1 + (K - 1) := by rw [Nat.add_comm 1 (K - 1), nsub_add_cancel hKpos]
    have hltK : K - 1 < K := by
      cases K with
      | zero => exact False.elim (Nat.not_lt_zero 0 hKpos)
      | succ m =>
        have : m + 1 - 1 = m := ncut m 1
        rw [this]; exact Nat.lt_succ_self m
    rw [hk1]
    exact hstay (K - 1) hltK
  have hKval : sleepSharpSeq l h D K ≤ l := by
    unfold sleepSharpSeq
    have hleK : h - (K : Int) * D ≤ l := by
      have heq : l - (h - (K : Int) * D) = (K : Int) * D - (h - l) := by
        simp only [-eq_self, Int.sub_eq_add_neg, negSum, Int.neg_neg, aa, al, ac] <;> rfl
      exact leSub.mpr (by rw [heq]; exact leSub.mp hKhi)
    by_cases hc : l ≤ h - (K : Int) * D
    · rw [itePos hc]; exact hleK
    · rw [iteNeg hc]; exact leSub.mpr (by rw [subSelf]; exact nnCast.mpr ⟨0, rfl⟩)
  refine ⟨hEnter, hstay, ?_⟩
  have hidx : 1 + K = K + 1 := Nat.add_comm 1 K
  rw [hidx]
  change schmittStep l h (schmittRun l h false (sleepSharpSeq l h D) K) (sleepSharpSeq l h D K) = false
  rw [hprevK]
  unfold schmittStep
  exact itePos hKval

/-- Symmetric minimum awake refractory dwell theorem:
    after exiting sleep at `t0` (`seq t0 <= l`), with upward step bound `D > 0`
    and `(K - 1) * D < h - l`, the switch stays awake for all `j < K`. -/
theorem schmitt_min_awake_dwell {l h D : Int} {K t0 : Nat} {st0 : Bool} {seq : Nat → Int}
    (hD : 0 < D) (hK : ((K - 1 : Nat) : Int) * D < h - l)
    (hExit : schmittRun l h st0 seq (t0 + 1) = false)
    (hStart : seq t0 ≤ l)
    (hlip : ∀ j, j + 1 < K → seq (t0 + j + 1) - seq (t0 + j) ≤ D) :
    ∀ j, j < K → schmittRun l h st0 seq (t0 + 1 + j) = false := by
  intro j hj
  induction j with
  | zero => exact hExit
  | succ m ih =>
    have hprev := ih (Nat.lt_trans (Nat.lt_succ_self m) hj)
    have hlip_m : ∀ i, i < m + 1 → seq (t0 + i + 1) - seq (t0 + i) ≤ D :=
      fun i hi => hlip i (Nat.lt_of_le_of_lt hi hj)
    have hup := schmitt_lipschitz_upper seq t0 D (m + 1) hlip_m
    have hm_le : m + 1 ≤ K - 1 := by
      cases K with
      | zero => exact False.elim (Nat.not_lt_zero _ hj)
      | succ k' =>
        have : k' + 1 - 1 = k' := ncut k' 1
        rw [this]; exact Nat.le_of_succ_le_succ hj
    have hm_int : ((m + 1 : Nat) : Int) ≤ ((K - 1 : Nat) : Int) := by
      obtain ⟨r, hr⟩ := Nat.le.dest hm_le
      rw [← hr]
      exact leSub.mpr (nnCast.mpr ⟨r, by
        have hcast : ((m + 1 + r : Nat) : Int) = ((m + 1 : Nat) : Int) + (r : Int) := by
          rw [← dz, ← dz, ← dz, da, Nat.add_zero]
        rw [hcast, ac (((m + 1 : Nat) : Int)) (r : Int), addSub]⟩)
    have hmD : ((m + 1 : Nat) : Int) * D ≤ ((K - 1 : Nat) : Int) * D :=
      leMul hm_int (nonneg hD)
    have hlt_h : seq (t0 + (m + 1)) < h := by
      have h1 : ((m + 1 : Nat) : Int) * D < h - l := ltOfLeLt hmD hK
      have h2 : l + ((m + 1 : Nat) : Int) * D < h := by
        have heq : h - (l + ((m + 1 : Nat) : Int) * D) = (h - l) - ((m + 1 : Nat) : Int) * D := by
          simp only [-eq_self, Int.sub_eq_add_neg, negSum, aa, al, ac] <;> rfl
        exact ltSub.mpr (by rw [heq]; exact ltSub.mp h1)
      have h3 : seq t0 + ((m + 1 : Nat) : Int) * D ≤ l + ((m + 1 : Nat) : Int) * D :=
        leAddRight (((m + 1 : Nat) : Int) * D) hStart
      exact ltOfLeLt (leChain hup h3) h2
    have hnotge : ¬ (h ≤ seq (t0 + (m + 1))) := fun hge => notLeOfLt hlt_h hge
    have hidx : t0 + 1 + (m + 1) = (t0 + 1 + m) + 1 := Nat.add_assoc (t0 + 1) m 1
    have hidx2 : t0 + 1 + m = t0 + (m + 1) := by rw [Nat.add_assoc t0 1 m, Nat.add_comm 1 m]
    rw [hidx]
    change schmittStep l h (schmittRun l h st0 seq (t0 + 1 + m)) (seq (t0 + 1 + m)) = false
    rw [hprev, hidx2]
    unfold schmittStep
    exact iteNeg hnotge

private def oscBool : Nat → Bool
  | 0 => false
  | t + 1 => !(oscBool t)

def oscVal (h : Int) (t : Nat) : Int :=
  match oscBool t with
  | false => h
  | true => h - 1

/-- Single-threshold switch chatters on EVERY single step of the oscillating
    input `h, h-1, h, h-1, ...` (`N` flips in `N` steps). -/
theorem single_threshold_chatters (h : Int) :
    ∀ N : Nat,
    singleRun h false (oscVal h) N = oscBool N ∧
    singleFlips h false (oscVal h) N = N := by
  intro N
  induction N with
  | zero => exact ⟨rfl, rfl⟩
  | succ k ih =>
    have ⟨hrun, hfl⟩ := ih
    have hstep : singleRun h false (oscVal h) (k + 1) = oscBool (k + 1) := by
      change singleStep h (oscVal h k) = !(oscBool k)
      unfold singleStep oscVal
      cases hb : oscBool k with
      | false =>
        exact itePos (leSub.mpr (by rw [subSelf]; exact nnCast.mpr ⟨0, rfl⟩))
      | true =>
        have hnot : ¬ (h ≤ h - 1) := by
          intro hle
          have hlt1 : h - 1 < h := ltSub.mpr (by
            have : h - (h - 1) = 1 := subCancel h 1
            rw [this]; exact posN (Nat.succ_pos 0))
          exact notLeOfLt hlt1 hle
        exact iteNeg hnot
    refine ⟨hstep, ?_⟩
    change singleFlips h false (oscVal h) k +
      flipInc (singleRun h false (oscVal h) k) (singleRun h false (oscVal h) (k + 1)) = k + 1
    rw [hfl, hrun, hstep]
    change k + flipInc (oscBool k) (!(oscBool k)) = k + 1
    cases oscBool k <;> rfl

/-- On the exact same oscillating input, a Schmitt trigger with `l < h - 1`
    latches once on step 0 and NEVER chatters (`1` flip for all `N >= 1`). -/
theorem schmitt_oscillating_single_flip {l h : Int} (hgap : l < h - 1) :
    ∀ N : Nat,
    schmittRun l h false (oscVal h) (N + 1) = true ∧
    schmittFlips l h false (oscVal h) (N + 1) = 1 := by
  intro N
  induction N with
  | zero =>
    have h1 : schmittRun l h false (oscVal h) 1 = true := by
      change schmittStep l h false h = true
      unfold schmittStep
      exact itePos (leSub.mpr (by rw [subSelf]; exact nnCast.mpr ⟨0, rfl⟩))
    refine ⟨h1, ?_⟩
    change 0 + flipInc false (schmittRun l h false (oscVal h) 1) = 1
    rw [h1]; rfl
  | succ k ih =>
    have ⟨hrun, hfl⟩ := ih
    have hgt : l < oscVal h (k + 1) := by
      unfold oscVal
      cases oscBool (k + 1) with
      | false =>
        have hlt1 : h - 1 < h := ltSub.mpr (by
          have : h - (h - 1) = 1 := subCancel h 1
          rw [this]; exact posN (Nat.succ_pos 0))
        exact ltChain hgap hlt1
      | true => exact hgap
    have hnot : ¬ (oscVal h (k + 1) ≤ l) := fun hle => notLeOfLt hgt hle
    have hnext : schmittRun l h false (oscVal h) (k + 2) = true := by
      change schmittStep l h (schmittRun l h false (oscVal h) (k + 1)) (oscVal h (k + 1)) = true
      rw [hrun]
      unfold schmittStep
      exact iteNeg hnot
    refine ⟨hnext, ?_⟩
    change schmittFlips l h false (oscVal h) (k + 1) +
      flipInc (schmittRun l h false (oscVal h) (k + 1))
        (schmittRun l h false (oscVal h) (k + 2)) = 1
    rw [hfl, hrun, hnext]
    rfl

/-- Concrete Schmitt witnesses: `l=3, h=8, D=2` (`K=3`), exact-divisibility
    control `l=2, h=8, D=2` (`K=3`, kills `floor+1` mutants), `8` vs `1` flips
    on the oscillating input, plus sharp sleep ramp and zero-waste trace. -/
theorem schmitt_witnesses :
    ceilDivPos 5 2 = 3 ∧
    ceilDivPos 6 2 = 3 ∧
    schmittTriggers 3 8 false (fun _ => 7) 4 = 0 ∧
    schmittRun 3 8 false (sleepSharpSeq 3 8 2) 3 = true ∧
    schmittRun 3 8 false (sleepSharpSeq 3 8 2) 4 = false ∧
    singleFlips 8 false (oscVal 8) 8 = 8 ∧
    schmittFlips 3 8 false (oscVal 8) 8 = 1 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ### 7b. Cnidarian Bond-Laplacian Foster Leverage & Sensitivity (prior art: arXiv:2611.22070) -/

/-- Weighted edge-space projection matrix `P = K * B * R * B^T` (scaled by `d`
    where `L * R = R * L = d * I_r` and `L = B^T * K * B`). -/
def bondProj {m r : Nat} (k : Vec m) (B : RMat m r) (R : Mat r) : Mat m :=
  rmatMul (rmatMul (diagMat k) B) (rmatMul R (rmatTranspose B))

/-- Cleared bond-Laplacian sensitivity matrix
    `L^c_{ij} = d * delta_{ij} * P_{ii} - P_{ij} * P_{ji}`. -/
def bondSens {m : Nat} (d : Int) (P : Mat m) : Mat m :=
  fun i j => (if i.val = j.val then d * P i i else 0) - P i j * P j i

/-- General Foster conservation theorem:
    for ANY `B : RMat m r`, conductance vector `k`, `L = B^T * K * B`, and
    scaled inverse `L * R = d * I_r`, `tr(P) = d * r` (so `sum_b f_b = r` whenever `d ≠ 0`). -/
theorem bond_foster_trace_general {m r : Nat} (k : Vec m) (B : RMat m r) (R : Mat r) (d : Int)
    (hLR : MatEq (rmatMul (rmatMul (rmatTranspose B) (rmatMul (diagMat k) B)) R)
      (rmatScale d (rmatId r))) :
    rmatTrace (bondProj k B R) = d * (r : Int) := by
  unfold bondProj
  have h1 : rmatTrace (rmatMul (rmatMul (diagMat k) B) (rmatMul R (rmatTranspose B))) =
      rmatTrace (rmatMul (rmatMul (rmatMul (diagMat k) B) R) (rmatTranspose B)) := by
    unfold rmatTrace
    exact vsum_congr (fun i => (rmatMul_assoc (rmatMul (diagMat k) B) R (rmatTranspose B) i i).symm)
  rw [h1, rmatTrace_mul_comm (rmatMul (rmatMul (diagMat k) B) R) (rmatTranspose B)]
  have h2 : rmatTrace (rmatMul (rmatTranspose B) (rmatMul (rmatMul (diagMat k) B) R)) =
      rmatTrace (rmatMul (rmatMul (rmatTranspose B) (rmatMul (diagMat k) B)) R) := by
    unfold rmatTrace
    exact vsum_congr (fun i => (rmatMul_assoc (rmatTranspose B) (rmatMul (diagMat k) B) R i i).symm)
  rw [h2]
  have h3 : rmatTrace (rmatMul (rmatMul (rmatTranspose B) (rmatMul (diagMat k) B)) R) =
      rmatTrace (rmatScale d (rmatId r)) :=
    vsum_congr (fun i => hLR i i)
  rw [h3, rmatTrace_scale_id, mc]

/-- Nonzero inverse scale `d != 0` in `R * (B^T K B) = d * I_r` implies trivial kernel
    `B * v = 0 -> v = 0`, grounding `r` as the full column rank of `B` in `tr(P) = d * r`. -/
theorem bond_incidence_injective {m r : Nat} (k : Vec m) (B : RMat m r) (R : Mat r) {d : Int}
    (hd : d ≠ 0)
    (hRL : MatEq (rmatMul R (rmatMul (rmatTranspose B) (rmatMul (diagMat k) B)))
      (rmatScale d (rmatId r)))
    (v : Vec r) (hBv : ∀ i : Fin m, vsum (fun j => B i j * v j) = 0) :
    ∀ j : Fin r, v j = 0 := by
  have hLv : ∀ a : Fin r,
      vsum (fun b => rmatMul (rmatTranspose B) (rmatMul (diagMat k) B) a b * v b) = 0 := by
    intro a
    calc
      vsum (fun b => rmatMul (rmatTranspose B) (rmatMul (diagMat k) B) a b * v b)
          = vsum (fun b => vsum (fun i => B i a * rmatMul (diagMat k) B i b) * v b) := rfl
      _ = vsum (fun b => vsum (fun i => (B i a * rmatMul (diagMat k) B i b) * v b)) :=
            vsum_congr (fun b => (vsum_scale_right _ (v b)).symm)
      _ = vsum (fun i => vsum (fun b => (B i a * rmatMul (diagMat k) B i b) * v b)) :=
            vsum_exchange _
      _ = vsum (fun i => B i a * vsum (fun b => rmatMul (diagMat k) B i b * v b)) :=
            vsum_congr (fun i => by
              rw [← vsum_scale]
              exact vsum_congr (fun b => ma (B i a) _ (v b)))
      _ = vsum (fun i => B i a * (k i * vsum (fun b => B i b * v b))) :=
            vsum_congr (fun i => by
              apply congrArg (B i a * ·)
              rw [← vsum_scale]
              refine vsum_congr (fun b => ?_)
              have hkb : rmatMul (diagMat k) B i b = k i * B i b := by
                unfold rmatMul diagMat
                calc
                  vsum (fun t => (if i.val = t.val then k i else 0) * B t b)
                      = vsum (fun t => if i.val = t.val then k i * B t b else 0) :=
                        vsum_congr (fun t => by
                          by_cases h : i.val = t.val
                          · rw [itePos h, itePos h]
                          · rw [iteNeg h, iteNeg h, mz])
                  _ = k i * B i b := vsum_single i (fun t => k i * B t b)
              rw [hkb, ma])
      _ = vsum (fun _ => (0 : Int)) :=
            vsum_congr (fun i => by rw [hBv i, Int.mul_zero, Int.mul_zero])
      _ = 0 := vsum_zero m
  intro j
  have hRLv : vsum (fun b => rmatMul R (rmatMul (rmatTranspose B) (rmatMul (diagMat k) B)) j b * v b) = 0 := by
    calc
      vsum (fun b => rmatMul R (rmatMul (rmatTranspose B) (rmatMul (diagMat k) B)) j b * v b)
          = vsum (fun b => vsum (fun a => (R j a * rmatMul (rmatTranspose B) (rmatMul (diagMat k) B) a b) * v b)) :=
            vsum_congr (fun b => (vsum_scale_right _ (v b)).symm)
      _ = vsum (fun a => vsum (fun b => (R j a * rmatMul (rmatTranspose B) (rmatMul (diagMat k) B) a b) * v b)) :=
            vsum_exchange _
      _ = vsum (fun a => R j a * vsum (fun b => rmatMul (rmatTranspose B) (rmatMul (diagMat k) B) a b * v b)) :=
            vsum_congr (fun a => by
              rw [← vsum_scale]
              exact vsum_congr (fun b => ma (R j a) _ (v b)))
      _ = vsum (fun _ => (0 : Int)) :=
            vsum_congr (fun a => by rw [hLv a, Int.mul_zero])
      _ = 0 := vsum_zero r
  have hdv : vsum (fun b => rmatMul R (rmatMul (rmatTranspose B) (rmatMul (diagMat k) B)) j b * v b) = d * v j := by
    calc
      vsum (fun b => rmatMul R (rmatMul (rmatTranspose B) (rmatMul (diagMat k) B)) j b * v b)
          = vsum (fun b => rmatScale d (rmatId r) j b * v b) :=
            vsum_congr (fun b => by rw [hRL j b])
      _ = vsum (fun b => if j.val = b.val then d * v b else 0) :=
            vsum_congr (fun b => by
              unfold rmatScale rmatId
              by_cases h : j.val = b.val
              · rw [itePos h, itePos h, mo]
              · rw [iteNeg h, iteNeg h, Int.mul_zero, mz])
      _ = d * v j := vsum_single j (fun b => d * v b)
  rw [hdv] at hRLv
  exact eqZeroOfMulNeZero hd hRLv

/-- General scaled idempotency of the bond projector: `P^2 = d * P`. -/
theorem bond_projector_idempotent {m r : Nat} (k : Vec m) (B : RMat m r) (R : Mat r) (d : Int)
    (hRL : MatEq (rmatMul R (rmatMul (rmatTranspose B) (rmatMul (diagMat k) B)))
      (rmatScale d (rmatId r))) :
    MatEq (rmatMul (bondProj k B R) (bondProj k B R)) (rmatScale d (bondProj k B R)) := by
  intro i j
  unfold bondProj
  let KB := rmatMul (diagMat k) B
  let RBt := rmatMul R (rmatTranspose B)
  change rmatMul (rmatMul KB RBt) (rmatMul KB RBt) i j = rmatScale d (rmatMul KB RBt) i j
  rw [rmatMul_assoc KB RBt (rmatMul KB RBt) i j]
  have hmid : MatEq (rmatMul RBt (rmatMul KB RBt)) (rmatScale d RBt) := by
    intro p q
    rw [← rmatMul_assoc RBt KB RBt p q]
    have hRL' : MatEq (rmatMul RBt KB) (rmatScale d (rmatId r)) := by
      intro u v
      rw [rmatMul_assoc R (rmatTranspose B) KB u v]
      exact hRL u v
    rw [rmatMul_congr hRL' (fun _ _ => rfl : MatEq RBt RBt) p q]
    rw [rmatMul_scale_left d (rmatId r) RBt p q]
    change d * rmatMul (rmatId r) RBt p q = d * RBt p q
    rw [rmatMul_id_left RBt p q]
  rw [rmatMul_congr (fun _ _ => rfl : MatEq KB KB) hmid i j]
  exact rmatMul_scale_right KB d RBt i j

/-- Exact bond-Laplacian conservation: every row of `bondSens d P` sums to `0`. -/
theorem bond_laplacian_row_sum_zero {m : Nat} (d : Int) (P : Mat m)
    (hidem : MatEq (rmatMul P P) (rmatScale d P)) (i : Fin m) :
    vsum (fun j => bondSens d P i j) = 0 := by
  unfold bondSens
  rw [vsum_sub]
  have h1 : vsum (fun j : Fin m => if i.val = j.val then d * P i i else 0) = d * P i i :=
    vsum_single i (fun _ => d * P i i)
  have h2 : vsum (fun j : Fin m => P i j * P j i) = d * P i i := hidem i i
  rw [h1, h2, subSelf]

/-- Exact symmetry of the cleared bond-Laplacian sensitivity matrix
    (even though `P` itself is generally nonsymmetric!). -/
theorem bond_laplacian_symm {m : Nat} (d : Int) (P : Mat m) :
    Symmetric (bondSens d P) := by
  intro i j
  unfold bondSens
  by_cases hij : i.val = j.val
  · have hEq : i = j := Fin.eq_of_val_eq hij
    cases hEq
    rw [itePos rfl, mc]
  · rw [iteNeg hij, iteNeg (fun hji => hij hji.symm), mc (P i j) (P j i)]

/-- Entrywise representation `P_{ij} = k_i * (B * R * B^T)_{ij}` for `diagMat k`. -/
theorem bondProj_entry {m r : Nat} (k : Vec m) (B : RMat m r) (R : Mat r) (i j : Fin m) :
    bondProj k B R i j = k i * rmatMul B (rmatMul R (rmatTranspose B)) i j := by
  unfold bondProj
  rw [rmatMul_assoc (diagMat k) B (rmatMul R (rmatTranspose B)) i j]
  change vsum (fun t => diagMat k i t * rmatMul B (rmatMul R (rmatTranspose B)) t j) = _
  unfold diagMat
  have hcongr : vsum (fun t : Fin m => (if i.val = t.val then k i else 0) *
      rmatMul B (rmatMul R (rmatTranspose B)) t j) =
      vsum (fun t : Fin m => if i.val = t.val then
        k i * rmatMul B (rmatMul R (rmatTranspose B)) t j else 0) := by
    refine vsum_congr (fun t => ?_)
    by_cases h : i.val = t.val
    · rw [itePos h, itePos h]
    · rw [iteNeg h, iteNeg h, mz]
  rw [hcongr]
  exact vsum_single i (fun t => k i * rmatMul B (rmatMul R (rmatTranspose B)) t j)

/-- Symmetry of `M = B * R * B^T` whenever `R` is symmetric. -/
theorem bond_gram_symm {m r : Nat} (B : RMat m r) {R : Mat r} (hSR : Symmetric R) :
    Symmetric (rmatMul B (rmatMul R (rmatTranspose B))) := by
  intro i j
  change vsum (fun a => B i a * vsum (fun b => R a b * B j b)) =
    vsum (fun b => B j b * vsum (fun a => R b a * B i a))
  have h1 : vsum (fun a => B i a * vsum (fun b => R a b * B j b)) =
      vsum (fun a => vsum (fun b => B i a * (R a b * B j b))) :=
    vsum_congr (fun a => (vsum_scale (B i a) _).symm)
  have h2 : vsum (fun b => B j b * vsum (fun a => R b a * B i a)) =
      vsum (fun b => vsum (fun a => B j b * (R b a * B i a))) :=
    vsum_congr (fun b => (vsum_scale (B j b) _).symm)
  rw [h1, h2, vsum_exchange]
  refine vsum_congr (fun b => vsum_congr (fun a => ?_))
  rw [hSR a b]
  simp only [-eq_self, ma, ml, mc] <;> rfl

/-- Nonnegativity of `P_{ij} * P_{ji}` for nonnegative conductances and symmetric `R`,
    establishing that all off-diagonal entries of `bondSens d P` are `<= 0` (Z-matrix!). -/
theorem bond_pair_prod_nonneg {m r : Nat} {k : Vec m} (hk : ∀ i, 0 ≤ k i)
    (B : RMat m r) {R : Mat r} (hSR : Symmetric R) (i j : Fin m) :
    0 ≤ bondProj k B R i j * bondProj k B R j i := by
  rw [bondProj_entry, bondProj_entry, bond_gram_symm B hSR j i]
  let Mij := rmatMul B (rmatMul R (rmatTranspose B)) i j
  have hre : (k i * Mij) * (k j * Mij) = (k i * k j) * (Mij * Mij) := by
    simp only [-eq_self, ma, ml, mc] <;> rfl
  change 0 ≤ (k i * Mij) * (k j * Mij)
  rw [hre]
  exact nnMul (nnMul (hk i) (hk j)) (sqNN Mij)

theorem bond_laplacian_offdiag_nonpos {m r : Nat} {k : Vec m} (hk : ∀ i, 0 ≤ k i)
    (B : RMat m r) {R : Mat r} (hSR : Symmetric R) (d : Int) {i j : Fin m} (hne : i.val ≠ j.val) :
    bondSens d (bondProj k B R) i j ≤ 0 := by
  unfold bondSens
  rw [iteNeg hne, zeroSub]
  have hnn := bond_pair_prod_nonneg hk B hSR i j
  exact leSub.mpr (by rw [zeroSub, Int.neg_neg]; exact hnn)

/-- Exact Laplacian energy identity:
    `2 * x^T * L^c * x = sum_{i,j} P_{ij} * P_{ji} * (x_i - x_j)^2`,
    proving `bondSens d P` is symmetric PSD for any nonnegative conductances! -/
theorem bond_laplacian_energy_identity {m : Nat} (d : Int) (P : Mat m)
    (hidem : MatEq (rmatMul P P) (rmatScale d P)) (x : Vec m) :
    2 * quadForm (bondSens d P) x =
      vsum (fun i => vsum (fun j => P i j * P j i * ((x i - x j) * (x i - x j)))) := by
  have hRHS : vsum (fun i => vsum (fun j => P i j * P j i * ((x i - x j) * (x i - x j)))) =
      vsum (fun i => vsum (fun j => P i j * P j i * (x i * x i))) -
      2 * vsum (fun i => vsum (fun j => P i j * P j i * (x i * x j))) +
      vsum (fun i => vsum (fun j => P i j * P j i * (x j * x j))) := by
    have hinner : ∀ i : Fin m,
        vsum (fun j => P i j * P j i * ((x i - x j) * (x i - x j))) =
        (vsum (fun j => P i j * P j i * (x i * x i)) -
         2 * vsum (fun j => P i j * P j i * (x i * x j))) +
        vsum (fun j => P i j * P j i * (x j * x j)) := by
      intro i
      rw [vsum_congr (fun j => by
        rw [sq_expand_sub, dist, ds, ml (P i j * P j i) 2 (x i * x j)])]
      rw [vsum_add, vsum_sub, vsum_scale]
    rw [vsum_congr hinner, vsum_add, vsum_sub, vsum_scale]
  have h1 : vsum (fun i => vsum (fun j => P i j * P j i * (x i * x i))) =
      vsum (fun i => d * P i i * (x i * x i)) := by
    refine vsum_congr (fun i => ?_)
    rw [vsum_scale_right (fun j => P i j * P j i) (x i * x i)]
    have hp := hidem i i
    change vsum (fun j => P i j * P j i) = d * P i i at hp
    rw [hp]
  have h3 : vsum (fun i => vsum (fun j => P i j * P j i * (x j * x j))) =
      vsum (fun i => d * P i i * (x i * x i)) := by
    rw [vsum_exchange]
    refine vsum_congr (fun j => ?_)
    rw [vsum_congr (fun i => by rw [mc (P i j) (P j i)])]
    rw [vsum_scale_right (fun i => P j i * P i j) (x j * x j)]
    have hp := hidem j j
    change vsum (fun i => P j i * P i j) = d * P j j at hp
    rw [hp]
  have hQ : quadForm (bondSens d P) x =
      vsum (fun i => d * P i i * (x i * x i)) -
      vsum (fun i => vsum (fun j => P i j * P j i * (x i * x j))) := by
    change vsum (fun i => x i * vsum (fun j => bondSens d P i j * x j)) = _
    have hrow : ∀ i : Fin m,
        x i * vsum (fun j => bondSens d P i j * x j) =
        d * P i i * (x i * x i) - vsum (fun j => P i j * P j i * (x i * x j)) := by
      intro i
      unfold bondSens
      rw [vsum_congr (fun j => sd _ _ (x j)), vsum_sub, ds]
      have hdiag : vsum (fun j : Fin m => (if i.val = j.val then d * P i i else 0) * x j) =
          d * P i i * x i := by
        have hc : vsum (fun j : Fin m => (if i.val = j.val then d * P i i else 0) * x j) =
            vsum (fun j : Fin m => if i.val = j.val then d * P i i * x j else 0) := by
          refine vsum_congr (fun j => ?_)
          by_cases h : i.val = j.val
          · rw [itePos h, itePos h]
          · rw [iteNeg h, iteNeg h, mz]
        rw [hc]
        exact vsum_single i (fun j => d * P i i * x j)
      rw [hdiag, ml (x i) (d * P i i) (x i), ← ma (d * P i i) (x i) (x i)]
      have hoff : x i * vsum (fun j => P i j * P j i * x j) =
          vsum (fun j => P i j * P j i * (x i * x j)) := by
        rw [← vsum_scale]
        exact vsum_congr (fun j => by rw [ml (x i) (P i j * P j i) (x j)])
      rw [hoff]
    rw [vsum_congr hrow, vsum_sub]
  rw [hRHS, h1, h3, hQ, ds, twoMul]
  simp only [-eq_self, Int.sub_eq_add_neg, aa, al, ac] <;> rfl

theorem bond_laplacian_psd {m r : Nat} {k : Vec m} (hk : ∀ i, 0 ≤ k i)
    (B : RMat m r) {R : Mat r} (hSR : Symmetric R) (d : Int)
    (hRL : MatEq (rmatMul R (rmatMul (rmatTranspose B) (rmatMul (diagMat k) B)))
      (rmatScale d (rmatId r))) :
    MatPSD (bondSens d (bondProj k B R)) := by
  intro x
  have h2 := bond_laplacian_energy_identity d (bondProj k B R)
    (bond_projector_idempotent k B R d hRL) x
  have hnn : 0 ≤ 2 * quadForm (bondSens d (bondProj k B R)) x := by
    rw [h2]
    exact vsum_nonneg (fun i => vsum_nonneg (fun j =>
      nnMul (bond_pair_prod_nonneg hk B hSR i j) (sqNN _)))
  cases hq : quadForm (bondSens d (bondProj k B R)) x with
  | ofNat n => exact nnCast.mpr ⟨n, rfl⟩
  | negSucc n =>
    exfalso
    have hneg : 0 < -(2 * Int.negSucc n) := by
      have : -(2 * Int.negSucc n) = 2 * ((n + 1 : Nat) : Int) := by
        have hns : Int.negSucc n = -((n + 1 : Nat) : Int) := rfl
        rw [hns, nm, Int.neg_neg]
      rw [this]
      exact posMul (posN (Nat.succ_pos 1)) (posN (Nat.succ_pos n))
    rw [hq] at hnn
    have hle0 : -(2 * Int.negSucc n) ≤ 0 :=
      leSub.mpr (by rw [zeroSub, Int.neg_neg]; exact hnn)
    exact notPos hle0 hneg

/-! ### Section 4b Concrete Diamond Graph (4 Nodes, 5 Edges) & Bridge Witnesses -/

def diamondK : Vec 5 := fun i =>
  match i.val with | 0 => 2 | 1 => 3 | 2 => 1 | 3 => 2 | _ => 4

def diamondB : RMat 5 3 := fun i j =>
  match i.val, j.val with
  | 0, 0 => 1  | 0, 1 => -1 | 0, 2 => 0
  | 1, 0 => 0  | 1, 1 => 1  | 1, 2 => -1
  | 2, 0 => 0  | 2, 1 => 0  | 2, 2 => 1
  | 3, 0 => -1 | 3, 1 => 0  | 3, 2 => 0
  | 4, 0 => 1  | 4, 1 => 0  | _, _ => -1

def diamondR : Mat 3 := fun i j =>
  match i.val, j.val with
  | 0, 0 => 31 | 0, 1 => 28 | 0, 2 => 26
  | 1, 0 => 28 | 1, 1 => 48 | 1, 2 => 32
  | 2, 0 => 26 | 2, 1 => 32 | _, _ => 36

def diamondL : Mat 3 := rmatMul (rmatTranspose diamondB) (rmatMul (diagMat diamondK) diamondB)
def diamondP : Mat 5 := bondProj diamondK diamondB diamondR
def diamondSens : Mat 5 := bondSens 88 diamondP

/-- Concrete 4-node 5-edge diamond graph witness (`d = 88`):
    `L*R = R*L = 88 I_3`, Foster trace `46+60+36+62+60 = 264 = 88*3`,
    nonsymmetry `P_{01} = -28 != -42 = P_{10}`, `P^2 = 88 P`, and exact row-0
    sensitivity `(1932, -1176, -72, -36, -648)` summing to `0`. -/
theorem bond_diamond_witness :
    MatEq (rmatMul diamondL diamondR) (rmatScale 88 (rmatId 3)) ∧
    MatEq (rmatMul diamondR diamondL) (rmatScale 88 (rmatId 3)) ∧
    rmatTrace diamondP = 264 ∧
    diamondP ⟨0, Nat.succ_pos 4⟩ ⟨0, Nat.succ_pos 4⟩ = 46 ∧
    diamondP ⟨1, Nat.le.intro (k := 3) rfl⟩ ⟨1, Nat.le.intro (k := 3) rfl⟩ = 60 ∧
    diamondP ⟨2, Nat.le.intro (k := 2) rfl⟩ ⟨2, Nat.le.intro (k := 2) rfl⟩ = 36 ∧
    diamondP ⟨3, Nat.le.intro (k := 1) rfl⟩ ⟨3, Nat.le.intro (k := 1) rfl⟩ = 62 ∧
    diamondP ⟨4, Nat.le.intro (k := 0) rfl⟩ ⟨4, Nat.le.intro (k := 0) rfl⟩ = 60 ∧
    diamondP ⟨0, Nat.succ_pos 4⟩ ⟨1, Nat.le.intro (k := 3) rfl⟩ = -28 ∧
    diamondP ⟨1, Nat.le.intro (k := 3) rfl⟩ ⟨0, Nat.succ_pos 4⟩ = -42 ∧
    diamondSens ⟨0, Nat.succ_pos 4⟩ ⟨0, Nat.succ_pos 4⟩ = 1932 ∧
    diamondSens ⟨0, Nat.succ_pos 4⟩ ⟨1, Nat.le.intro (k := 3) rfl⟩ = -1176 ∧
    diamondSens ⟨0, Nat.succ_pos 4⟩ ⟨2, Nat.le.intro (k := 2) rfl⟩ = -72 ∧
    diamondSens ⟨0, Nat.succ_pos 4⟩ ⟨3, Nat.le.intro (k := 1) rfl⟩ = -36 ∧
    diamondSens ⟨0, Nat.succ_pos 4⟩ ⟨4, Nat.le.intro (k := 0) rfl⟩ = -648 ∧
    vsum (fun j => diamondSens ⟨0, Nat.succ_pos 4⟩ j) = 0 := by
  refine ⟨?_, ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · exact fin3_all (fin3_all rfl rfl rfl) (fin3_all rfl rfl rfl) (fin3_all rfl rfl rfl)
  · exact fin3_all (fin3_all rfl rfl rfl) (fin3_all rfl rfl rfl) (fin3_all rfl rfl rfl)

def bridgeK : Vec 1 := fun _ => 5
def bridgeB : RMat 1 1 := fun _ _ => 1
def bridgeR : Mat 1 := fun _ _ => 1
def bridgeP : Mat 1 := bondProj bridgeK bridgeB bridgeR

/-- Concrete bridge-edge witness (`k = 5, d = 5`): Foster leverage `f = 5/5 = 1`,
    zero sensitivity `L^c = 0` (rigid cut-edge). -/
theorem bond_bridge_witness :
    rmatTrace bridgeP = 5 ∧
    bridgeP ⟨0, Nat.succ_pos 0⟩ ⟨0, Nat.succ_pos 0⟩ = 5 ∧
    bondSens 5 bridgeP ⟨0, Nat.succ_pos 0⟩ ⟨0, Nat.succ_pos 0⟩ = 0 :=
  ⟨rfl, rfl, rfl⟩

/-! ## Section 5: Torpor Anti-Example (Active-Replay Necessity Barrier) -/

/-- Regime A (Passive Freeze, `gamma = 1`, i.e. `g_n = g_d`):
    `W` itself satisfies the WT normal equation. -/
theorem torpor_passive_normal_self {m n : Nat} (H : Mat n) (W : RMat m n)
    (a_n a_d g_d : Int) :
    WtNormalEq H W W a_n a_d g_d g_d := by
  intro i j
  rw [rmatMul_scale_left g_d W (rmatAdd (rmatScale a_d H) (rmatScale a_n (rmatId n))) i j]
  rw [← rmatMul_scale_right W g_d (rmatAdd (rmatScale a_d H) (rmatScale a_n (rmatId n))) i j]
  refine rmatMul_congr (fun _ _ => rfl : MatEq W W) (fun r c => ?_) i j
  change g_d * (a_d * H r c + a_n * rmatId n r c) =
    (a_d * g_d) * H r c + (a_n * g_d) * rmatId n r c
  rw [dist, ← ma g_d a_d (H r c), mc g_d a_d, ← ma g_d a_n (rmatId n r c), mc g_d a_n]

/-- Regime A uniqueness: under `gamma = 1`, ANY WT minimizer equals `W` pointwise. -/
theorem torpor_passive_unique_fixed {m n : Nat} {H : Mat n} (hS : Symmetric H)
    (hPSD : MatPSD H) (W Wstar : RMat m n) {a_n a_d g_d : Int}
    (han : 0 < a_n) (had : 0 < a_d) (hgd : 0 < g_d)
    (hN : WtNormalEq H W Wstar a_n a_d g_d g_d) :
    MatEq Wstar W :=
  wt_minimizer_unique hS hPSD W Wstar W han had hgd hN (torpor_passive_normal_self H W a_n a_d g_d)

/-- Regime A zero clearance: passive freeze leaves weight difference `0` and
    leaves any passive-freeze output `uPass` on untagged drift `u` strictly invariant (`0` drop). -/
theorem torpor_passive_zero_clearance {m n : Nat} {H : Mat n} (hS : Symmetric H)
    (hPSD : MatPSD H) (W Wstar : RMat m n) (u uPass : Vec n) {a_n a_d g_d : Int}
    (han : 0 < a_n) (had : 0 < a_d) (hgd : 0 < g_d)
    (hN : WtNormalEq H W Wstar a_n a_d g_d g_d)
    (hNu : WtNormalEq H (fun (_ : Fin 1) => u) (fun (_ : Fin 1) => uPass) a_n a_d g_d g_d) :
    frobSq (rmatSub Wstar W) = 0 ∧ normSq u - normSq uPass = 0 := by
  have hEq := torpor_passive_unique_fixed hS hPSD W Wstar han had hgd hN
  have hEqU := torpor_passive_unique_fixed hS hPSD (fun (_ : Fin 1) => u) (fun (_ : Fin 1) => uPass)
    han had hgd hNu
  refine ⟨?_, ?_⟩
  · unfold frobSq frobInner dot
    refine (vsum_congr (fun i => ?_)).trans (vsum_zero m)
    refine (vsum_congr (fun j => ?_)).trans (vsum_zero n)
    change (Wstar i j - W i j) * (Wstar i j - W i j) = 0
    rw [hEq i j, subSelf, mz]
  · have hnormEq : normSq uPass = normSq u := by
      unfold normSq dot
      refine vsum_congr (fun j => ?_)
      have hj : uPass j = u j := hEqU ⟨0, Nat.succ_pos 0⟩ j
      rw [hj]
    rw [hnormEq, subSelf]

/-- Iterated operator application. -/
def iterMat {m n : Nat} (step : RMat m n → RMat m n) : Nat → RMat m n → RMat m n
  | 0, W => W
  | k + 1, W => step (iterMat step k W)

/-- Iterated passive freeze invariance: repeating a fixed-point freeze `k` times
    still leaves `W_k = W_0` with zero clearance. -/
theorem torpor_passive_iterated_invariant {m n : Nat} (step : RMat m n → RMat m n)
    (hfix : ∀ W, MatEq (step W) W) (W0 : RMat m n) :
    ∀ k : Nat, MatEq (iterMat step k W0) W0 := by
  intro k
  induction k with
  | zero => intro i j; rfl
  | succ r ih =>
    intro i j
    change step (iterMat step r W0) i j = W0 i j
    rw [hfix (iterMat step r W0) i j, ih i j]

/-- Regime B (Unprobed Blind Shrinkage, `H_probe = 0`):
    the WT operator collapses to uniform downscaling `g_d * W_* = g_n * W`. -/
theorem torpor_blind_uniform_collapse {m n : Nat} (W Wstar : RMat m n)
    {a_n a_d g_n g_d : Int} (han : 0 < a_n)
    (hN : WtNormalEq (rmatZero n n) W Wstar a_n a_d g_n g_d) :
    MatEq (rmatScale g_d Wstar) (rmatScale g_n W) := by
  have hLmat : MatEq (rmatAdd (rmatScale a_d (rmatZero n n)) (rmatScale a_n (rmatId n)))
      (rmatScale a_n (rmatId n)) := by
    intro r c
    change a_d * 0 + a_n * rmatId n r c = a_n * rmatId n r c
    rw [Int.mul_zero, za]
  have hRmat : MatEq (rmatAdd (rmatScale (a_d * g_d) (rmatZero n n)) (rmatScale (a_n * g_n) (rmatId n)))
      (rmatScale (a_n * g_n) (rmatId n)) := by
    intro r c
    change (a_d * g_d) * 0 + (a_n * g_n) * rmatId n r c = (a_n * g_n) * rmatId n r c
    rw [Int.mul_zero, za]
  intro i j
  have h := hN i j
  rw [rmatMul_congr (fun _ _ => rfl : MatEq (rmatScale g_d Wstar) (rmatScale g_d Wstar)) hLmat i j] at h
  rw [rmatMul_congr (fun _ _ => rfl : MatEq W W) hRmat i j] at h
  rw [rmatMul_scale_right (rmatScale g_d Wstar) a_n (rmatId n) i j] at h
  rw [rmatMul_scale_right W (a_n * g_n) (rmatId n) i j] at h
  change a_n * rmatMul (rmatScale g_d Wstar) (rmatId n) i j =
    (a_n * g_n) * rmatMul W (rmatId n) i j at h
  rw [rmatMul_id_right (rmatScale g_d Wstar) i j, rmatMul_id_right W i j] at h
  have h1 : a_n * (g_d * Wstar i j - g_n * W i j) = 0 := by
    rw [ds, ← ma a_n g_n (W i j)]
    change a_n * rmatScale g_d Wstar i j - (a_n * g_n) * W i j = 0
    rw [h, subSelf]
  exact eqOfSubZero (eqZeroOfMulPos han h1)

/-- Regime B exact vector waking penalty:
    for `g_d * t' = g_n * t`, `g_d^2 * (t' - t)^T H_true (t' - t) = (g_d - g_n)^2 * t^T H_true t`. -/
theorem torpor_blind_vector_penalty {n : Nat} (Htrue : Mat n) (t t' : Vec n)
    (g_n g_d : Int) (hblind : ∀ i, g_d * t' i = g_n * t i) :
    g_d * g_d * quadForm Htrue (vecSub t' t) =
      (g_d - g_n) * (g_d - g_n) * quadForm Htrue t := by
  have hdiff : ∀ i, g_d * vecSub t' t i = (g_n - g_d) * t i := by
    intro i
    change g_d * (t' i - t i) = (g_n - g_d) * t i
    rw [ds, hblind i, sd]
  have hQ : g_d * g_d * quadForm Htrue (vecSub t' t) =
      quadForm Htrue (vecScale g_d (vecSub t' t)) := by
    change g_d * g_d * vsum (fun i => vecSub t' t i * vsum (fun j => Htrue i j * vecSub t' t j)) =
      vsum (fun i => (g_d * vecSub t' t i) * vsum (fun j => Htrue i j * (g_d * vecSub t' t j)))
    rw [← vsum_scale]
    refine vsum_congr (fun i => ?_)
    have hinner : g_d * vsum (fun j => Htrue i j * vecSub t' t j) =
        vsum (fun j => Htrue i j * (g_d * vecSub t' t j)) := by
      rw [← vsum_scale]
      exact vsum_congr (fun j => ml g_d (Htrue i j) (vecSub t' t j))
    rw [← hinner]
    simp only [-eq_self, ma, ml, mc] <;> rfl
  have hQ2 : quadForm Htrue (vecScale g_d (vecSub t' t)) =
      (g_n - g_d) * (g_n - g_d) * quadForm Htrue t := by
    change vsum (fun i => (g_d * vecSub t' t i) * vsum (fun j => Htrue i j * (g_d * vecSub t' t j))) =
      (g_n - g_d) * (g_n - g_d) * vsum (fun i => t i * vsum (fun j => Htrue i j * t j))
    rw [← vsum_scale]
    refine vsum_congr (fun i => ?_)
    rw [hdiff i]
    have hinner : vsum (fun j => Htrue i j * (g_d * vecSub t' t j)) =
        (g_n - g_d) * vsum (fun j => Htrue i j * t j) := by
      rw [← vsum_scale]
      exact vsum_congr (fun j => by rw [hdiff j]; simp only [-eq_self, ma, ml, mc] <;> rfl)
    rw [hinner]
    simp only [-eq_self, ma, ml, mc] <;> rfl
  have hsq : (g_n - g_d) * (g_n - g_d) = (g_d - g_n) * (g_d - g_n) := by
    rw [← negSub g_d g_n, nnm]
  rw [hQ, hQ2, hsq]

/-- Regime B strict vector waking damage: blind shrinkage strictly damages
    every mode with positive true waking curvature (`t^T H_true t > 0`). -/
theorem torpor_blind_vector_penalty_pos {n : Nat} (Htrue : Mat n) (t t' : Vec n)
    {g_n g_d : Int} (hgd : 0 < g_d) (hshrink : g_n < g_d)
    (hblind : ∀ i, g_d * t' i = g_n * t i) (hEt : 0 < quadForm Htrue t) :
    0 < quadForm Htrue (vecSub t' t) := by
  have hpen := torpor_blind_vector_penalty Htrue t t' g_n g_d hblind
  have hpos : 0 < g_d * g_d * quadForm Htrue (vecSub t' t) := by
    rw [hpen]
    exact posMul (sqPos (subNeZero (neOfLt hshrink).symm)) hEt
  exact reflectPos (posMul hgd hgd) hpos

/-- Regime B exact matrix waking penalty across all rows of `W`. -/
theorem torpor_blind_matrix_penalty {m n : Nat} (Htrue : Mat n) (W Wstar : RMat m n)
    (g_n g_d : Int) (hblind : MatEq (rmatScale g_d Wstar) (rmatScale g_n W)) :
    g_d * g_d * matTraceQuad Htrue (rmatSub Wstar W) =
      (g_d - g_n) * (g_d - g_n) * matTraceQuad Htrue W := by
  unfold matTraceQuad
  rw [← vsum_scale, ← vsum_scale]
  refine vsum_congr (fun i => ?_)
  exact torpor_blind_vector_penalty Htrue (W i) (Wstar i) g_n g_d (fun j => hblind i j)

theorem torpor_blind_matrix_penalty_pos {m n : Nat} (Htrue : Mat n) (W Wstar : RMat m n)
    {g_n g_d : Int} (hgd : 0 < g_d) (hshrink : g_n < g_d)
    (hblind : MatEq (rmatScale g_d Wstar) (rmatScale g_n W))
    (hEW : 0 < matTraceQuad Htrue W) :
    0 < matTraceQuad Htrue (rmatSub Wstar W) := by
  have hpen := torpor_blind_matrix_penalty Htrue W Wstar g_n g_d hblind
  have hpos : 0 < g_d * g_d * matTraceQuad Htrue (rmatSub Wstar W) := by
    rw [hpen]
    exact posMul (sqPos (subNeZero (neOfLt hshrink).symm)) hEW
  exact reflectPos (posMul hgd hgd) hpos

/-- Regime C (Active Covariance Projection, `H = H_true`):
    on any nullspace drift vector `H * u = 0`, `g_d * u' = g_n * u` gives exact
    cleared energy drop `g_d^2 * (||u||^2 - ||u'||^2) = (g_d^2 - g_n^2) * ||u||^2`. -/
theorem torpor_active_nullspace_drop {n : Nat} (u u' : Vec n) (g_n g_d : Int)
    (hnull : ∀ i, g_d * u' i = g_n * u i) :
    g_d * g_d * normSq u - g_d * g_d * normSq u' =
      (g_d * g_d - g_n * g_n) * normSq u := by
  have hnorm' : g_d * g_d * normSq u' = g_n * g_n * normSq u := by
    unfold normSq dot
    rw [← vsum_scale, ← vsum_scale]
    refine vsum_congr (fun i => ?_)
    have hL : g_d * g_d * (u' i * u' i) = (g_d * u' i) * (g_d * u' i) := by
      simp only [-eq_self, ma, ml, mc] <;> rfl
    have hR : g_n * g_n * (u i * u i) = (g_n * u i) * (g_n * u i) := by
      simp only [-eq_self, ma, ml, mc] <;> rfl
    rw [hL, hR, hnull i]
  rw [hnorm', sd]

theorem torpor_active_nullspace_drop_pos {n : Nat} (u u' : Vec n) {g_n g_d : Int}
    (hgn : 0 ≤ g_n) (hshrink : g_n < g_d) (hnull : ∀ i, g_d * u' i = g_n * u i)
    (hu : ∃ i, u i ≠ 0) :
    0 < g_d * g_d * normSq u - g_d * g_d * normSq u' := by
  rw [torpor_active_nullspace_drop u u' g_n g_d hnull]
  have hfac : g_d * g_d - g_n * g_n = (g_d - g_n) * (g_d + g_n) := by
    rw [sd, dist, dist, mc g_n g_d, ac (g_d * g_d), subBoth]
  rw [hfac]
  have hdiff : 0 < g_d - g_n := ltSub.mp hshrink
  have hgd : 0 < g_d := ltOfLeLt hgn hshrink
  have hsum : 0 < g_d + g_n := posAddNN hgd hgn
  exact posMul (posMul hdiff hsum) (normSq_pos hu)

/-- Regime C vs Regime B exact waking distortion gap on any positive eigenmode `lam`:
    blind minus active distortion (cleared by `g_d^2 * (a_d * lam + a_n)^2`) equals
    `(g_d - g_n)^2 * a_d * lam^2 * (a_d * lam + 2 * a_n)`. -/
theorem torpor_active_beats_blind_mode (lam a_n a_d g_n g_d : Int) :
    (g_d - g_n) * (g_d - g_n) * lam * ((a_d * lam + a_n) * (a_d * lam + a_n)) -
      (g_d - g_n) * (g_d - g_n) * lam * (a_n * a_n) =
    (g_d - g_n) * (g_d - g_n) * a_d * (lam * lam) * (a_d * lam + 2 * a_n) := by
  rw [← ds ((g_d - g_n) * (g_d - g_n) * lam)]
  have hsq : (a_d * lam + a_n) * (a_d * lam + a_n) - a_n * a_n =
      a_d * lam * (a_d * lam + 2 * a_n) := by
    rw [sq_expand_add, addSub, dist (a_d * lam) (a_d * lam) (2 * a_n)]
    have h2 : a_d * lam * (2 * a_n) = 2 * (a_d * lam * a_n) := by
      simp only [-eq_self, ma, ml, mc] <;> rfl
    rw [h2]
  rw [hsq]
  simp only [-eq_self, ma, ml, mc] <;> rfl

theorem torpor_active_beats_blind_mode_pos {lam a_n a_d g_n g_d : Int}
    (hlam : 0 < lam) (han : 0 < a_n) (had : 0 < a_d) (hshrink : g_n < g_d) :
    (g_d - g_n) * (g_d - g_n) * lam * (a_n * a_n) <
      (g_d - g_n) * (g_d - g_n) * lam * ((a_d * lam + a_n) * (a_d * lam + a_n)) := by
  have h1 := sqPos (subNeZero (neOfLt hshrink).symm)
  have h2 := posAdd (posMul had hlam) (posMul (posN (Nat.succ_pos 1)) han)
  exact ltSub.mpr (by
    rw [torpor_active_beats_blind_mode]
    exact posMul (posMul (posMul h1 had) (posMul hlam hlam)) h2)

/-- Injectivity of right-multiplication by `a_d * H + a_n * I` for symmetric PSD `H`
    and `a_d, a_n > 0` (immediate corollary of `wt_minimizer_unique`). -/
theorem wt_lhs_injective {m n : Nat} {H : Mat n} (hS : Symmetric H) (hPSD : MatPSD H)
    (X Y : RMat m n) {a_n a_d : Int} (han : 0 < a_n) (had : 0 < a_d)
    (hEq : MatEq
      (rmatMul X (rmatAdd (rmatScale a_d H) (rmatScale a_n (rmatId n))))
      (rmatMul Y (rmatAdd (rmatScale a_d H) (rmatScale a_n (rmatId n))))) :
    MatEq X Y := by
  let A := rmatAdd (rmatScale a_d H) (rmatScale a_n (rmatId n))
  let D := rmatSub X Y
  have hD : WtNormalEq H (rmatZero m n) D a_n a_d 0 1 := by
    intro i j
    have hscale : MatEq (rmatScale 1 D) D := fun r c => Int.one_mul (D r c)
    rw [rmatMul_congr hscale (fun _ _ => rfl : MatEq A A) i j]
    rw [rmatMul_sub_left X Y A i j]
    change rmatMul X A i j - rmatMul Y A i j =
      rmatMul (rmatZero m n) (rmatAdd (rmatScale (a_d * 1) H) (rmatScale (a_n * 0) (rmatId n))) i j
    rw [hEq i j, subSelf]
    unfold rmatMul rmatZero
    exact (vsum_congr (fun _ => mz _)).trans (vsum_zero n) |>.symm
  have hZ : WtNormalEq H (rmatZero m n) (rmatZero m n) a_n a_d 0 1 := by
    intro i j
    unfold rmatMul rmatScale rmatZero
    have hL : vsum (fun t => (1 * 0) * A t j) = 0 :=
      (vsum_congr (fun t => by rw [Int.mul_zero, mz])).trans (vsum_zero n)
    have hR : vsum (fun t => 0 * (rmatAdd (rmatScale (a_d * 1) H) (rmatScale (a_n * 0) (rmatId n))) t j) = 0 :=
      (vsum_congr (fun t => mz _)).trans (vsum_zero n)
    exact hL.trans hR.symm
  have hDZ := wt_minimizer_unique hS hPSD (rmatZero m n) D (rmatZero m n)
    han had (posN (Nat.succ_pos 0)) hD hZ
  intro i j
  exact eqOfSubZero (hDZ i j)

/-- Helper: right-multiplying a 1-row matrix by symmetric `H` equals `matVec H`. -/
private theorem row_mul_symm {n : Nat} {H : Mat n} (hS : Symmetric H) (v : Vec n) (j : Fin n) :
    rmatMul (fun (_ : Fin 1) => v) H ⟨0, Nat.succ_pos 0⟩ j = matVec H v j := by
  unfold rmatMul matVec dot
  exact vsum_congr (fun t => by rw [hS t j, mc])

/-- Active WT nullspace projection derived from the WT normal equation:
    if `Htrue * u = 0` and `uAct` solves the active WT normal equation for `u`,
    then necessarily `g_d * uAct = g_n * u`. -/
theorem torpor_active_nullspace_from_normal {n : Nat} {Htrue : Mat n}
    (hS : Symmetric Htrue) (hPSD : MatPSD Htrue) (u uAct : Vec n)
    {a_n a_d g_n g_d : Int} (han : 0 < a_n) (had : 0 < a_d)
    (hNull : ∀ i, matVec Htrue u i = 0)
    (hAct : WtNormalEq Htrue (fun (_ : Fin 1) => u) (fun (_ : Fin 1) => uAct) a_n a_d g_n g_d) :
    ∀ i, g_d * uAct i = g_n * u i := by
  let U : RMat 1 n := fun _ => u
  let Uact : RMat 1 n := fun _ => uAct
  have hEq : MatEq
      (rmatMul (rmatScale g_d Uact) (rmatAdd (rmatScale a_d Htrue) (rmatScale a_n (rmatId n))))
      (rmatMul (rmatScale g_n U) (rmatAdd (rmatScale a_d Htrue) (rmatScale a_n (rmatId n)))) := by
    intro i j
    have hi : i = ⟨0, Nat.succ_pos 0⟩ := by
      cases i with | mk v hv =>
        cases v with
        | zero => rfl
        | succ k => exact False.elim (Nat.not_lt_zero k (Nat.lt_of_succ_lt_succ hv))
    subst hi
    rw [hAct ⟨0, Nat.succ_pos 0⟩ j]
    rw [rmatMul_add_right U _ _ ⟨0, Nat.succ_pos 0⟩ j]
    rw [rmatMul_add_right (rmatScale g_n U) _ _ ⟨0, Nat.succ_pos 0⟩ j]
    change rmatMul U (rmatScale (a_d * g_d) Htrue) ⟨0, Nat.succ_pos 0⟩ j +
        rmatMul U (rmatScale (a_n * g_n) (rmatId n)) ⟨0, Nat.succ_pos 0⟩ j =
      rmatMul (rmatScale g_n U) (rmatScale a_d Htrue) ⟨0, Nat.succ_pos 0⟩ j +
        rmatMul (rmatScale g_n U) (rmatScale a_n (rmatId n)) ⟨0, Nat.succ_pos 0⟩ j
    rw [rmatMul_scale_right U (a_d * g_d) Htrue ⟨0, Nat.succ_pos 0⟩ j]
    rw [rmatMul_scale_right U (a_n * g_n) (rmatId n) ⟨0, Nat.succ_pos 0⟩ j]
    rw [rmatMul_scale_left g_n U (rmatScale a_d Htrue) ⟨0, Nat.succ_pos 0⟩ j]
    rw [rmatMul_scale_left g_n U (rmatScale a_n (rmatId n)) ⟨0, Nat.succ_pos 0⟩ j]
    change (a_d * g_d) * rmatMul U Htrue ⟨0, Nat.succ_pos 0⟩ j +
        (a_n * g_n) * rmatMul U (rmatId n) ⟨0, Nat.succ_pos 0⟩ j =
      g_n * rmatMul U (rmatScale a_d Htrue) ⟨0, Nat.succ_pos 0⟩ j +
        g_n * rmatMul U (rmatScale a_n (rmatId n)) ⟨0, Nat.succ_pos 0⟩ j
    rw [rmatMul_scale_right U a_d Htrue ⟨0, Nat.succ_pos 0⟩ j]
    rw [rmatMul_scale_right U a_n (rmatId n) ⟨0, Nat.succ_pos 0⟩ j]
    change (a_d * g_d) * rmatMul U Htrue ⟨0, Nat.succ_pos 0⟩ j +
        (a_n * g_n) * rmatMul U (rmatId n) ⟨0, Nat.succ_pos 0⟩ j =
      g_n * (a_d * rmatMul U Htrue ⟨0, Nat.succ_pos 0⟩ j) +
        g_n * (a_n * rmatMul U (rmatId n) ⟨0, Nat.succ_pos 0⟩ j)
    rw [row_mul_symm hS u j, hNull j, Int.mul_zero, Int.mul_zero, Int.mul_zero, za, za]
    rw [rmatMul_id_right U ⟨0, Nat.succ_pos 0⟩ j]
    simp only [-eq_self, ma, ml, mc] <;> rfl
  have hMat := wt_lhs_injective hS hPSD (rmatScale g_d Uact) (rmatScale g_n U) han had hEq
  intro j
  exact hMat ⟨0, Nat.succ_pos 0⟩ j

/-- Active WT eigenmode transfer derived from the WT normal equation:
    if `Htrue * t = lam * t` and `tAct` solves the active WT normal equation for `t`,
    then necessarily `g_d * (a_d * lam + a_n) * tAct = (a_d * g_d * lam + a_n * g_n) * t`. -/
theorem torpor_active_eigenmode_from_normal {n : Nat} {Htrue : Mat n}
    (hS : Symmetric Htrue) (hPSD : MatPSD Htrue) (t tAct : Vec n)
    {lam a_n a_d g_n g_d : Int} (han : 0 < a_n) (had : 0 < a_d)
    (hEig : ∀ i, matVec Htrue t i = lam * t i)
    (hAct : WtNormalEq Htrue (fun (_ : Fin 1) => t) (fun (_ : Fin 1) => tAct) a_n a_d g_n g_d) :
    ∀ i, g_d * (a_d * lam + a_n) * tAct i = (a_d * g_d * lam + a_n * g_n) * t i := by
  let T : RMat 1 n := fun _ => t
  let Tact : RMat 1 n := fun _ => tAct
  let cL : Int := a_d * lam + a_n
  let cR : Int := a_d * g_d * lam + a_n * g_n
  let A : Mat n := rmatAdd (rmatScale a_d Htrue) (rmatScale a_n (rmatId n))
  have hEq : MatEq
      (rmatMul (rmatScale (g_d * cL) Tact) A)
      (rmatMul (rmatScale cR T) A) := by
    intro i j
    have hi : i = ⟨0, Nat.succ_pos 0⟩ := by
      cases i with | mk v hv =>
        cases v with
        | zero => rfl
        | succ k => exact False.elim (Nat.not_lt_zero k (Nat.lt_of_succ_lt_succ hv))
    subst hi
    have hLscale : MatEq (rmatScale (g_d * cL) Tact) (rmatScale cL (rmatScale g_d Tact)) := by
      intro r c; unfold rmatScale; simp only [-eq_self, ma, ml, mc] <;> rfl
    rw [rmatMul_congr hLscale (fun _ _ => rfl : MatEq A A) ⟨0, Nat.succ_pos 0⟩ j]
    rw [rmatMul_scale_left cL (rmatScale g_d Tact) A ⟨0, Nat.succ_pos 0⟩ j]
    change cL * rmatMul (rmatScale g_d Tact) A ⟨0, Nat.succ_pos 0⟩ j =
      rmatMul (rmatScale cR T) A ⟨0, Nat.succ_pos 0⟩ j
    rw [hAct ⟨0, Nat.succ_pos 0⟩ j]
    rw [rmatMul_add_right T _ _ ⟨0, Nat.succ_pos 0⟩ j]
    rw [rmatMul_scale_left cR T A ⟨0, Nat.succ_pos 0⟩ j]
    change cL * (rmatMul T (rmatScale (a_d * g_d) Htrue) ⟨0, Nat.succ_pos 0⟩ j +
        rmatMul T (rmatScale (a_n * g_n) (rmatId n)) ⟨0, Nat.succ_pos 0⟩ j) =
      cR * rmatMul T (rmatAdd (rmatScale a_d Htrue) (rmatScale a_n (rmatId n))) ⟨0, Nat.succ_pos 0⟩ j
    rw [rmatMul_add_right T _ _ ⟨0, Nat.succ_pos 0⟩ j]
    change cL * (rmatMul T (rmatScale (a_d * g_d) Htrue) ⟨0, Nat.succ_pos 0⟩ j +
        rmatMul T (rmatScale (a_n * g_n) (rmatId n)) ⟨0, Nat.succ_pos 0⟩ j) =
      cR * (rmatMul T (rmatScale a_d Htrue) ⟨0, Nat.succ_pos 0⟩ j +
        rmatMul T (rmatScale a_n (rmatId n)) ⟨0, Nat.succ_pos 0⟩ j)
    rw [rmatMul_scale_right T (a_d * g_d) Htrue ⟨0, Nat.succ_pos 0⟩ j]
    rw [rmatMul_scale_right T (a_n * g_n) (rmatId n) ⟨0, Nat.succ_pos 0⟩ j]
    rw [rmatMul_scale_right T a_d Htrue ⟨0, Nat.succ_pos 0⟩ j]
    rw [rmatMul_scale_right T a_n (rmatId n) ⟨0, Nat.succ_pos 0⟩ j]
    change cL * ((a_d * g_d) * rmatMul T Htrue ⟨0, Nat.succ_pos 0⟩ j +
        (a_n * g_n) * rmatMul T (rmatId n) ⟨0, Nat.succ_pos 0⟩ j) =
      cR * (a_d * rmatMul T Htrue ⟨0, Nat.succ_pos 0⟩ j +
        a_n * rmatMul T (rmatId n) ⟨0, Nat.succ_pos 0⟩ j)
    rw [row_mul_symm hS t j, hEig j, rmatMul_id_right T ⟨0, Nat.succ_pos 0⟩ j]
    change cL * ((a_d * g_d) * (lam * t j) + (a_n * g_n) * t j) =
      cR * (a_d * (lam * t j) + a_n * t j)
    have h1 : (a_d * g_d) * (lam * t j) + (a_n * g_n) * t j = cR * t j := by
      rw [← ma (a_d * g_d) lam (t j), ← disr]
    have h2 : a_d * (lam * t j) + a_n * t j = cL * t j := by
      rw [← ma a_d lam (t j), ← disr]
    rw [h1, h2]
    simp only [-eq_self, ma, ml, mc] <;> rfl
  have hMat := wt_lhs_injective hS hPSD (rmatScale (g_d * cL) Tact) (rmatScale cR T) han had hEq
  intro j
  exact hMat ⟨0, Nat.succ_pos 0⟩ j

/-- Exact cleared waking distortion of an active WT eigenmode solution `tAct`. -/
theorem torpor_active_eigenmode_penalty {n : Nat} {Htrue : Mat n}
    (hS : Symmetric Htrue) (hPSD : MatPSD Htrue) (t tAct : Vec n)
    {lam a_n a_d g_n g_d : Int} (han : 0 < a_n) (had : 0 < a_d)
    (hEig : ∀ i, matVec Htrue t i = lam * t i)
    (hAct : WtNormalEq Htrue (fun (_ : Fin 1) => t) (fun (_ : Fin 1) => tAct) a_n a_d g_n g_d) :
    (g_d * (a_d * lam + a_n)) * (g_d * (a_d * lam + a_n)) * quadForm Htrue (vecSub tAct t) =
      ((g_d - g_n) * a_n) * ((g_d - g_n) * a_n) * quadForm Htrue t := by
  have hT := torpor_active_eigenmode_from_normal hS hPSD t tAct han had hEig hAct
  let D : Int := g_d * (a_d * lam + a_n)
  let K : Int := (g_n - g_d) * a_n
  have hdiff : ∀ i, D * vecSub tAct t i = K * t i := by
    intro i
    change g_d * (a_d * lam + a_n) * (tAct i - t i) = (g_n - g_d) * a_n * t i
    rw [ds, hT i, ← sd]
    have hc : a_d * g_d * lam + a_n * g_n - g_d * (a_d * lam + a_n) = (g_n - g_d) * a_n := by
      rw [dist, sd]
      have h1 : g_d * (a_d * lam) = a_d * g_d * lam := by simp only [-eq_self, ma, ml, mc] <;> rfl
      have h2 : g_d * a_n = a_n * g_d := mc g_d a_n
      rw [h1, h2, subBoth, mc a_n g_n, mc a_n g_d]
    rw [hc]
  have hQ : D * D * quadForm Htrue (vecSub tAct t) = quadForm Htrue (vecScale D (vecSub tAct t)) := by
    change D * D * vsum (fun i => vecSub tAct t i * vsum (fun j => Htrue i j * vecSub tAct t j)) =
      vsum (fun i => (D * vecSub tAct t i) * vsum (fun j => Htrue i j * (D * vecSub tAct t j)))
    rw [← vsum_scale]
    refine vsum_congr (fun i => ?_)
    have hinner : D * vsum (fun j => Htrue i j * vecSub tAct t j) =
        vsum (fun j => Htrue i j * (D * vecSub tAct t j)) := by
      rw [← vsum_scale]
      exact vsum_congr (fun j => ml D (Htrue i j) (vecSub tAct t j))
    rw [← hinner]
    simp only [-eq_self, ma, ml, mc] <;> rfl
  have hQ2 : quadForm Htrue (vecScale D (vecSub tAct t)) = K * K * quadForm Htrue t := by
    change vsum (fun i => (D * vecSub tAct t i) * vsum (fun j => Htrue i j * (D * vecSub tAct t j))) =
      K * K * vsum (fun i => t i * vsum (fun j => Htrue i j * t j))
    rw [← vsum_scale]
    refine vsum_congr (fun i => ?_)
    rw [hdiff i]
    have hinner : vsum (fun j => Htrue i j * (D * vecSub tAct t j)) =
        K * vsum (fun j => Htrue i j * t j) := by
      rw [← vsum_scale]
      exact vsum_congr (fun j => by rw [hdiff j]; simp only [-eq_self, ma, ml, mc] <;> rfl)
    rw [hinner]
    simp only [-eq_self, ma, ml, mc] <;> rfl
  have hKsq : K * K = ((g_d - g_n) * a_n) * ((g_d - g_n) * a_n) := by
    change ((g_n - g_d) * a_n) * ((g_n - g_d) * a_n) = ((g_d - g_n) * a_n) * ((g_d - g_n) * a_n)
    rw [← negSub g_d g_n, mn, nnm]
  rw [hQ, hQ2, hKsq]

/-- Operator-derived strict superiority on any positive eigenmode `t` of `Htrue`:
    the active WT solution `tAct` incurs strictly smaller waking distortion than
    the unprobed blind solution `tBlind`. -/
theorem torpor_active_beats_blind_eigenmode {n : Nat} {Htrue : Mat n}
    (hS : Symmetric Htrue) (hPSD : MatPSD Htrue) (t tBlind tAct : Vec n)
    {lam a_n a_d g_n g_d : Int}
    (han : 0 < a_n) (had : 0 < a_d) (hgd : 0 < g_d) (hshrink : g_n < g_d)
    (hlam : 0 < lam) (ht : ∃ i, t i ≠ 0)
    (hEig : ∀ i, matVec Htrue t i = lam * t i)
    (hBlindT : WtNormalEq (rmatZero n n) (fun (_ : Fin 1) => t) (fun (_ : Fin 1) => tBlind) a_n a_d g_n g_d)
    (hActT : WtNormalEq Htrue (fun (_ : Fin 1) => t) (fun (_ : Fin 1) => tAct) a_n a_d g_n g_d) :
    quadForm Htrue (vecSub tAct t) < quadForm Htrue (vecSub tBlind t) := by
  have hEt : quadForm Htrue t = lam * normSq t := by
    unfold quadForm normSq dot
    rw [← vsum_scale]
    exact vsum_congr (fun i => by rw [hEig i]; simp only [-eq_self, ma, ml, mc] <;> rfl)
  have hEtPos : 0 < quadForm Htrue t := by
    rw [hEt]; exact posMul hlam (normSq_pos ht)
  have hBcol := torpor_blind_uniform_collapse (fun (_ : Fin 1) => t) (fun (_ : Fin 1) => tBlind) han hBlindT
  have hBpen := torpor_blind_vector_penalty Htrue t tBlind g_n g_d (fun j => hBcol ⟨0, Nat.succ_pos 0⟩ j)
  have hApen := torpor_active_eigenmode_penalty hS hPSD t tAct han had hEig hActT
  let den : Int := (g_d * (a_d * lam + a_n)) * (g_d * (a_d * lam + a_n))
  have hdenPos : 0 < den := by
    have h1 : 0 < g_d * (a_d * lam + a_n) := posMul hgd (posAdd (posMul had hlam) han)
    exact posMul h1 h1
  have hBscaled : den * quadForm Htrue (vecSub tBlind t) =
      (g_d - g_n) * (g_d - g_n) * ((a_d * lam + a_n) * (a_d * lam + a_n)) * quadForm Htrue t := by
    have h1 : den * quadForm Htrue (vecSub tBlind t) =
        ((a_d * lam + a_n) * (a_d * lam + a_n)) * (g_d * g_d * quadForm Htrue (vecSub tBlind t)) := by
      simp only [-eq_self, den, ma, ml, mc] <;> rfl
    rw [h1, hBpen]
    simp only [-eq_self, ma, ml, mc] <;> rfl
  have hAscaled : den * quadForm Htrue (vecSub tAct t) =
      (g_d - g_n) * (g_d - g_n) * (a_n * a_n) * quadForm Htrue t := by
    rw [hApen]
    simp only [-eq_self, ma, ml, mc] <;> rfl
  have hdiff : 0 < den * (quadForm Htrue (vecSub tBlind t) - quadForm Htrue (vecSub tAct t)) := by
    rw [ds, hBscaled, hAscaled]
    have hsq : (a_d * lam + a_n) * (a_d * lam + a_n) - a_n * a_n =
        a_d * lam * (a_d * lam + 2 * a_n) := by
      rw [sq_expand_add, addSub, dist (a_d * lam) (a_d * lam) (2 * a_n)]
      have h2 : a_d * lam * (2 * a_n) = 2 * (a_d * lam * a_n) := by
        simp only [-eq_self, ma, ml, mc] <;> rfl
      rw [h2]
    have hfac :
        (g_d - g_n) * (g_d - g_n) * ((a_d * lam + a_n) * (a_d * lam + a_n)) * quadForm Htrue t -
          (g_d - g_n) * (g_d - g_n) * (a_n * a_n) * quadForm Htrue t =
        (g_d - g_n) * (g_d - g_n) * (a_d * lam * (a_d * lam + 2 * a_n)) * quadForm Htrue t := by
      rw [← sd, ← ds ((g_d - g_n) * (g_d - g_n)), hsq]
    rw [hfac]
    have h1 := sqPos (subNeZero (neOfLt hshrink).symm)
    have h2 := posMul (posMul had hlam) (posAdd (posMul had hlam) (posMul (posN (Nat.succ_pos 1)) han))
    exact posMul (posMul h1 h2) hEtPos
  exact ltSub.mpr (reflectPos hdenPos hdiff)

/-- Combined Active-Replay Necessity Barrier within the three WT regimes
    (fully operator-derived from `WtNormalEq` and spectral hypotheses on `Htrue`):
    (1) passive freeze (`gamma = 1`) leaves `Wpass = W` and `uPass = u` (`0` drift clearance),
    (2) unprobed blind shrinkage (`H = 0`) strictly damages both `W` and waking eigenmode `t`,
    (3) active covariance projection (`H = Htrue`) strictly clears nullspace drift `u`,
    (4) active covariance projection strictly beats blind shrinkage on waking eigenmode `t`. -/
theorem torpor_active_replay_necessity_barrier {m n : Nat} {Htrue : Mat n}
    (hS : Symmetric Htrue) (hPSD : MatPSD Htrue)
    (W Wpass Wblind : RMat m n)
    (u uPass uAct : Vec n) (t tBlind tAct : Vec n)
    {lam a_n a_d g_n g_d : Int}
    (han : 0 < a_n) (had : 0 < a_d) (hgn : 0 ≤ g_n) (hshrink : g_n < g_d)
    (hlam : 0 < lam)
    (hNull : ∀ i, matVec Htrue u i = 0) (hu : ∃ i, u i ≠ 0)
    (hEig : ∀ i, matVec Htrue t i = lam * t i) (ht : ∃ i, t i ≠ 0)
    (hEW : 0 < matTraceQuad Htrue W)
    (hPass : WtNormalEq Htrue W Wpass a_n a_d g_d g_d)
    (hPassU : WtNormalEq Htrue (fun (_ : Fin 1) => u) (fun (_ : Fin 1) => uPass) a_n a_d g_d g_d)
    (hBlind : WtNormalEq (rmatZero n n) W Wblind a_n a_d g_n g_d)
    (hBlindT : WtNormalEq (rmatZero n n) (fun (_ : Fin 1) => t) (fun (_ : Fin 1) => tBlind) a_n a_d g_n g_d)
    (hActU : WtNormalEq Htrue (fun (_ : Fin 1) => u) (fun (_ : Fin 1) => uAct) a_n a_d g_n g_d)
    (hActT : WtNormalEq Htrue (fun (_ : Fin 1) => t) (fun (_ : Fin 1) => tAct) a_n a_d g_n g_d) :
    (frobSq (rmatSub Wpass W) = 0 ∧ normSq u - normSq uPass = 0) ∧
    (0 < matTraceQuad Htrue (rmatSub Wblind W) ∧ 0 < quadForm Htrue (vecSub tBlind t)) ∧
    0 < g_d * g_d * normSq u - g_d * g_d * normSq uAct ∧
    quadForm Htrue (vecSub tAct t) < quadForm Htrue (vecSub tBlind t) := by
  have hgd : 0 < g_d := ltOfLeLt hgn hshrink
  have hEtPos : 0 < quadForm Htrue t := by
    have hEt : quadForm Htrue t = lam * normSq t := by
      unfold quadForm normSq dot
      rw [← vsum_scale]
      exact vsum_congr (fun i => by rw [hEig i]; simp only [-eq_self, ma, ml, mc] <;> rfl)
    rw [hEt]; exact posMul hlam (normSq_pos ht)
  have hBcolT := torpor_blind_uniform_collapse (fun (_ : Fin 1) => t) (fun (_ : Fin 1) => tBlind) han hBlindT
  have hActNull := torpor_active_nullspace_from_normal hS hPSD u uAct han had hNull hActU
  exact ⟨torpor_passive_zero_clearance hS hPSD W Wpass u uPass han had hgd hPass hPassU,
    ⟨torpor_blind_matrix_penalty_pos Htrue W Wblind hgd hshrink
        (torpor_blind_uniform_collapse W Wblind han hBlind) hEW,
      torpor_blind_vector_penalty_pos Htrue t tBlind hgd hshrink
        (fun j => hBcolT ⟨0, Nat.succ_pos 0⟩ j) hEtPos⟩,
    torpor_active_nullspace_drop_pos u uAct hgn hshrink hActNull hu,
    torpor_active_beats_blind_eigenmode hS hPSD t tBlind tAct han had hgd hshrink
      hlam ht hEig hBlindT hActT⟩

/-! ### Section 5 Concrete 2D Vector & 2-Row Matrix Witnesses -/

def torpH2 : Mat 2 := fun _ _ => 1
def torpT : Vec 2 := fun _ => 1
def torpU : Vec 2 := fun i => match i.val with | 0 => 2 | _ => -2
def torpW : Vec 2 := fun i => match i.val with | 0 => 3 | _ => -1
def torpW21 : Vec 2 := fun i => match i.val with | 0 => 63 | _ => -21
def torpAct21 : Vec 2 := fun i => match i.val with | 0 => 29 | _ => 1
def torpBlind21 : Vec 2 := fun i => match i.val with | 0 => 21 | _ => -7
def torpMatW : RMat 2 2 := fun i _ => match i.val with | 0 => 1 | _ => 2

/-- Concrete nonscalar 2D torpor anti-example witness (`a = 3/2, gamma = 1/3`):
    `H_true * t = 2 t`, `H_true * u = 0`, `Q(t) = 4`, `||u||^2 = 8`,
    blind distortion `16/9`, active distortion `16/49`, gap `640/441`,
    nullspace drop `64/9`, and 2-row matrix true energy `20` (`80/9` vs `80/49`). -/
theorem torpor_witness_2d :
    (∀ i : Fin 2, matVec torpH2 torpT i = 2 * torpT i) ∧
    (∀ i : Fin 2, matVec torpH2 torpU i = 0) ∧
    quadForm torpH2 torpT = 4 ∧
    normSq torpU = 8 ∧
    WtNormalEq torpH2 (fun (_ : Fin 1) => torpW21) (fun (_ : Fin 1) => torpAct21) 3 2 1 3 ∧
    quadForm torpH2 (vecSub torpBlind21 torpW21) = 784 ∧
    quadForm torpH2 (vecSub torpAct21 torpW21) = 144 ∧
    matTraceQuad torpH2 torpMatW = 20 ∧
    (3 - 1) * (3 - 1) * 2 * ((2 * 2 + 3) * (2 * 2 + 3)) -
      (3 - 1) * (3 - 1) * 2 * (3 * 3) = 320 := by
  refine ⟨fin2_all rfl rfl, fin2_all rfl rfl, rfl, rfl, ?_, rfl, rfl, rfl, rfl⟩
  intro i
  have hi : i = ⟨0, Nat.succ_pos 0⟩ := by
    cases i with | mk v hv =>
      cases v with
      | zero => rfl
      | succ k => exact False.elim (Nat.not_lt_zero k (Nat.lt_of_succ_lt_succ hv))
  subst hi
  exact fin2_all rfl rfl

end ComparativeSleep
