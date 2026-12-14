import Init

namespace Order1Schmitt

set_option linter.unusedVariables true
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1000000

/-!
# Order-1 Periodic-Trace Schmitt-PAC Equivalence, Unipotent Corners,
# Lagrange Rank Moments, Presburger-Census Gauges, and Factorial Sieves

Pure `Init` formalisation whose public theorems all have empty dependency sets (`[]`),
avoiding `propext`, `Quot.sound`, and `Classical.choice`.
-/

/-! ## Private Zero-Axiom Arithmetic, Division, GCD/LCM, and List Core -/

private theorem nadd_mul (a b c : Nat) : (a + b) * c = a * c + b * c := by
  rw [Nat.mul_comm, Nat.mul_add, Nat.mul_comm c a, Nat.mul_comm c b]

private theorem nmul_assoc (a b c : Nat) : a * b * c = a * (b * c) := by
  induction c with
  | zero => rfl
  | succ c ih => rw [Nat.mul_succ, ih, Nat.mul_succ b, Nat.mul_add]

private theorem nmul_left_comm (a b c : Nat) : a * (b * c) = b * (a * c) := by
  rw [← nmul_assoc, Nat.mul_comm a b, nmul_assoc]

private theorem nadd_left_comm (a b c : Nat) : a + (b + c) = b + (a + c) := by
  rw [← Nat.add_assoc, Nat.add_comm a b, Nat.add_assoc]

private theorem nadd_sub_cancel (a b : Nat) : a + b - b = a := by
  induction b with
  | zero => rfl
  | succ b ih => rw [Nat.add_succ, Nat.succ_sub_succ, ih]

private theorem nadd_sub_cancel_left (a b : Nat) : a + b - a = b := by
  rw [Nat.add_comm, nadd_sub_cancel]

private theorem nsub_add_cancel {a b : Nat} (h : b ≤ a) : a - b + b = a := by
  obtain ⟨k, rfl⟩ := Nat.le.dest h
  rw [nadd_sub_cancel_left, Nat.add_comm]

private theorem nle_add_right (a b : Nat) : a ≤ a + b := by
  induction b with
  | zero => exact Nat.le_refl a
  | succ b ih => exact Nat.le_succ_of_le ih

private theorem nle_add_left (a b : Nat) : b ≤ a + b := by
  rw [Nat.add_comm]
  exact nle_add_right b a

private theorem nadd_le_add_left {a b : Nat} (h : a ≤ b) (c : Nat) : c + a ≤ c + b := by
  obtain ⟨k, rfl⟩ := Nat.le.dest h
  rw [← Nat.add_assoc]
  exact nle_add_right (c + a) k

private theorem nadd_le_add_right {a b : Nat} (h : a ≤ b) (c : Nat) : a + c ≤ b + c := by
  rw [Nat.add_comm a c, Nat.add_comm b c]
  exact nadd_le_add_left h c

private theorem nadd_le_add {a b c d : Nat} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d :=
  Nat.le_trans (nadd_le_add_right h1 c) (nadd_le_add_left h2 b)

private theorem nadd_lt_add_left {a b : Nat} (h : a < b) (c : Nat) : c + a < c + b := by
  change c + a + 1 ≤ c + b
  rw [Nat.add_assoc]
  exact nadd_le_add_left h c

private theorem nadd_lt_add_right {a b : Nat} (h : a < b) (c : Nat) : a + c < b + c := by
  rw [Nat.add_comm a c, Nat.add_comm b c]
  exact nadd_lt_add_left h c

private theorem nadd_left_cancel {a b c : Nat} (h : c + a = c + b) : a = b := by
  induction c with
  | zero =>
    rw [Nat.zero_add, Nat.zero_add] at h
    exact h
  | succ c ih =>
    rw [Nat.succ_add, Nat.succ_add] at h
    exact ih (Nat.succ.inj h)

private theorem nadd_right_cancel {a b c : Nat} (h : a + c = b + c) : a = b := by
  rw [Nat.add_comm a c, Nat.add_comm b c] at h
  exact nadd_left_cancel h

private theorem nle_of_add_le_add_left {a b c : Nat} (h : c + a ≤ c + b) : a ≤ b := by
  induction c with
  | zero =>
    rw [Nat.zero_add, Nat.zero_add] at h
    exact h
  | succ c ih =>
    rw [Nat.succ_add, Nat.succ_add] at h
    exact ih (Nat.le_of_succ_le_succ h)

private theorem nle_of_add_le_add_right {a b c : Nat} (h : a + c ≤ b + c) : a ≤ b := by
  rw [Nat.add_comm a c, Nat.add_comm b c] at h
  exact nle_of_add_le_add_left h

private theorem nsub_le_sub_right {a b : Nat} (h : a ≤ b) (c : Nat) : a - c ≤ b - c := by
  induction c with
  | zero => exact h
  | succ c ih =>
    cases ha : a - c with
    | zero =>
      rw [Nat.sub_succ, ha]
      exact Nat.zero_le _
    | succ x =>
      cases hb : b - c with
      | zero =>
        rw [ha, hb] at ih
        exact False.elim (Nat.not_succ_le_zero x ih)
      | succ y =>
        rw [Nat.sub_succ, Nat.sub_succ, ha, hb]
        rw [ha, hb] at ih
        exact Nat.le_of_succ_le_succ ih

private theorem nmul_le_mul_left {a b : Nat} (h : a ≤ b) (c : Nat) : c * a ≤ c * b := by
  obtain ⟨k, rfl⟩ := Nat.le.dest h
  rw [Nat.mul_add]
  exact nle_add_right (c * a) (c * k)

private theorem nmul_le_mul_right {a b : Nat} (h : a ≤ b) (c : Nat) : a * c ≤ b * c := by
  rw [Nat.mul_comm a c, Nat.mul_comm b c]
  exact nmul_le_mul_left h c

private theorem nmul_le_mul {a b c d : Nat} (h1 : a ≤ b) (h2 : c ≤ d) : a * c ≤ b * d :=
  Nat.le_trans (nmul_le_mul_right h1 c) (nmul_le_mul_left h2 b)

private theorem nmul_pos {a b : Nat} (ha : 0 < a) (hb : 0 < b) : 0 < a * b := by
  cases a with
  | zero => exact False.elim (Nat.lt_irrefl 0 ha)
  | succ a' =>
    cases b with
    | zero => exact False.elim (Nat.lt_irrefl 0 hb)
    | succ b' =>
      rw [Nat.mul_succ]
      exact Nat.zero_lt_succ _

private theorem nmul_lt_mul_left {a b c : Nat} (hc : 0 < c) (h : a < b) : c * a < c * b := by
  obtain ⟨k, hk⟩ := Nat.le.dest h
  rw [← hk, Nat.mul_add, Nat.mul_succ]
  have h1 : c * a + 0 < c * a + c := nadd_lt_add_left hc (c * a)
  rw [Nat.add_zero] at h1
  exact Nat.lt_of_lt_of_le h1 (Nat.le_trans (nle_add_right (c * a + c) (c * k)) (Nat.le_refl _))

private theorem nmul_left_cancel {a b c : Nat} (hc : 0 < c) (h : c * a = c * b) : a = b := by
  cases Nat.lt_or_ge a b with
  | inl hlt =>
    have h1 := nmul_lt_mul_left hc hlt
    rw [h] at h1
    exact False.elim (Nat.lt_irrefl _ h1)
  | inr hle =>
    cases Nat.lt_or_ge b a with
    | inl hlt =>
      have h1 := nmul_lt_mul_left hc hlt
      rw [h] at h1
      exact False.elim (Nat.lt_irrefl _ h1)
    | inr hle2 => exact Nat.le_antisymm hle2 hle

private theorem nle_of_mul_le_mul_left {a b c : Nat} (hc : 0 < c) (h : c * a ≤ c * b) : a ≤ b := by
  cases Nat.lt_or_ge b a with
  | inl hlt =>
    have h1 := nmul_lt_mul_left hc hlt
    exact False.elim (Nat.lt_irrefl _ (Nat.lt_of_lt_of_le h1 h))
  | inr hle => exact hle

private theorem nadd_sub_assoc (a b : Nat) {c : Nat} (h : c ≤ b) : a + b - c = a + (b - c) := by
  obtain ⟨k, rfl⟩ := Nat.le.dest h
  rw [Nat.add_comm c k, ← Nat.add_assoc, nadd_sub_cancel, nadd_sub_cancel]

private theorem nsub_add_eq_add_sub {a b c : Nat} (h : b ≤ a) : a - b + c = a + c - b := by
  obtain ⟨k, rfl⟩ := Nat.le.dest h
  rw [nadd_sub_cancel_left, Nat.add_assoc, nadd_sub_cancel_left]

private theorem nsub_sub (a b c : Nat) : a - b - c = a - (b + c) := by
  induction c with
  | zero => rfl
  | succ c ih =>
    change (a - b - c) - 1 = a - (b + c + 1)
    rw [ih]
    rfl

private theorem nzero_sub (b : Nat) : 0 - b = 0 := by
  induction b with
  | zero => rfl
  | succ b ih =>
    change (0 - b) - 1 = 0
    rw [ih]

private theorem nsub_eq_zero_of_le {a b : Nat} (h : a ≤ b) : a - b = 0 := by
  obtain ⟨k, rfl⟩ := Nat.le.dest h
  rw [← nsub_sub, Nat.sub_self, nzero_sub]

private theorem nsub_lt_of_lt {a b : Nat} (hb : 0 < b) (h : b ≤ a) : a - b < a := by
  obtain ⟨k, rfl⟩ := Nat.le.dest h
  rw [nadd_sub_cancel_left]
  have h1 : 0 + k < b + k := nadd_lt_add_right hb k
  rw [Nat.zero_add] at h1
  exact h1

private theorem nsub_pos_of_lt {a b : Nat} (h : a < b) : 0 < b - a := by
  obtain ⟨k, hk⟩ := Nat.le.dest h
  rw [← hk, Nat.succ_add, ← Nat.add_succ, nadd_sub_cancel_left]
  exact Nat.zero_lt_succ k

/-- Constructive minimum on `Nat`. -/
def natMin (a b : Nat) : Nat :=
  match Nat.ble a b with
  | true => a
  | false => b

private theorem nble_true_le {a b : Nat} (h : Nat.ble a b = true) : a ≤ b :=
  Nat.le_of_ble_eq_true h

private theorem nble_false_gt {a b : Nat} (h : Nat.ble a b = false) : b < a := by
  cases Nat.lt_or_ge b a with
  | inl hlt => exact hlt
  | inr hle =>
    have ht : Nat.ble a b = true := Nat.ble_eq_true_of_le hle
    rw [ht] at h
    cases h

private theorem natMin_le_left (a b : Nat) : natMin a b ≤ a := by
  unfold natMin
  cases h : Nat.ble a b with
  | true => exact Nat.le_refl a
  | false => exact Nat.le_of_lt (nble_false_gt h)

private theorem natMin_le_right (a b : Nat) : natMin a b ≤ b := by
  unfold natMin
  cases h : Nat.ble a b with
  | true => exact nble_true_le h
  | false => exact Nat.le_refl b

private theorem natMin_eq_left {a b : Nat} (h : a ≤ b) : natMin a b = a := by
  unfold natMin
  rw [Nat.ble_eq_true_of_le h]

private theorem natMin_eq_right {a b : Nat} (h : b ≤ a) : natMin a b = b := by
  unfold natMin
  cases hc : Nat.ble a b with
  | true => exact Nat.le_antisymm (nble_true_le hc) h
  | false => rfl

/-- Constructive fuel-bounded Euclidean division/remainder on `Nat`. -/
def divModFuel : Nat → Nat → Nat → Nat × Nat
  | 0, r, _ => (0, r)
  | fuel + 1, a, b =>
    match Nat.blt a b with
    | true => (0, a)
    | false =>
      let qr := divModFuel fuel (a - b) b
      (qr.1 + 1, qr.2)

/-- Constructive quotient on `Nat` (`natDiv a 0 = 0`). -/
def natDiv (a b : Nat) : Nat :=
  match b with
  | 0 => 0
  | _ + 1 => (divModFuel a a b).1

/-- Constructive remainder on `Nat` (`natMod a 0 = a`). -/
def natMod (a b : Nat) : Nat :=
  match b with
  | 0 => a
  | _ + 1 => (divModFuel a a b).2

private theorem nblt_true_lt {a b : Nat} (h : Nat.blt a b = true) : a < b :=
  Nat.le_of_ble_eq_true h

private theorem nblt_false_le {a b : Nat} (h : Nat.blt a b = false) : b ≤ a := by
  cases Nat.lt_or_ge a b with
  | inl hlt =>
    have ht : Nat.blt a b = true := Nat.ble_eq_true_of_le hlt
    rw [ht] at h
    cases h
  | inr hle => exact hle

private theorem divModFuel_spec (fuel a b : Nat) (hb : 0 < b) (hf : a ≤ fuel) :
    (divModFuel fuel a b).2 < b ∧ (divModFuel fuel a b).1 * b + (divModFuel fuel a b).2 = a := by
  induction fuel generalizing a with
  | zero =>
    cases a with
    | zero =>
      dsimp only [divModFuel]
      rw [Nat.zero_mul, Nat.zero_add]
      exact ⟨hb, rfl⟩
    | succ a' => exact False.elim (Nat.not_succ_le_zero a' hf)
  | succ fuel ih =>
    dsimp only [divModFuel]
    cases hcmp : Nat.blt a b with
    | true =>
      dsimp only
      rw [Nat.zero_mul, Nat.zero_add]
      exact ⟨nblt_true_lt hcmp, rfl⟩
    | false =>
      have hle : b ≤ a := nblt_false_le hcmp
      have hsub : a - b ≤ fuel := by
        cases b with
        | zero => exact False.elim (Nat.lt_irrefl 0 hb)
        | succ b' =>
          cases a with
          | zero => exact False.elim (Nat.not_succ_le_zero b' hle)
          | succ a' =>
            rw [Nat.succ_sub_succ]
            exact Nat.le_trans (Nat.sub_le a' b') (Nat.le_of_succ_le_succ hf)
      have ⟨hr, heq⟩ := ih (a - b) hsub
      refine ⟨hr, ?_⟩
      dsimp only
      rw [nadd_mul, Nat.one_mul, Nat.add_assoc, Nat.add_comm b, ← Nat.add_assoc, heq, nsub_add_cancel hle]

private theorem natDivMod_spec (a b : Nat) (hb : 0 < b) :
    natMod a b < b ∧ natDiv a b * b + natMod a b = a := by
  cases b with
  | zero => exact False.elim (Nat.lt_irrefl 0 hb)
  | succ b' => exact divModFuel_spec a a (b' + 1) hb (Nat.le_refl a)

private theorem natDivMod_unique {a b q1 r1 q2 r2 : Nat}
    (hr1 : r1 < b) (hr2 : r2 < b)
    (heq1 : q1 * b + r1 = a) (heq2 : q2 * b + r2 = a) :
    q1 = q2 ∧ r1 = r2 := by
  have hq : q1 = q2 := by
    cases Nat.lt_or_ge q1 q2 with
    | inl hlt =>
      have h1 : (q1 + 1) * b ≤ q2 * b := nmul_le_mul_right hlt b
      have h2 : q1 * b + r1 < q1 * b + b := nadd_lt_add_left hr1 (q1 * b)
      have hmul : q1 * b + b = (q1 + 1) * b := by rw [nadd_mul, Nat.one_mul]
      rw [heq1, hmul] at h2
      have h3 : a < q2 * b + r2 := Nat.lt_of_lt_of_le h2 (Nat.le_trans h1 (nle_add_right (q2 * b) r2))
      rw [heq2] at h3
      exact False.elim (Nat.lt_irrefl a h3)
    | inr hle =>
      cases Nat.lt_or_ge q2 q1 with
      | inl hlt =>
        have h1 : (q2 + 1) * b ≤ q1 * b := nmul_le_mul_right hlt b
        have h2 : q2 * b + r2 < q2 * b + b := nadd_lt_add_left hr2 (q2 * b)
        have hmul : q2 * b + b = (q2 + 1) * b := by rw [nadd_mul, Nat.one_mul]
        rw [heq2, hmul] at h2
        have h3 : a < q1 * b + r1 := Nat.lt_of_lt_of_le h2 (Nat.le_trans h1 (nle_add_right (q1 * b) r1))
        rw [heq1] at h3
        exact False.elim (Nat.lt_irrefl a h3)
      | inr hle2 => exact Nat.le_antisymm hle2 hle
  refine ⟨hq, ?_⟩
  rw [hq] at heq1
  exact nadd_left_cancel (Eq.trans heq1 heq2.symm)

private theorem natDiv_eq_of_eq {a b q r : Nat} (hr : r < b) (heq : q * b + r = a) :
    natDiv a b = q ∧ natMod a b = r := by
  have hb : 0 < b := Nat.lt_of_le_of_lt (Nat.zero_le r) hr
  have ⟨hr0, heq0⟩ := natDivMod_spec a b hb
  exact natDivMod_unique hr0 hr heq0 heq

private theorem natDiv_le_of_mul_le {a b k : Nat} (hb : 0 < b) (h : b * k ≤ a) :
    k ≤ natDiv a b := by
  have ⟨hr, heq⟩ := natDivMod_spec a b hb
  cases Nat.lt_or_ge (natDiv a b) k with
  | inl hlt =>
    have h1 : (natDiv a b + 1) * b ≤ k * b := nmul_le_mul_right hlt b
    have h2 : natDiv a b * b + natMod a b < natDiv a b * b + b := nadd_lt_add_left hr _
    rw [heq] at h2
    have h3 : natDiv a b * b + b = (natDiv a b + 1) * b := by rw [nadd_mul, Nat.one_mul]
    rw [h3] at h2
    have h4 : a < b * k := by
      rw [Nat.mul_comm]
      exact Nat.lt_of_lt_of_le h2 h1
    exact False.elim (Nat.lt_irrefl a (Nat.lt_of_lt_of_le h4 h))
  | inr hle => exact hle

/-! ### Constructive Signed Integer Ring and Order Core (`[]` axioms) -/

private abbrev D := Int.subNatNat

private theorem d_shift (a b k : Nat) : D (a + k) (b + k) = D a b := by
  induction k with
  | zero => rfl
  | succ k ih =>
    unfold D Int.subNatNat at *
    rw [Nat.add_succ, Nat.add_succ, Nat.succ_sub_succ, Nat.succ_sub_succ, ih]

private theorem d_zero_right (a : Nat) : D a 0 = Int.ofNat a := by
  exact Int.subNatNat_of_sub_eq_zero (Nat.zero_sub a)

private theorem d_zero_right_cast (a : Nat) : D a 0 = (a : Int) := d_zero_right a

private theorem d_zero_left (b : Nat) : D 0 b = -Int.ofNat b := by
  cases b with
  | zero => rfl
  | succ b => rfl

private theorem d_eq_sub (a b : Nat) : D a b = (a : Int) - (b : Int) := by
  cases b with
  | zero => exact d_zero_right a
  | succ b => rfl

private theorem int_rep (x : Int) : ∃ a b : Nat, x = D a b := by
  cases x with
  | ofNat a => exact ⟨a, 0, (d_zero_right a).symm⟩
  | negSucc b => exact ⟨0, b + 1, rfl⟩

private theorem d_reduce (P : Nat → Nat → Prop)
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

private theorem d_eq_iff (a b c d : Nat) : D a b = D c d ↔ a + d = c + b := by
  constructor
  · intro h
    have aux : ∀ x y z w, D x y = D z w → x + w = z + y := by
      intro x y
      refine d_reduce (fun x y => ∀ z w, D x y = D z w → x + w = z + y)
        (fun x y k ih z w heq => by
          rw [d_shift] at heq
          have e := ih z w heq
          rw [Nat.add_assoc x k w, Nat.add_comm k w, ← Nat.add_assoc x w k, e,
              Nat.add_assoc z y k, Nat.add_comm y k, ← Nat.add_assoc z k y])
        (fun x z w heq => by
          refine d_reduce (fun z w => D x 0 = D z w → x + w = z + 0)
            (fun z w k ih he => by
              rw [d_shift] at he
              have e := ih he
              rw [Nat.add_zero] at e
              rw [← Nat.add_assoc, e, Nat.add_zero])
            (fun z he => by
              rw [d_zero_right, d_zero_right] at he
              rw [Nat.add_zero, Nat.add_zero]
              exact Int.ofNat.inj he)
            (fun w he => by
              cases w with
              | zero =>
                rw [d_zero_right, d_zero_right] at he
                rw [Nat.add_zero, Nat.add_zero]
                exact Int.ofNat.inj he
              | succ w =>
                rw [d_zero_right] at he
                cases he)
            z w heq)
        (fun y z w heq => by
          refine d_reduce (fun z w => D 0 y = D z w → 0 + w = z + y)
            (fun z w k ih he => by
              rw [d_shift] at he
              have e := ih he
              rw [Nat.zero_add] at e
              rw [Nat.zero_add, e, Nat.add_assoc z y k, Nat.add_comm y k, ← Nat.add_assoc z k y])
            (fun z he => by
              cases y with
              | zero =>
                rw [d_zero_right, d_zero_right] at he
                rw [Nat.zero_add, Nat.add_zero]
                exact Int.ofNat.inj he
              | succ y =>
                rw [d_zero_right] at he
                cases he)
            (fun w he => by
              rw [Nat.zero_add, Nat.zero_add]
              cases y with
              | zero =>
                cases w with
                | zero => rfl
                | succ w => cases he
              | succ y =>
                cases w with
                | zero => cases he
                | succ w =>
                  have e := Int.negSucc.inj he
                  exact congrArg Nat.succ e.symm)
            z w heq)
        x y
    exact aux a b c d h
  · intro h
    have h1 : D a b = D (a + d) (b + d) := (d_shift a b d).symm
    have h2 : D c d = D (c + b) (d + b) := (d_shift c d b).symm
    rw [h1, h2, h, Nat.add_comm b d]

private theorem d_neg (a b : Nat) : -(D a b) = D b a := by
  refine d_reduce (fun a b => -(D a b) = D b a)
    (fun a b k ih => by rw [d_shift, d_shift, ih])
    (fun a => by
      rw [d_zero_right, d_zero_left])
    (fun b => by
      cases b with
      | zero => rfl
      | succ b =>
        rw [d_zero_right]
        rfl)
    a b

private theorem d_add (a b c d : Nat) : D a b + D c d = D (a + c) (b + d) := by
  refine d_reduce (fun a b => ∀ c d, D a b + D c d = D (a + c) (b + d))
    (fun a b k ih c d => by
      rw [d_shift, ih c d]
      have e1 : a + k + c = a + c + k := by rw [Nat.add_assoc, Nat.add_comm k c, ← Nat.add_assoc]
      have e2 : b + k + d = b + d + k := by rw [Nat.add_assoc, Nat.add_comm k d, ← Nat.add_assoc]
      rw [e1, e2, d_shift])
    (fun a c d => by
      refine d_reduce (fun c d => D a 0 + D c d = D (a + c) (0 + d))
        (fun c d k ih => by
          rw [d_shift, ih]
          have e1 : a + (c + k) = a + c + k := (Nat.add_assoc a c k).symm
          have e2 : 0 + (d + k) = 0 + d + k := (Nat.add_assoc 0 d k).symm
          rw [e1, e2, d_shift])
        (fun c => by
          rw [d_zero_right, d_zero_right, Nat.add_zero, d_zero_right]
          rfl)
        (fun d => by
          rw [d_zero_right, Nat.add_zero, Nat.zero_add]
          cases d with
          | zero => rw [d_zero_right, d_zero_right]; exact congrArg Int.ofNat (Nat.add_zero a)
          | succ d => rfl)
        c d)
    (fun b c d => by
      refine d_reduce (fun c d => D 0 b + D c d = D (0 + c) (b + d))
        (fun c d k ih => by
          rw [d_shift, ih]
          have e1 : 0 + (c + k) = 0 + c + k := (Nat.add_assoc 0 c k).symm
          have e2 : b + (d + k) = b + d + k := (Nat.add_assoc b d k).symm
          rw [e1, e2, d_shift])
        (fun c => by
          rw [d_zero_right, Nat.zero_add, Nat.add_zero]
          cases b with
          | zero => rw [d_zero_right, d_zero_right]; exact congrArg Int.ofNat (Nat.zero_add c)
          | succ b => rfl)
        (fun d => by
          rw [Nat.zero_add]
          cases b with
          | zero =>
            rw [Nat.zero_add]
            cases d with
            | zero => rfl
            | succ d => rfl
          | succ b =>
            cases d with
            | zero => rw [Nat.add_zero]; rfl
            | succ d =>
              change Int.negSucc (b + d + 1) = D 0 (b + 1 + (d + 1))
              have hidx : b + 1 + (d + 1) = (b + d + 1) + 1 := by
                rw [← Nat.add_assoc (b + 1) d 1, Nat.add_assoc b 1 d, Nat.add_comm 1 d, ← Nat.add_assoc b d 1]
              rw [hidx]
              rfl)
        c d)
    a b c d

private theorem d_sub (a b c d : Nat) : D a b - D c d = D (a + d) (b + c) := by
  change D a b + -(D c d) = D (a + d) (b + c)
  rw [d_neg, d_add]

private theorem d_mul (a b c d : Nat) :
    D a b * D c d = D (a * c + b * d) (a * d + b * c) := by
  refine d_reduce (fun a b => ∀ c d, D a b * D c d = D (a * c + b * d) (a * d + b * c))
    (fun a b k ih c d => by
      rw [d_shift, ih c d]
      refine (d_eq_iff _ _ _ _).2 ?_
      rw [nadd_mul, nadd_mul, nadd_mul, nadd_mul]
      -- (a*c + b*d) + ((a*d + k*d) + (b*c + k*c)) = ((a*c + k*c) + (b*d + k*d)) + (a*d + b*c)
      have e1 : a * c + b * d + (a * d + k * d + (b * c + k * c))
          = (a * c + b * d) + (a * d + b * c) + (k * c + k * d) := by
        rw [Nat.add_assoc (a * d), nadd_left_comm (k * d) (b * c), ← Nat.add_assoc (a * d),
            Nat.add_comm (k * d) (k * c), ← Nat.add_assoc]
      have e2 : a * c + k * c + (b * d + k * d) + (a * d + b * c)
          = (a * c + b * d) + (a * d + b * c) + (k * c + k * d) := by
        rw [Nat.add_assoc (a * c), nadd_left_comm (k * c) (b * d), ← Nat.add_assoc (a * c),
            Nat.add_assoc (a * c + b * d), Nat.add_comm (k * c + k * d), ← Nat.add_assoc]
      rw [e1, e2])
    (fun a c d => by
      refine d_reduce (fun c d => D a 0 * D c d = D (a * c + 0 * d) (a * d + 0 * c))
        (fun c d k ih => by
          rw [d_shift, ih]
          refine (d_eq_iff _ _ _ _).2 ?_
          rw [Nat.zero_mul, Nat.zero_mul, Nat.zero_mul, Nat.zero_mul,
              Nat.add_zero, Nat.add_zero, Nat.add_zero, Nat.add_zero,
              Nat.mul_add, Nat.mul_add, ← Nat.add_assoc, Nat.add_comm (a * c), Nat.add_assoc,
              Nat.add_comm (a * d)])
        (fun c => by
          rw [d_zero_right, d_zero_right, Nat.zero_mul, Nat.zero_mul, Nat.mul_zero,
              Nat.add_zero, Nat.add_zero, d_zero_right]
          rfl)
        (fun d => by
          rw [d_zero_right, Nat.mul_zero, Nat.zero_mul, Nat.zero_mul, Nat.add_zero, Nat.add_zero]
          cases a with
          | zero =>
            rw [Nat.zero_mul]
            cases d with
            | zero => rfl
            | succ d =>
              change Int.negOfNat (0 * (d + 1)) = D 0 0
              rw [Nat.zero_mul]
              rfl
          | succ a =>
            cases d with
            | zero => rw [Nat.mul_zero, d_zero_right]; rfl
            | succ d =>
              change Int.negOfNat ((a + 1) * (d + 1)) = D 0 ((a + 1) * (d + 1))
              have hp : ∃ m, (a + 1) * (d + 1) = m + 1 := ⟨a * (d + 1) + d, by
                rw [nadd_mul, Nat.one_mul, Nat.add_assoc]⟩
              obtain ⟨m, hm⟩ := hp
              rw [hm]
              rfl)
        c d)
    (fun b c d => by
      refine d_reduce (fun c d => D 0 b * D c d = D (0 * c + b * d) (0 * d + b * c))
        (fun c d k ih => by
          rw [d_shift, ih]
          refine (d_eq_iff _ _ _ _).2 ?_
          rw [Nat.zero_mul, Nat.zero_mul, Nat.zero_mul, Nat.zero_mul,
              Nat.zero_add, Nat.zero_add, Nat.zero_add, Nat.zero_add,
              Nat.mul_add, Nat.mul_add, ← Nat.add_assoc, Nat.add_comm (b * d), Nat.add_assoc,
              Nat.add_comm (b * c)])
        (fun c => by
          rw [d_zero_right, Nat.zero_mul, Nat.zero_mul, Nat.mul_zero, Nat.zero_add, Nat.zero_add]
          cases b with
          | zero =>
            rw [Nat.zero_mul]
            cases c with
            | zero => rfl
            | succ c =>
              change Int.ofNat (0 * (c + 1)) = D 0 0
              rw [Nat.zero_mul]
              rfl
          | succ b =>
            cases c with
            | zero => rw [Nat.mul_zero, d_zero_right]; rfl
            | succ c =>
              change Int.negOfNat ((b + 1) * (c + 1)) = D 0 ((b + 1) * (c + 1))
              have hp : ∃ m, (b + 1) * (c + 1) = m + 1 := ⟨b * (c + 1) + c, by
                rw [nadd_mul, Nat.one_mul, Nat.add_assoc]⟩
              obtain ⟨m, hm⟩ := hp
              rw [hm]
              rfl)
        (fun d => by
          rw [Nat.zero_mul, Nat.zero_mul, Nat.mul_zero, Nat.zero_add, Nat.zero_add, d_zero_right]
          cases b with
          | zero =>
            rw [Nat.zero_mul]
            cases d with
            | zero => rfl
            | succ d =>
              change Int.negOfNat (0 * (d + 1)) = Int.ofNat 0
              rw [Nat.zero_mul]
              rfl
          | succ b =>
            cases d with
            | zero => rw [Nat.mul_zero]; rfl
            | succ d => rfl)
        c d)
    a b c d

private theorem iadd_comm (x y : Int) : x + y = y + x := by
  obtain ⟨a, b, rfl⟩ := int_rep x
  obtain ⟨c, d, rfl⟩ := int_rep y
  rw [d_add, d_add, Nat.add_comm a c, Nat.add_comm b d]

private theorem iadd_assoc (x y z : Int) : x + y + z = x + (y + z) := by
  obtain ⟨a, b, rfl⟩ := int_rep x
  obtain ⟨c, d, rfl⟩ := int_rep y
  obtain ⟨e, f, rfl⟩ := int_rep z
  rw [d_add, d_add, d_add, d_add, Nat.add_assoc, Nat.add_assoc]

private theorem iadd_zero (x : Int) : x + 0 = x := by
  obtain ⟨a, b, rfl⟩ := int_rep x
  change D a b + D 0 0 = D a b
  rw [d_add, Nat.add_zero, Nat.add_zero]

private theorem izero_add (x : Int) : 0 + x = x := by
  rw [iadd_comm, iadd_zero]

private theorem isub_eq_add_neg (x y : Int) : x - y = x + -y := rfl

private theorem iadd_neg_cancel (x : Int) : x + -x = 0 := by
  obtain ⟨a, b, rfl⟩ := int_rep x
  rw [d_neg, d_add]
  change D (a + b) (b + a) = D 0 0
  refine (d_eq_iff _ _ _ _).2 ?_
  rw [Nat.add_zero, Nat.zero_add, Nat.add_comm]

private theorem isub_self (x : Int) : x - x = 0 := iadd_neg_cancel x

private theorem ineg_neg (x : Int) : -(-x) = x := by
  obtain ⟨a, b, rfl⟩ := int_rep x
  rw [d_neg, d_neg]

private theorem ineg_add (x y : Int) : -(x + y) = -x + -y := by
  obtain ⟨a, b, rfl⟩ := int_rep x
  obtain ⟨c, d, rfl⟩ := int_rep y
  rw [d_add, d_neg, d_neg, d_neg, d_add]

private theorem isub_add_cancel (x y : Int) : x - y + y = x := by
  rw [isub_eq_add_neg, iadd_assoc, iadd_comm (-y), iadd_neg_cancel, iadd_zero]

private theorem iadd_sub_cancel (x y : Int) : x + y - y = x := by
  rw [isub_eq_add_neg, iadd_assoc, iadd_neg_cancel, iadd_zero]

private theorem imul_comm (x y : Int) : x * y = y * x := by
  obtain ⟨a, b, rfl⟩ := int_rep x
  obtain ⟨c, d, rfl⟩ := int_rep y
  rw [d_mul, d_mul, Nat.mul_comm a c, Nat.mul_comm b d, Nat.mul_comm a d, Nat.mul_comm b c,
      Nat.add_comm (d * a) (c * b)]

private theorem imul_zero (x : Int) : x * 0 = 0 := by
  obtain ⟨a, b, rfl⟩ := int_rep x
  change D a b * D 0 0 = D 0 0
  rw [d_mul, Nat.mul_zero, Nat.mul_zero]

private theorem izero_mul (x : Int) : 0 * x = 0 := by
  rw [imul_comm, imul_zero]

private theorem imul_one (x : Int) : x * 1 = x := by
  obtain ⟨a, b, rfl⟩ := int_rep x
  change D a b * D 1 0 = D a b
  rw [d_mul, Nat.mul_one, Nat.mul_zero, Nat.mul_zero, Nat.mul_one, Nat.add_zero, Nat.zero_add]

private theorem ione_mul (x : Int) : 1 * x = x := by
  rw [imul_comm, imul_one]

private theorem imul_add (x y z : Int) : x * (y + z) = x * y + x * z := by
  obtain ⟨a, b, rfl⟩ := int_rep x
  obtain ⟨c, d, rfl⟩ := int_rep y
  obtain ⟨e, f, rfl⟩ := int_rep z
  rw [d_add, d_mul, d_mul, d_mul, d_add, Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.mul_add]
  refine (d_eq_iff _ _ _ _).2 ?_
  have rearrange : ∀ u v w t : Nat, u + v + (w + t) = u + w + (v + t) := by
    intro u v w t
    rw [Nat.add_assoc u v, nadd_left_comm v w, ← Nat.add_assoc u w]
  rw [rearrange (a * c) (a * e) (b * d) (b * f), rearrange (a * d) (a * f) (b * c) (b * e)]

private theorem iadd_mul (x y z : Int) : (x + y) * z = x * z + y * z := by
  rw [imul_comm, imul_add, imul_comm z x, imul_comm z y]

private theorem imul_neg (x y : Int) : x * (-y) = -(x * y) := by
  obtain ⟨a, b, rfl⟩ := int_rep x
  obtain ⟨c, d, rfl⟩ := int_rep y
  rw [d_neg, d_mul, d_mul, d_neg]

private theorem ineg_mul (x y : Int) : (-x) * y = -(x * y) := by
  rw [imul_comm, imul_neg, imul_comm]

private theorem imul_sub (x y z : Int) : x * (y - z) = x * y - x * z := by
  rw [isub_eq_add_neg, imul_add, imul_neg, ← isub_eq_add_neg]

private theorem isub_mul (x y z : Int) : (x - y) * z = x * z - y * z := by
  rw [imul_comm, imul_sub, imul_comm z x, imul_comm z y]

private theorem imul_assoc (x y z : Int) : x * y * z = x * (y * z) := by
  obtain ⟨a, b, rfl⟩ := int_rep x
  obtain ⟨c, d, rfl⟩ := int_rep y
  obtain ⟨e, f, rfl⟩ := int_rep z
  rw [d_mul, d_mul, d_mul, d_mul]
  refine (d_eq_iff _ _ _ _).2 ?_
  rw [nadd_mul, nadd_mul, nadd_mul, nadd_mul, Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.mul_add]
  rw [nmul_assoc, nmul_assoc, nmul_assoc, nmul_assoc, nmul_assoc, nmul_assoc, nmul_assoc, nmul_assoc]
  -- Both sides are identical sums of 8 products; pair them cleanly
  have swap4 : ∀ p q r s : Nat, p + q + (r + s) = p + r + (q + s) := by
    intro p q r s
    rw [Nat.add_assoc p q, nadd_left_comm q r, ← Nat.add_assoc p r]
  have hL : a * (c * e) + b * (d * e) + (a * (d * f) + b * (c * f)) =
      a * (c * e) + a * (d * f) + (b * (c * f) + b * (d * e)) := by
    rw [swap4, Nat.add_comm (b * (d * e)) (b * (c * f))]
  have hR : a * (c * f) + b * (d * f) + (a * (d * e) + b * (c * e)) =
      a * (c * f) + a * (d * e) + (b * (c * e) + b * (d * f)) := by
    rw [swap4, Nat.add_comm (b * (d * f)) (b * (c * e))]
  rw [hL, hR]

private theorem iadd_left_cancel {x y z : Int} (h : z + x = z + y) : x = y := by
  have h1 : -z + (z + x) = -z + (z + y) := congrArg (-z + ·) h
  rw [← iadd_assoc, ← iadd_assoc, iadd_comm (-z) z, iadd_neg_cancel, izero_add, izero_add] at h1
  exact h1

private theorem ofNat_add (a b : Nat) : ((a + b : Nat) : Int) = (a : Int) + (b : Int) := by
  rw [← d_zero_right_cast, ← d_zero_right_cast, ← d_zero_right_cast, d_add, Nat.add_zero]

private theorem ofNat_mul (a b : Nat) : ((a * b : Nat) : Int) = (a : Int) * (b : Int) := by
  rw [← d_zero_right_cast, ← d_zero_right_cast, ← d_zero_right_cast, d_mul,
      Nat.mul_zero, Nat.mul_zero, Nat.zero_mul, Nat.add_zero, Nat.add_zero]

private theorem imul_left_cancel_pos {c : Nat} (hc : 0 < c) {x y : Int}
    (h : (c : Int) * x = (c : Int) * y) : x = y := by
  obtain ⟨a, b, rfl⟩ := int_rep x
  obtain ⟨u, v, rfl⟩ := int_rep y
  rw [← d_zero_right_cast c, d_mul, d_mul] at h
  have h' := (d_eq_iff _ _ _ _).1 h
  rw [Nat.zero_mul, Nat.zero_mul, Nat.zero_mul, Nat.zero_mul,
      Nat.add_zero, Nat.add_zero, Nat.add_zero, Nat.add_zero,
      ← Nat.mul_add, ← Nat.mul_add] at h'
  exact (d_eq_iff _ _ _ _).2 (nmul_left_cancel hc h')

/-! ### Constructive Integer Order and Boolean Comparisons (`[]` axioms) -/

/-- Boolean `≤` on `Int`, reducing directly on the constructor of `b - a`. -/
def intLeB (a b : Int) : Bool :=
  match b - a with
  | Int.ofNat _ => true
  | Int.negSucc _ => false

/-- Boolean `<` on `Int`. -/
def intLtB (a b : Int) : Bool := intLeB (a + 1) b

/-- Constructive minimum on `Int`. -/
def intMin (a b : Int) : Int :=
  match intLeB a b with
  | true => a
  | false => b

private theorem ile_of_intLeB_true {a b : Int} (h : intLeB a b = true) : a ≤ b := by
  unfold intLeB at h
  change Int.NonNeg (b - a)
  cases hd : b - a with
  | ofNat n => exact Int.NonNeg.mk n
  | negSucc n => rw [hd] at h; cases h

private theorem nonNeg_exists {x : Int} (h : Int.NonNeg x) : ∃ n : Nat, x = Int.ofNat n := by
  cases h with
  | mk n => exact ⟨n, rfl⟩

private theorem intLeB_true_of_le {a b : Int} (h : a ≤ b) : intLeB a b = true := by
  unfold intLeB
  obtain ⟨n, hn⟩ := nonNeg_exists h
  rw [hn]

private theorem ilt_of_intLeB_false {a b : Int} (h : intLeB a b = false) : b < a := by
  unfold intLeB at h
  cases hd : b - a with
  | ofNat n => rw [hd] at h; cases h
  | negSucc n =>
    change Int.NonNeg (a - (b + 1))
    have heq : a - (b + 1) = Int.ofNat n := by
      have hneg : -(b - a) = -(Int.negSucc n) := congrArg Neg.neg hd
      have h1 : -(b - a) = a - b := by
        rw [isub_eq_add_neg, ineg_add, ineg_neg, iadd_comm, ← isub_eq_add_neg]
      have h2 : -(Int.negSucc n) = Int.ofNat (n + 1) := rfl
      rw [h1, h2] at hneg
      have h3 : a - (b + 1) = (a - b) - 1 := by
        rw [isub_eq_add_neg, ineg_add, ← iadd_assoc, ← isub_eq_add_neg, ← isub_eq_add_neg]
      rw [h3, hneg]
      change D (n + 1) 1 = Int.ofNat n
      rw [← d_zero_right n]
      refine (d_eq_iff _ _ _ _).2 ?_
      rw [Nat.add_zero]
    rw [heq]
    exact Int.NonNeg.mk n

private theorem intLeB_false_of_lt {a b : Int} (h : b < a) : intLeB a b = false := by
  cases hle : intLeB a b with
  | false => rfl
  | true =>
    have h1 : a ≤ b := ile_of_intLeB_true hle
    obtain ⟨n, heq1⟩ := nonNeg_exists h1
    obtain ⟨m, heq2⟩ := nonNeg_exists h
    have hsum : (b - a) + (a - (b + 1)) = -1 := by
      rw [isub_eq_add_neg, isub_eq_add_neg, iadd_assoc, ← iadd_assoc (-a) a,
          iadd_comm (-a) a, iadd_neg_cancel, izero_add, ineg_add, ← iadd_assoc,
          iadd_neg_cancel, izero_add]
    rw [heq1, heq2] at hsum
    have hpos : Int.ofNat n + Int.ofNat m = Int.ofNat (n + m) := (ofNat_add n m).symm
    rw [hpos] at hsum
    cases hsum

private theorem ilt_of_intLtB_true {a b : Int} (h : intLtB a b = true) : a < b :=
  ile_of_intLeB_true h

private theorem intLtB_true_of_lt {a b : Int} (h : a < b) : intLtB a b = true :=
  intLeB_true_of_le h

private theorem ile_of_intLtB_false {a b : Int} (h : intLtB a b = false) : b ≤ a := by
  have hlt : b < a + 1 := ilt_of_intLeB_false h
  obtain ⟨n, heq⟩ := nonNeg_exists hlt
  change Int.NonNeg (a - b)
  have h1 : (a + 1) - (b + 1) = a - b := by
    rw [isub_eq_add_neg, ineg_add, ← iadd_assoc, iadd_assoc a 1 (-b), iadd_comm 1 (-b),
        ← iadd_assoc a (-b) 1, iadd_assoc (a + -b) 1 (-1), iadd_neg_cancel, iadd_zero,
        ← isub_eq_add_neg]
  rw [h1] at heq
  rw [heq]
  exact Int.NonNeg.mk n

private theorem ile_refl (a : Int) : a ≤ a := by
  change Int.NonNeg (a - a)
  rw [isub_self]
  exact Int.NonNeg.mk 0

private theorem ile_trans {a b c : Int} (h1 : a ≤ b) (h2 : b ≤ c) : a ≤ c := by
  obtain ⟨n, e1⟩ := nonNeg_exists h1
  obtain ⟨m, e2⟩ := nonNeg_exists h2
  change Int.NonNeg (c - a)
  have hsum : (b - a) + (c - b) = c - a := by
    rw [isub_eq_add_neg, isub_eq_add_neg, iadd_comm (b + -a), iadd_assoc,
        ← iadd_assoc (-b) b, iadd_comm (-b) b, iadd_neg_cancel, izero_add, ← isub_eq_add_neg]
  rw [← hsum, e1, e2]
  have hpos : Int.ofNat n + Int.ofNat m = Int.ofNat (n + m) := (ofNat_add n m).symm
  rw [hpos]
  exact Int.NonNeg.mk (n + m)

private theorem ile_of_lt {a b : Int} (h : a < b) : a ≤ b := by
  have h1 : a ≤ a + 1 := by
    change Int.NonNeg (a + 1 - a)
    have e : a + 1 - a = Int.ofNat 1 := by
      rw [iadd_comm, iadd_sub_cancel]
      rfl
    rw [e]
    exact Int.NonNeg.mk 1
  exact ile_trans h1 h

private theorem ilt_of_lt_of_le {a b c : Int} (h1 : a < b) (h2 : b ≤ c) : a < c :=
  ile_trans h1 h2

private theorem ilt_of_le_of_lt {a b c : Int} (h1 : a ≤ b) (h2 : b < c) : a < c := by
  have h1' : a + 1 ≤ b + 1 := by
    obtain ⟨n, e1⟩ := nonNeg_exists h1
    change Int.NonNeg (b + 1 - (a + 1))
    have he : b + 1 - (a + 1) = b - a := by
      rw [isub_eq_add_neg, ineg_add, ← iadd_assoc, iadd_assoc b 1 (-a), iadd_comm 1 (-a),
          ← iadd_assoc b (-a) 1, iadd_assoc (b + -a) 1 (-1), iadd_neg_cancel, iadd_zero,
          ← isub_eq_add_neg]
    rw [he, e1]
    exact Int.NonNeg.mk n
  exact ile_trans h1' h2

private theorem ilt_irrefl (a : Int) : ¬ (a < a) := by
  intro h
  have hf := intLeB_false_of_lt h
  have ht := intLeB_true_of_le (ile_refl a)
  rw [ht] at hf
  cases hf

private theorem ile_antisymm {a b : Int} (h1 : a ≤ b) (h2 : b ≤ a) : a = b := by
  obtain ⟨n, e1⟩ := nonNeg_exists h1
  obtain ⟨m, e2⟩ := nonNeg_exists h2
  have hsum : (b - a) + (a - b) = 0 := by
    rw [isub_eq_add_neg, isub_eq_add_neg, iadd_assoc, ← iadd_assoc (-a) a,
        iadd_comm (-a) a, iadd_neg_cancel, izero_add, iadd_neg_cancel]
  rw [e1, e2] at hsum
  have hpos : Int.ofNat n + Int.ofNat m = Int.ofNat (n + m) := (ofNat_add n m).symm
  rw [hpos] at hsum
  have hnm : n + m = 0 := Int.ofNat.inj hsum
  have hn : n = 0 := by
    cases n with
    | zero => rfl
    | succ n' => rw [Nat.succ_add] at hnm; cases hnm
  rw [hn] at e1
  have hb : b = a := by
    rw [← isub_add_cancel b a, e1]
    change 0 + a = a
    exact izero_add a
  exact hb.symm

private theorem intMin_le_left (a b : Int) : intMin a b ≤ a := by
  unfold intMin
  cases h : intLeB a b with
  | true => exact ile_refl a
  | false => exact ile_of_lt (ilt_of_intLeB_false h)

private theorem intMin_le_right (a b : Int) : intMin a b ≤ b := by
  unfold intMin
  cases h : intLeB a b with
  | true => exact ile_of_intLeB_true h
  | false => exact ile_refl b

/-! ### Constructive List Helpers (`[]` axioms) -/

private theorem list_len_append {α : Type} (xs ys : List α) :
    (xs ++ ys).length = xs.length + ys.length := by
  induction xs with
  | nil => rw [List.nil_append, List.length_nil, Nat.zero_add]
  | cons x xs ih => rw [List.cons_append, List.length_cons, List.length_cons, ih, Nat.succ_add]

private theorem list_len_replicate {α : Type} (n : Nat) (x : α) :
    (List.replicate n x).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg Nat.succ ih

private theorem list_append_nil {α : Type} (xs : List α) : xs ++ [] = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => exact congrArg (List.cons x) ih

private theorem list_append_assoc {α : Type} (xs ys zs : List α) :
    (xs ++ ys) ++ zs = xs ++ (ys ++ zs) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => exact congrArg (List.cons x) ih

/-- Repeat a list `k` times by structural recursion. -/
def repeatList {α : Type} : Nat → List α → List α
  | 0, _ => []
  | k + 1, u => u ++ repeatList k u

/-- Safe indexed lookup on a list of integers, returning `0` out of range. -/
def listGetInt : List Int → Nat → Int
  | [], _ => 0
  | x :: _, 0 => x
  | _ :: xs, i + 1 => listGetInt xs i

/-- Safe indexed lookup on a list of booleans, returning `false` out of range. -/
def listGetBool : List Bool → Nat → Bool
  | [], _ => false
  | x :: _, 0 => x
  | _ :: xs, i + 1 => listGetBool xs i

private theorem listGetInt_append_left (xs ys : List Int) (i : Nat) (hi : i < xs.length) :
    listGetInt (xs ++ ys) i = listGetInt xs i := by
  induction xs generalizing i with
  | nil => exact False.elim (Nat.not_lt_zero i hi)
  | cons x xs ih =>
    cases i with
    | zero => rfl
    | succ i => exact ih i (Nat.le_of_succ_le_succ hi)

private theorem listGetBool_append_right (xs ys : List Bool) (i : Nat) :
    listGetBool (xs ++ ys) (xs.length + i) = listGetBool ys i := by
  induction xs with
  | nil => rw [List.nil_append, List.length_nil, Nat.zero_add]
  | cons x xs ih =>
    rw [List.cons_append, List.length_cons, Nat.succ_add]
    exact ih

private theorem listGetBool_append_at (xs ys : List Bool) (n : Nat) (hn : xs.length = n) :
    listGetBool (xs ++ ys) n = listGetBool ys 0 := by
  have h := listGetBool_append_right xs ys 0
  rw [hn, Nat.add_zero] at h
  exact h

/-! ## Part A.1 — `prev`-Free Order-1 Trace Views & Schmitt-PAC Dynamics -/

/--
`prev`-free Order-1 trace structure carrying only the three monadic/order primitives
(`live`, `label`, `less`), with no predecessor (`prev`) relation.
-/
structure Order1View where
  len : Nat
  live : Nat → Bool
  label : Nat → Int
  less : Nat → Nat → Bool

/-- Canonical `prev`-free Order-1 view induced by a finite integer hazard trace. -/
def Order1View.ofList (w : List Int) : Order1View where
  len := w.length
  live := fun i => Nat.blt i w.length
  label := fun i => listGetInt w i
  less := fun i j => Nat.blt i j && Nat.blt j w.length

theorem order1View_live_iff (w : List Int) (i : Nat) :
    (Order1View.ofList w).live i = true ↔ i < w.length := by
  constructor
  · exact nblt_true_lt
  · exact Nat.ble_eq_true_of_le

theorem order1View_label_lt (w : List Int) (x : Int) (i : Nat) (hi : i < w.length) :
    (Order1View.ofList (w ++ [x])).label i = (Order1View.ofList w).label i :=
  listGetInt_append_left w [x] i hi

theorem order1View_less_iff (w : List Int) (i j : Nat) :
    (Order1View.ofList w).less i j = true ↔ i < j ∧ j < w.length := by
  dsimp only [Order1View.ofList]
  constructor
  · intro h
    cases h1 : Nat.blt i j with
    | false => rw [h1] at h; cases h
    | true =>
      rw [h1] at h
      exact ⟨nblt_true_lt h1, nblt_true_lt h⟩
  · intro ⟨hij, hj⟩
    unfold Nat.blt
    rw [Nat.ble_eq_true_of_le hij, Nat.ble_eq_true_of_le hj]
    rfl

theorem order1View_ext (w1 w2 : List Int) (hlen : w1.length = w2.length)
    (hlab : ∀ i, i < w1.length → (Order1View.ofList w1).label i = (Order1View.ofList w2).label i) :
    w1 = w2 := by
  induction w1 generalizing w2 with
  | nil =>
    cases w2 with
    | nil => rfl
    | cons _ _ => cases hlen
  | cons x xs ih =>
    cases w2 with
    | nil => cases hlen
    | cons y ys =>
      have hx : x = y := hlab 0 (Nat.zero_lt_succ xs.length)
      have hxs : xs = ys := ih ys (Nat.succ.inj hlen) (fun i hi =>
        hlab (i + 1) (Nat.succ_le_succ hi))
      rw [hx, hxs]

/-- Integer parameters of a quantized Schmitt-PAC hysteresis guard. -/
structure SchmittParams where
  thetaLow : Int
  thetaHigh : Int
  dwell : Nat
  deriving Repr

/-- Validity invariant: strictly separated hysteresis thresholds and dwell `D ≥ 1`. -/
def ValidParams (p : SchmittParams) : Prop :=
  p.thetaLow < p.thetaHigh ∧ 1 ≤ p.dwell

/-- State of the Schmitt-PAC hysteresis transducer: alarm mode and remaining dwell lock. -/
structure SchmittState where
  mode : Bool
  cooldown : Nat
  deriving Repr

/-- Canonical initial state: nominal (`false`), unlocked (`cooldown = 0`). -/
def SchmittState.init : SchmittState :=
  { mode := false, cooldown := 0 }

/-- Single-step transition of a Schmitt-PAC hysteresis guard on hazard sample `x`. -/
def schmittStep (p : SchmittParams) (s : SchmittState) (x : Int) : SchmittState :=
  match s.cooldown with
  | c + 1 => { mode := s.mode, cooldown := c }
  | 0 =>
    match s.mode with
    | false =>
      match intLeB p.thetaHigh x with
      | true => { mode := true, cooldown := p.dwell - 1 }
      | false => { mode := false, cooldown := 0 }
    | true =>
      match intLeB x p.thetaLow with
      | true => { mode := false, cooldown := p.dwell - 1 }
      | false => { mode := true, cooldown := 0 }

/-- Boolean indicator of whether a single step triggers a mode transition. -/
def schmittSwitched (p : SchmittParams) (s : SchmittState) (x : Int) : Bool :=
  match s.cooldown with
  | _ + 1 => false
  | 0 =>
    match s.mode with
    | false => intLeB p.thetaHigh x
    | true => intLeB x p.thetaLow

/-- Multi-step state transition across a finite hazard stream. -/
def schmittRun (p : SchmittParams) (s : SchmittState) : List Int → SchmittState
  | [] => s
  | x :: xs => schmittRun p (schmittStep p s x) xs

/-- Causal output mode stream produced step-by-step on a finite hazard stream. -/
def schmittOutputs (p : SchmittParams) (s : SchmittState) : List Int → List Bool
  | [] => []
  | x :: xs =>
    let s' := schmittStep p s x
    s'.mode :: schmittOutputs p s' xs

/-- Exact transition count across a finite hazard stream. -/
def schmittSwitches (p : SchmittParams) (s : SchmittState) : List Int → Nat
  | [] => 0
  | x :: xs =>
    let inc := match schmittSwitched p s x with | true => 1 | false => 0
    inc + schmittSwitches p (schmittStep p s x) xs

/-- Whether a transition occurs at step index `t` of stream `w` starting from state `s`. -/
def schmittSwitchedAt (p : SchmittParams) (s : SchmittState) : List Int → Nat → Bool
  | [], _ => false
  | x :: _, 0 => schmittSwitched p s x
  | x :: xs, t + 1 => schmittSwitchedAt p (schmittStep p s x) xs t

/-- Output trace from canonical initial state `(false, 0)`. -/
def traceOutputs (p : SchmittParams) (w : List Int) : List Bool :=
  schmittOutputs p SchmittState.init w

/-- Total mode transitions from canonical initial state `(false, 0)`. -/
def traceSwitches (p : SchmittParams) (w : List Int) : Nat :=
  schmittSwitches p SchmittState.init w

theorem schmitt_order1_view_equiv (p : SchmittParams) (w1 w2 : List Int)
    (hlen : (Order1View.ofList w1).len = (Order1View.ofList w2).len)
    (hlab : ∀ i, (Order1View.ofList w1).live i = true →
      (Order1View.ofList w1).label i = (Order1View.ofList w2).label i) :
    traceOutputs p w1 = traceOutputs p w2 ∧ traceSwitches p w1 = traceSwitches p w2 := by
  have heq : w1 = w2 := order1View_ext w1 w2 hlen (fun i hi =>
    hlab i ((order1View_live_iff w1 i).2 hi))
  rw [heq]
  exact ⟨rfl, rfl⟩

theorem schmitt_threshold_exclusive (p : SchmittParams) (hp : ValidParams p) (x : Int) :
    ¬ (p.thetaHigh ≤ x ∧ x ≤ p.thetaLow) := by
  intro ⟨h1, h2⟩
  exact ilt_irrefl p.thetaLow (ilt_of_lt_of_le hp.1 (ile_trans h1 h2))

theorem schmitt_step_cooldown_lt (p : SchmittParams) (hp : ValidParams p)
    (s : SchmittState) (hs : s.cooldown < p.dwell) (x : Int) :
    (schmittStep p s x).cooldown < p.dwell := by
  have hd : 0 < p.dwell := hp.2
  cases hc : s.cooldown with
  | succ c =>
    dsimp only [schmittStep]
    rw [hc]
    rw [hc] at hs
    exact Nat.lt_trans (Nat.lt_succ_self c) hs
  | zero =>
    dsimp only [schmittStep]
    rw [hc]
    cases s.mode with
    | false =>
      cases intLeB p.thetaHigh x with
      | true => exact nsub_lt_of_lt (Nat.zero_lt_succ 0) hp.2
      | false => exact hd
    | true =>
      cases intLeB x p.thetaLow with
      | true => exact nsub_lt_of_lt (Nat.zero_lt_succ 0) hp.2
      | false => exact hd

theorem schmitt_run_cooldown_lt (p : SchmittParams) (hp : ValidParams p)
    (s : SchmittState) (hs : s.cooldown < p.dwell) (w : List Int) :
    (schmittRun p s w).cooldown < p.dwell := by
  induction w generalizing s with
  | nil => exact hs
  | cons x xs ih => exact ih (schmittStep p s x) (schmitt_step_cooldown_lt p hp s hs x)

theorem schmitt_run_append (p : SchmittParams) (s : SchmittState) (u v : List Int) :
    schmittRun p s (u ++ v) = schmittRun p (schmittRun p s u) v := by
  induction u generalizing s with
  | nil => rfl
  | cons x xs ih => exact ih (schmittStep p s x)

theorem schmitt_outputs_append (p : SchmittParams) (s : SchmittState) (u v : List Int) :
    schmittOutputs p s (u ++ v) = schmittOutputs p s u ++ schmittOutputs p (schmittRun p s u) v := by
  induction u generalizing s with
  | nil => rfl
  | cons x xs ih => exact congrArg (List.cons (schmittStep p s x).mode) (ih (schmittStep p s x))

theorem schmitt_outputs_length (p : SchmittParams) (s : SchmittState) (w : List Int) :
    (schmittOutputs p s w).length = w.length := by
  induction w generalizing s with
  | nil => rfl
  | cons x xs ih => exact congrArg Nat.succ (ih (schmittStep p s x))

theorem schmitt_switches_append (p : SchmittParams) (s : SchmittState) (u v : List Int) :
    schmittSwitches p s (u ++ v) = schmittSwitches p s u + schmittSwitches p (schmittRun p s u) v := by
  induction u generalizing s with
  | nil => rw [List.nil_append]; exact (Nat.zero_add _).symm
  | cons x xs ih =>
    dsimp only [List.cons_append, schmittSwitches, schmittRun]
    rw [ih (schmittStep p s x), Nat.add_assoc]

theorem schmitt_step_potential (p : SchmittParams) (hp : ValidParams p)
    (s : SchmittState) (x : Int) :
    p.dwell * (match schmittSwitched p s x with | true => 1 | false => 0) + s.cooldown ≤
      1 + (schmittStep p s x).cooldown := by
  cases hc : s.cooldown with
  | succ c =>
    dsimp only [schmittSwitched, schmittStep]
    rw [hc]
    dsimp only
    rw [Nat.mul_zero, Nat.zero_add, Nat.add_comm 1 c]
    exact Nat.le_refl (c + 1)
  | zero =>
    dsimp only [schmittSwitched, schmittStep]
    rw [hc]
    cases s.mode with
    | false =>
      cases hcmp : intLeB p.thetaHigh x with
      | true =>
        dsimp only
        rw [Nat.mul_one, Nat.add_zero, Nat.add_comm 1, nsub_add_cancel hp.2]
        exact Nat.le_refl p.dwell
      | false =>
        dsimp only
        rw [Nat.mul_zero, Nat.zero_add]
        exact Nat.zero_le 1
    | true =>
      cases hcmp : intLeB x p.thetaLow with
      | true =>
        dsimp only
        rw [Nat.mul_one, Nat.add_zero, Nat.add_comm 1, nsub_add_cancel hp.2]
        exact Nat.le_refl p.dwell
      | false =>
        dsimp only
        rw [Nat.mul_zero, Nat.zero_add]
        exact Nat.zero_le 1

theorem schmitt_run_potential (p : SchmittParams) (hp : ValidParams p)
    (s : SchmittState) (w : List Int) :
    p.dwell * schmittSwitches p s w + s.cooldown ≤
      w.length + (schmittRun p s w).cooldown := by
  induction w generalizing s with
  | nil =>
    dsimp only [schmittSwitches, schmittRun, List.length]
    rw [Nat.mul_zero, Nat.zero_add]
    exact Nat.le_refl s.cooldown
  | cons x xs ih =>
    dsimp only [schmittSwitches, schmittRun, List.length]
    rw [Nat.mul_add]
    have hstep := schmitt_step_potential p hp s x
    have htail := ih (schmittStep p s x)
    have h1 : p.dwell * (match schmittSwitched p s x with | true => 1 | false => 0) +
        p.dwell * schmittSwitches p (schmittStep p s x) xs + s.cooldown =
        (p.dwell * (match schmittSwitched p s x with | true => 1 | false => 0) + s.cooldown) +
        p.dwell * schmittSwitches p (schmittStep p s x) xs := by
      rw [Nat.add_assoc, Nat.add_comm (p.dwell * schmittSwitches p (schmittStep p s x) xs) s.cooldown,
          ← Nat.add_assoc]
    rw [h1]
    have h2 : (p.dwell * (match schmittSwitched p s x with | true => 1 | false => 0) + s.cooldown) +
        p.dwell * schmittSwitches p (schmittStep p s x) xs ≤
        (1 + (schmittStep p s x).cooldown) + p.dwell * schmittSwitches p (schmittStep p s x) xs :=
      nadd_le_add_right hstep _
    have h3 : (1 + (schmittStep p s x).cooldown) + p.dwell * schmittSwitches p (schmittStep p s x) xs =
        1 + (p.dwell * schmittSwitches p (schmittStep p s x) xs + (schmittStep p s x).cooldown) := by
      rw [Nat.add_assoc, Nat.add_comm (schmittStep p s x).cooldown]
    rw [h3] at h2
    have h4 : 1 + (p.dwell * schmittSwitches p (schmittStep p s x) xs + (schmittStep p s x).cooldown) ≤
        1 + (xs.length + (schmittRun p (schmittStep p s x) xs).cooldown) :=
      nadd_le_add_left htail 1
    have h5 : 1 + (xs.length + (schmittRun p (schmittStep p s x) xs).cooldown) =
        xs.length + 1 + (schmittRun p (schmittStep p s x) xs).cooldown := by
      rw [← Nat.add_assoc, Nat.add_comm 1 xs.length]
    rw [h5] at h4
    exact Nat.le_trans h2 h4

theorem schmitt_chatter_bound (p : SchmittParams) (hp : ValidParams p) (w : List Int) :
    traceSwitches p w ≤ natDiv (w.length + p.dwell - 1) p.dwell := by
  have hpot := schmitt_run_potential p hp SchmittState.init w
  have hcd : (schmittRun p SchmittState.init w).cooldown ≤ p.dwell - 1 := by
    have hlt := schmitt_run_cooldown_lt p hp SchmittState.init hp.2 w
    have hsub : (schmittRun p SchmittState.init w).cooldown + 1 - 1 ≤ p.dwell - 1 :=
      nsub_le_sub_right hlt 1
    rw [nadd_sub_cancel] at hsub
    exact hsub
  have h0 : p.dwell * traceSwitches p w ≤ w.length + (p.dwell - 1) := by
    change p.dwell * schmittSwitches p SchmittState.init w ≤ _
    have hpot' : p.dwell * schmittSwitches p SchmittState.init w ≤
        w.length + (schmittRun p SchmittState.init w).cooldown := by
      dsimp only [SchmittState.init] at hpot
      rw [Nat.add_zero] at hpot
      exact hpot
    exact Nat.le_trans hpot' (nadd_le_add_left hcd w.length)
  rw [← nadd_sub_assoc w.length p.dwell hp.2] at h0
  exact natDiv_le_of_mul_le hp.2 h0

theorem schmitt_locked_no_switch (p : SchmittParams) (s : SchmittState)
    (hc : 0 < s.cooldown) (x : Int) :
    schmittSwitched p s x = false ∧
      schmittStep p s x = { mode := s.mode, cooldown := s.cooldown - 1 } := by
  cases h : s.cooldown with
  | zero => rw [h] at hc; exact False.elim (Nat.lt_irrefl 0 hc)
  | succ c =>
    dsimp only [schmittSwitched, schmittStep]
    rw [h]
    exact ⟨rfl, rfl⟩

theorem schmitt_dwell_countdown (p : SchmittParams) (s : SchmittState)
    (w : List Int) (t : Nat) (ht : t < s.cooldown) :
    schmittSwitchedAt p s w t = false := by
  induction w generalizing s t with
  | nil => rfl
  | cons x xs ih =>
    cases h : s.cooldown with
    | zero => rw [h] at ht; exact False.elim (Nat.not_lt_zero t ht)
    | succ c =>
      cases t with
      | zero =>
        dsimp only [schmittSwitchedAt, schmittSwitched]
        rw [h]
      | succ t' =>
        dsimp only [schmittSwitchedAt, schmittStep]
        rw [h]
        rw [h] at ht
        exact ih { mode := s.mode, cooldown := c } t' (Nat.le_of_succ_le_succ ht)

private theorem schmittStep_cooldown_after_switch (p : SchmittParams) (s : SchmittState) (x : Int)
    (hsw : schmittSwitched p s x = true) :
    (schmittStep p s x).cooldown = p.dwell - 1 := by
  cases hc : s.cooldown with
  | succ c =>
    dsimp only [schmittSwitched] at hsw
    rw [hc] at hsw
    cases hsw
  | zero =>
    dsimp only [schmittSwitched] at hsw
    rw [hc] at hsw
    dsimp only [schmittStep]
    rw [hc]
    cases hm : s.mode with
    | false =>
      rw [hm] at hsw
      dsimp only at hsw ⊢
      rw [hsw]
    | true =>
      rw [hm] at hsw
      dsimp only at hsw ⊢
      rw [hsw]

theorem schmitt_dwell_safety (p : SchmittParams) (hp : ValidParams p)
    (s : SchmittState) (w : List Int) (t1 t2 : Nat)
    (h1 : schmittSwitchedAt p s w t1 = true)
    (h2 : schmittSwitchedAt p s w t2 = true)
    (hlt : t1 < t2) :
    t1 + p.dwell ≤ t2 := by
  induction w generalizing s t1 t2 with
  | nil => cases h1
  | cons x xs ih =>
    cases t1 with
    | zero =>
      cases t2 with
      | zero => exact False.elim (Nat.lt_irrefl 0 hlt)
      | succ t2' =>
        dsimp only [schmittSwitchedAt] at h1 h2
        have hcd := schmittStep_cooldown_after_switch p s x h1
        rw [Nat.zero_add]
        cases Nat.lt_or_ge t2' (p.dwell - 1) with
        | inl hsmall =>
          rw [← hcd] at hsmall
          have hno := schmitt_dwell_countdown p (schmittStep p s x) xs t2' hsmall
          rw [hno] at h2
          cases h2
        | inr hbig =>
          have h3 : p.dwell - 1 + 1 ≤ t2' + 1 := nadd_le_add_right hbig 1
          rw [nsub_add_cancel hp.2] at h3
          exact h3
    | succ t1' =>
      cases t2 with
      | zero => exact False.elim (Nat.not_lt_zero _ hlt)
      | succ t2' =>
        dsimp only [schmittSwitchedAt] at h1 h2
        have hrec := ih (schmittStep p s x) t1' t2' h1 h2 (Nat.le_of_succ_le_succ hlt)
        rw [Nat.succ_add]
        exact Nat.succ_le_succ hrec

/-- Constructive alternating chatter witness of length `T`, firing every `p.dwell` ticks. -/
def chatterWitnessAux (p : SchmittParams) : Nat → Bool → Nat → List Int
  | 0, _, _ => []
  | len + 1, nextHigh, 0 =>
    let x := match nextHigh with | true => p.thetaHigh | false => p.thetaLow
    x :: chatterWitnessAux p len (!nextHigh) (p.dwell - 1)
  | len + 1, nextHigh, c + 1 =>
    let x := match nextHigh with | true => p.thetaLow | false => p.thetaHigh
    x :: chatterWitnessAux p len nextHigh c

/-- Canonical chatter-maximizing trace of length `T` from `(false, 0)`. -/
def chatterWitness (p : SchmittParams) (T : Nat) : List Int :=
  chatterWitnessAux p T true 0

private theorem chatterWitnessAux_len (p : SchmittParams) (T : Nat) (b : Bool) (c : Nat) :
    (chatterWitnessAux p T b c).length = T := by
  induction T generalizing b c with
  | zero => rfl
  | succ T ih =>
    cases c with
    | zero => exact congrArg Nat.succ (ih (!b) (p.dwell - 1))
    | succ c' => exact congrArg Nat.succ (ih b c')

private theorem chatterWitnessAux_tight (p : SchmittParams) (hp : ValidParams p)
    (T : Nat) (m : Bool) (c : Nat) (hc : c < p.dwell) :
    p.dwell * schmittSwitches p { mode := m, cooldown := c } (chatterWitnessAux p T (!m) c) + c =
      T + (schmittRun p { mode := m, cooldown := c } (chatterWitnessAux p T (!m) c)).cooldown := by
  induction T generalizing m c with
  | zero =>
    dsimp only [chatterWitnessAux, schmittSwitches, schmittRun]
    rw [Nat.mul_zero, Nat.zero_add]
  | succ T ih =>
    cases c with
    | zero =>
      dsimp only [chatterWitnessAux]
      cases m with
      | false =>
        dsimp only [Bool.not]
        have hle : intLeB p.thetaHigh p.thetaHigh = true := intLeB_true_of_le (ile_refl p.thetaHigh)
        have hstep : schmittStep p { mode := false, cooldown := 0 } p.thetaHigh =
            { mode := true, cooldown := p.dwell - 1 } := by
          dsimp only [schmittStep]
          rw [hle]
        have hsw : schmittSwitched p { mode := false, cooldown := 0 } p.thetaHigh = true := by
          dsimp only [schmittSwitched]
          exact hle
        dsimp only [schmittSwitches, schmittRun]
        rw [hsw, hstep]
        have hcdlt : p.dwell - 1 < p.dwell := nsub_lt_of_lt (Nat.zero_lt_succ 0) hp.2
        have hrec := ih true (p.dwell - 1) hcdlt
        dsimp only [Bool.not] at hrec ⊢
        rw [Nat.mul_add, Nat.mul_one, Nat.add_zero]
        have hre : p.dwell + p.dwell * schmittSwitches p { mode := true, cooldown := p.dwell - 1 }
            (chatterWitnessAux p T false (p.dwell - 1)) =
            1 + (p.dwell * schmittSwitches p { mode := true, cooldown := p.dwell - 1 }
              (chatterWitnessAux p T false (p.dwell - 1)) + (p.dwell - 1)) := by
          rw [Nat.add_comm 1, Nat.add_assoc, Nat.add_comm (p.dwell - 1) 1,
              Nat.add_comm 1 (p.dwell - 1), nsub_add_cancel hp.2, Nat.add_comm]
        rw [hre, hrec, ← Nat.add_assoc, Nat.add_comm 1 T]
      | true =>
        dsimp only [Bool.not]
        have hle : intLeB p.thetaLow p.thetaLow = true := intLeB_true_of_le (ile_refl p.thetaLow)
        have hstep : schmittStep p { mode := true, cooldown := 0 } p.thetaLow =
            { mode := false, cooldown := p.dwell - 1 } := by
          dsimp only [schmittStep]
          rw [hle]
        have hsw : schmittSwitched p { mode := true, cooldown := 0 } p.thetaLow = true := by
          dsimp only [schmittSwitched]
          exact hle
        dsimp only [schmittSwitches, schmittRun]
        rw [hsw, hstep]
        have hcdlt : p.dwell - 1 < p.dwell := nsub_lt_of_lt (Nat.zero_lt_succ 0) hp.2
        have hrec := ih false (p.dwell - 1) hcdlt
        dsimp only [Bool.not] at hrec ⊢
        rw [Nat.mul_add, Nat.mul_one, Nat.add_zero]
        have hre : p.dwell + p.dwell * schmittSwitches p { mode := false, cooldown := p.dwell - 1 }
            (chatterWitnessAux p T true (p.dwell - 1)) =
            1 + (p.dwell * schmittSwitches p { mode := false, cooldown := p.dwell - 1 }
              (chatterWitnessAux p T true (p.dwell - 1)) + (p.dwell - 1)) := by
          rw [Nat.add_comm 1, Nat.add_assoc, Nat.add_comm (p.dwell - 1) 1,
              Nat.add_comm 1 (p.dwell - 1), nsub_add_cancel hp.2, Nat.add_comm]
        rw [hre, hrec, ← Nat.add_assoc, Nat.add_comm 1 T]
    | succ c' =>
      dsimp only [chatterWitnessAux, schmittSwitches, schmittRun, schmittSwitched, schmittStep]
      rw [Nat.zero_add]
      have hrec := ih m c' (Nat.lt_trans (Nat.lt_succ_self c') hc)
      rw [Nat.add_succ, hrec, Nat.succ_add]

theorem schmitt_chatter_tight (p : SchmittParams) (hp : ValidParams p) (T : Nat) :
    (chatterWitness p T).length = T ∧
      traceSwitches p (chatterWitness p T) = natDiv (T + p.dwell - 1) p.dwell := by
  refine ⟨chatterWitnessAux_len p T true 0, ?_⟩
  have htight := chatterWitnessAux_tight p hp T false 0 hp.2
  dsimp only [Bool.not] at htight
  rw [Nat.add_zero] at htight
  have hcd : (schmittRun p SchmittState.init (chatterWitness p T)).cooldown < p.dwell :=
    schmitt_run_cooldown_lt p hp SchmittState.init hp.2 (chatterWitness p T)
  have hrem : (p.dwell - 1) - (schmittRun p SchmittState.init (chatterWitness p T)).cooldown < p.dwell :=
    Nat.lt_of_le_of_lt (Nat.sub_le (p.dwell - 1) _) (nsub_lt_of_lt (Nat.zero_lt_succ 0) hp.2)
  have hcle : (schmittRun p SchmittState.init (chatterWitness p T)).cooldown ≤ p.dwell - 1 :=
    nsub_le_sub_right hcd 1
  have heq : traceSwitches p (chatterWitness p T) * p.dwell +
      ((p.dwell - 1) - (schmittRun p SchmittState.init (chatterWitness p T)).cooldown) =
      T + p.dwell - 1 := by
    dsimp only [SchmittState.init, chatterWitness] at hcle
    change schmittSwitches p { mode := false, cooldown := 0 } (chatterWitnessAux p T true 0) * p.dwell +
      ((p.dwell - 1) - (schmittRun p { mode := false, cooldown := 0 } (chatterWitnessAux p T true 0)).cooldown) =
      T + p.dwell - 1
    rw [Nat.mul_comm, htight, Nat.add_assoc,
        Nat.add_comm (schmittRun p { mode := false, cooldown := 0 } (chatterWitnessAux p T true 0)).cooldown,
        nsub_add_cancel hcle, ← nadd_sub_assoc T p.dwell hp.2]
  exact (natDiv_eq_of_eq hrem heq).1.symm

theorem schmitt_deadband_step_invariant (p : SchmittParams) (s : SchmittState) (x : Int)
    (hlo : p.thetaLow < x) (hhi : x < p.thetaHigh) :
    schmittSwitched p s x = false ∧
      (schmittStep p s x).mode = s.mode := by
  cases hc : s.cooldown with
  | succ c =>
    dsimp only [schmittSwitched, schmittStep]
    rw [hc]
    exact ⟨rfl, rfl⟩
  | zero =>
    dsimp only [schmittSwitched, schmittStep]
    rw [hc]
    cases s.mode with
    | false =>
      have hf := intLeB_false_of_lt hhi
      dsimp only
      rw [hf]
      exact ⟨rfl, rfl⟩
    | true =>
      have hf := intLeB_false_of_lt hlo
      dsimp only
      rw [hf]
      exact ⟨rfl, rfl⟩

/-- Predicate asserting every sample in a trace lies strictly inside the open deadband. -/
def AllInDeadband (p : SchmittParams) : List Int → Prop
  | [] => True
  | x :: xs => (p.thetaLow < x ∧ x < p.thetaHigh) ∧ AllInDeadband p xs

theorem schmitt_deadband_trace_invariant (p : SchmittParams) (s : SchmittState)
    (w : List Int) (hdb : AllInDeadband p w) :
    (schmittRun p s w).mode = s.mode ∧ schmittSwitches p s w = 0 := by
  induction w generalizing s with
  | nil => exact ⟨rfl, rfl⟩
  | cons x xs ih =>
    have ⟨⟨hlo, hhi⟩, hrest⟩ := hdb
    have ⟨hsw, hmode⟩ := schmitt_deadband_step_invariant p s x hlo hhi
    have ⟨hrm, hrsw⟩ := ih (schmittStep p s x) hrest
    refine ⟨Eq.trans hrm hmode, ?_⟩
    dsimp only [schmittSwitches]
    rw [hsw, hrsw]

/-! ## Part A.2 — Synchronizing Words, Periodic Quotients, Minimization & Decidable Equivalence -/

private theorem schmitt_deadband_cooldown (p : SchmittParams) (s : SchmittState)
    (w : List Int) (hdb : AllInDeadband p w) :
    (schmittRun p s w).cooldown = s.cooldown - w.length := by
  induction w generalizing s with
  | nil => rfl
  | cons x xs ih =>
    have ⟨⟨hlo, hhi⟩, hrest⟩ := hdb
    have hcd1 : (schmittStep p s x).cooldown = s.cooldown - 1 := by
      cases hc : s.cooldown with
      | succ c =>
        dsimp only [schmittStep]
        rw [hc]
        rfl
      | zero =>
        dsimp only [schmittStep]
        rw [hc]
        cases s.mode with
        | false =>
          rw [intLeB_false_of_lt hhi]
        | true =>
          rw [intLeB_false_of_lt hlo]
    dsimp only [schmittRun, List.length]
    rw [ih (schmittStep p s x) hrest, hcd1, nsub_sub, Nat.add_comm 1 xs.length]

theorem schmitt_deadband_run_quotient (p : SchmittParams)
    (s : SchmittState) (hs : s.cooldown < p.dwell) (w : List Int)
    (hdb : AllInDeadband p w) (hlen : p.dwell ≤ w.length) :
    schmittRun p s w = { mode := s.mode, cooldown := 0 } := by
  have hmode := (schmitt_deadband_trace_invariant p s w hdb).1
  have hcd := schmitt_deadband_cooldown p s w hdb
  have hzero : s.cooldown - w.length = 0 :=
    nsub_eq_zero_of_le (Nat.le_of_lt (Nat.lt_of_lt_of_le hs hlen))
  rw [hzero] at hcd
  cases hr : schmittRun p s w with
  | mk m c =>
    rw [hr] at hmode hcd
    dsimp only at hmode hcd
    rw [hmode, hcd]

private theorem schmitt_run_replicate_high_from_true (p : SchmittParams) (hp : ValidParams p)
    (c n : Nat) :
    schmittRun p { mode := true, cooldown := c } (List.replicate n p.thetaHigh) =
      { mode := true, cooldown := c - n } := by
  induction n generalizing c with
  | zero => rfl
  | succ n ih =>
    dsimp only [List.replicate, schmittRun]
    have hstep : schmittStep p { mode := true, cooldown := c } p.thetaHigh =
        { mode := true, cooldown := c - 1 } := by
      cases c with
      | succ c' => rfl
      | zero =>
        dsimp only [schmittStep]
        rw [intLeB_false_of_lt hp.1]
    rw [hstep, ih (c - 1), nsub_sub, Nat.add_comm 1 n]

private theorem schmitt_run_replicate_low_from_false (p : SchmittParams) (hp : ValidParams p)
    (c n : Nat) :
    schmittRun p { mode := false, cooldown := c } (List.replicate n p.thetaLow) =
      { mode := false, cooldown := c - n } := by
  induction n generalizing c with
  | zero => rfl
  | succ n ih =>
    dsimp only [List.replicate, schmittRun]
    have hstep : schmittStep p { mode := false, cooldown := c } p.thetaLow =
        { mode := false, cooldown := c - 1 } := by
      cases c with
      | succ c' => rfl
      | zero =>
        dsimp only [schmittStep]
        rw [intLeB_false_of_lt hp.1]
    rw [hstep, ih (c - 1), nsub_sub, Nat.add_comm 1 n]

private theorem schmitt_run_replicate_high_from_false (p : SchmittParams) (hp : ValidParams p)
    (c n : Nat) (hn : c + p.dwell ≤ n) :
    schmittRun p { mode := false, cooldown := c } (List.replicate n p.thetaHigh) =
      { mode := true, cooldown := 0 } := by
  induction c generalizing n with
  | zero =>
    cases n with
    | zero =>
      rw [Nat.zero_add] at hn
      exact False.elim (Nat.not_succ_le_zero 0 (Nat.le_trans hp.2 hn))
    | succ n' =>
      dsimp only [List.replicate, schmittRun]
      have hstep : schmittStep p { mode := false, cooldown := 0 } p.thetaHigh =
          { mode := true, cooldown := p.dwell - 1 } := by
        dsimp only [schmittStep]
        rw [intLeB_true_of_le (ile_refl p.thetaHigh)]
      rw [hstep, schmitt_run_replicate_high_from_true p hp (p.dwell - 1) n']
      rw [Nat.zero_add] at hn
      have hle : p.dwell - 1 ≤ n' := by
        have h1 := nsub_le_sub_right hn 1
        rw [nadd_sub_cancel] at h1
        exact h1
      rw [nsub_eq_zero_of_le hle]
  | succ c' ih =>
    cases n with
    | zero =>
      rw [Nat.succ_add] at hn
      exact False.elim (Nat.not_succ_le_zero _ hn)
    | succ n' =>
      dsimp only [List.replicate, schmittRun, schmittStep]
      rw [Nat.succ_add] at hn
      exact ih n' (Nat.le_of_succ_le_succ hn)

private theorem schmitt_run_replicate_low_from_true (p : SchmittParams) (hp : ValidParams p)
    (c n : Nat) (hn : c + p.dwell ≤ n) :
    schmittRun p { mode := true, cooldown := c } (List.replicate n p.thetaLow) =
      { mode := false, cooldown := 0 } := by
  induction c generalizing n with
  | zero =>
    cases n with
    | zero =>
      rw [Nat.zero_add] at hn
      exact False.elim (Nat.not_succ_le_zero 0 (Nat.le_trans hp.2 hn))
    | succ n' =>
      dsimp only [List.replicate, schmittRun]
      have hstep : schmittStep p { mode := true, cooldown := 0 } p.thetaLow =
          { mode := false, cooldown := p.dwell - 1 } := by
        dsimp only [schmittStep]
        rw [intLeB_true_of_le (ile_refl p.thetaLow)]
      rw [hstep, schmitt_run_replicate_low_from_false p hp (p.dwell - 1) n']
      rw [Nat.zero_add] at hn
      have hle : p.dwell - 1 ≤ n' := by
        have h1 := nsub_le_sub_right hn 1
        rw [nadd_sub_cancel] at h1
        exact h1
      rw [nsub_eq_zero_of_le hle]
  | succ c' ih =>
    cases n with
    | zero =>
      rw [Nat.succ_add] at hn
      exact False.elim (Nat.not_succ_le_zero _ hn)
    | succ n' =>
      dsimp only [List.replicate, schmittRun, schmittStep]
      rw [Nat.succ_add] at hn
      exact ih n' (Nat.le_of_succ_le_succ hn)

theorem schmitt_sync_high_word (p : SchmittParams) (hp : ValidParams p)
    (s : SchmittState) (hs : s.cooldown < p.dwell) :
    schmittRun p s (List.replicate (2 * p.dwell - 1) p.thetaHigh) =
      { mode := true, cooldown := 0 } := by
  have h2d : s.cooldown + p.dwell ≤ 2 * p.dwell - 1 := by
    have h1 : s.cooldown + 1 + p.dwell ≤ p.dwell + p.dwell := nadd_le_add_right hs p.dwell
    have h2 : p.dwell + p.dwell = 2 * p.dwell := by
      rw [Nat.mul_comm, Nat.mul_succ, Nat.mul_one]
    rw [h2] at h1
    have h3 : s.cooldown + p.dwell + 1 ≤ 2 * p.dwell := by
      rw [Nat.add_assoc, Nat.add_comm 1 p.dwell, ← Nat.add_assoc] at h1
      exact h1
    have h4 := nsub_le_sub_right h3 1
    rw [nadd_sub_cancel] at h4
    exact h4
  cases s with
  | mk m c =>
    cases m with
    | false => exact schmitt_run_replicate_high_from_false p hp c (2 * p.dwell - 1) h2d
    | true =>
      rw [schmitt_run_replicate_high_from_true p hp c (2 * p.dwell - 1)]
      have hle : c ≤ 2 * p.dwell - 1 := Nat.le_trans (nle_add_right c p.dwell) h2d
      rw [nsub_eq_zero_of_le hle]

theorem schmitt_sync_low_word (p : SchmittParams) (hp : ValidParams p)
    (s : SchmittState) (hs : s.cooldown < p.dwell) :
    schmittRun p s (List.replicate (2 * p.dwell - 1) p.thetaLow) =
      { mode := false, cooldown := 0 } := by
  have h2d : s.cooldown + p.dwell ≤ 2 * p.dwell - 1 := by
    have h1 : s.cooldown + 1 + p.dwell ≤ p.dwell + p.dwell := nadd_le_add_right hs p.dwell
    have h2 : p.dwell + p.dwell = 2 * p.dwell := by
      rw [Nat.mul_comm, Nat.mul_succ, Nat.mul_one]
    rw [h2] at h1
    have h3 : s.cooldown + p.dwell + 1 ≤ 2 * p.dwell := by
      rw [Nat.add_assoc, Nat.add_comm 1 p.dwell, ← Nat.add_assoc] at h1
      exact h1
    have h4 := nsub_le_sub_right h3 1
    rw [nadd_sub_cancel] at h4
    exact h4
  cases s with
  | mk m c =>
    cases m with
    | true => exact schmitt_run_replicate_low_from_true p hp c (2 * p.dwell - 1) h2d
    | false =>
      rw [schmitt_run_replicate_low_from_false p hp c (2 * p.dwell - 1)]
      have hle : c ≤ 2 * p.dwell - 1 := Nat.le_trans (nle_add_right c p.dwell) h2d
      rw [nsub_eq_zero_of_le hle]

private theorem nsub_sub_self_of_le {a b : Nat} (h : b ≤ a) : a - (a - b) = b := by
  have h1 : (a - (a - b)) + (a - b) = a := nsub_add_cancel (Nat.sub_le a b)
  have h2 : b + (a - b) = a := by rw [Nat.add_comm]; exact nsub_add_cancel h
  have h3 : (a - (a - b)) + (a - b) = b + (a - b) := Eq.trans h1 h2.symm
  rw [Nat.add_comm (a - (a - b)) (a - b), Nat.add_comm b (a - b)] at h3
  exact nadd_left_cancel h3

theorem schmitt_all_states_reachable (p : SchmittParams) (hp : ValidParams p)
    (s : SchmittState) (hs : s.cooldown < p.dwell) :
    ∃ w : List Int, w.length ≤ 2 * p.dwell ∧ schmittRun p SchmittState.init w = s := by
  have hc_le : s.cooldown ≤ p.dwell - 1 := nsub_le_sub_right hs 1
  have h2d : p.dwell + p.dwell = 2 * p.dwell := by
    rw [Nat.mul_comm, Nat.mul_succ, Nat.mul_one]
  cases s with
  | mk m c =>
    dsimp only at hc_le
    cases m with
    | true =>
      refine ⟨p.thetaHigh :: List.replicate (p.dwell - 1 - c) p.thetaHigh, ?_, ?_⟩
      · dsimp only [List.length]
        rw [list_len_replicate]
        have hle1 : p.dwell - 1 - c + 1 ≤ p.dwell := by
          have hsub : p.dwell - 1 - c ≤ p.dwell - 1 := Nat.sub_le (p.dwell - 1) c
          have hadd := nadd_le_add_right hsub 1
          rw [nsub_add_cancel hp.2] at hadd
          exact hadd
        rw [← h2d]
        exact Nat.le_trans hle1 (nle_add_right p.dwell p.dwell)
      · dsimp only [schmittRun, SchmittState.init]
        have hstep : schmittStep p { mode := false, cooldown := 0 } p.thetaHigh =
            { mode := true, cooldown := p.dwell - 1 } := by
          dsimp only [schmittStep]
          rw [intLeB_true_of_le (ile_refl p.thetaHigh)]
        rw [hstep, schmitt_run_replicate_high_from_true p hp (p.dwell - 1) (p.dwell - 1 - c),
            nsub_sub_self_of_le hc_le]
    | false =>
      refine ⟨List.replicate p.dwell p.thetaHigh ++
          (p.thetaLow :: List.replicate (p.dwell - 1 - c) p.thetaLow), ?_, ?_⟩
      · rw [list_len_append, list_len_replicate]
        dsimp only [List.length]
        rw [list_len_replicate]
        have hle1 : p.dwell - 1 - c + 1 ≤ p.dwell := by
          have hsub : p.dwell - 1 - c ≤ p.dwell - 1 := Nat.sub_le (p.dwell - 1) c
          have hadd := nadd_le_add_right hsub 1
          rw [nsub_add_cancel hp.2] at hadd
          exact hadd
        rw [← h2d]
        exact nadd_le_add_left hle1 p.dwell
      · rw [schmitt_run_append]
        have hfirst : schmittRun p SchmittState.init (List.replicate p.dwell p.thetaHigh) =
            { mode := true, cooldown := 0 } :=
          schmitt_run_replicate_high_from_false p hp 0 p.dwell (by rw [Nat.zero_add]; exact Nat.le_refl _)
        rw [hfirst]
        dsimp only [schmittRun]
        have hstep : schmittStep p { mode := true, cooldown := 0 } p.thetaLow =
            { mode := false, cooldown := p.dwell - 1 } := by
          dsimp only [schmittStep]
          rw [intLeB_true_of_le (ile_refl p.thetaLow)]
        rw [hstep, schmitt_run_replicate_low_from_false p hp (p.dwell - 1) (p.dwell - 1 - c),
            nsub_sub_self_of_le hc_le]

theorem schmitt_periodic_state_invariant (p : SchmittParams) (s : SchmittState)
    (u : List Int) (hfix : schmittRun p s u = s) (k : Nat) :
    schmittRun p s (repeatList k u) = s := by
  induction k with
  | zero => rfl
  | succ k ih =>
    dsimp only [repeatList]
    rw [schmitt_run_append, hfix, ih]

theorem schmitt_periodic_outputs (p : SchmittParams) (s : SchmittState)
    (u : List Int) (hfix : schmittRun p s u = s) (k : Nat) :
    schmittOutputs p s (repeatList k u) = repeatList k (schmittOutputs p s u) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    dsimp only [repeatList]
    rw [schmitt_outputs_append, hfix, ih]

theorem schmitt_periodic_switches_linear (p : SchmittParams) (s : SchmittState)
    (u : List Int) (hfix : schmittRun p s u = s) (k : Nat) :
    schmittSwitches p s (repeatList k u) = k * schmittSwitches p s u := by
  induction k with
  | zero =>
    dsimp only [repeatList, schmittSwitches]
    rw [Nat.zero_mul]
  | succ k ih =>
    dsimp only [repeatList]
    rw [schmitt_switches_append, hfix, ih, nadd_mul, Nat.one_mul, Nat.add_comm]

/-- Canonical period-`2D` alternating cycle block returning `(false, 0)` to `(false, 0)`. -/
def canonicalCycle (p : SchmittParams) : List Int :=
  List.replicate p.dwell p.thetaHigh ++ List.replicate p.dwell p.thetaLow

private theorem schmitt_switches_replicate_high_from_true (p : SchmittParams) (hp : ValidParams p)
    (c n : Nat) :
    schmittSwitches p { mode := true, cooldown := c } (List.replicate n p.thetaHigh) = 0 := by
  induction n generalizing c with
  | zero => rfl
  | succ n ih =>
    dsimp only [List.replicate, schmittSwitches]
    cases c with
    | succ c' =>
      dsimp only [schmittSwitched, schmittStep]
      rw [Nat.zero_add]
      exact ih c'
    | zero =>
      dsimp only [schmittSwitched, schmittStep]
      rw [intLeB_false_of_lt hp.1]
      dsimp only
      rw [Nat.zero_add]
      exact ih 0

private theorem schmitt_switches_replicate_low_from_false (p : SchmittParams) (hp : ValidParams p)
    (c n : Nat) :
    schmittSwitches p { mode := false, cooldown := c } (List.replicate n p.thetaLow) = 0 := by
  induction n generalizing c with
  | zero => rfl
  | succ n ih =>
    dsimp only [List.replicate, schmittSwitches]
    cases c with
    | succ c' =>
      dsimp only [schmittSwitched, schmittStep]
      rw [Nat.zero_add]
      exact ih c'
    | zero =>
      dsimp only [schmittSwitched, schmittStep]
      rw [intLeB_false_of_lt hp.1]
      dsimp only
      rw [Nat.zero_add]
      exact ih 0

theorem schmitt_canonical_cycle_exact (p : SchmittParams) (hp : ValidParams p) :
    (canonicalCycle p).length = 2 * p.dwell ∧
      schmittRun p SchmittState.init (canonicalCycle p) = SchmittState.init ∧
      schmittSwitches p SchmittState.init (canonicalCycle p) = 2 := by
  have hlen : (canonicalCycle p).length = 2 * p.dwell := by
    unfold canonicalCycle
    rw [list_len_append, list_len_replicate, list_len_replicate,
        Nat.mul_comm 2 p.dwell, Nat.mul_succ, Nat.mul_one]
  have hhalf1 : schmittRun p SchmittState.init (List.replicate p.dwell p.thetaHigh) =
      { mode := true, cooldown := 0 } := by
    have h0 : 0 + p.dwell ≤ p.dwell := by rw [Nat.zero_add]; exact Nat.le_refl p.dwell
    exact schmitt_run_replicate_high_from_false p hp 0 p.dwell h0
  have hhalf2 : schmittRun p { mode := true, cooldown := 0 } (List.replicate p.dwell p.thetaLow) =
      SchmittState.init := by
    have h0 : 0 + p.dwell ≤ p.dwell := by rw [Nat.zero_add]; exact Nat.le_refl p.dwell
    exact schmitt_run_replicate_low_from_true p hp 0 p.dwell h0
  have hrun : schmittRun p SchmittState.init (canonicalCycle p) = SchmittState.init := by
    unfold canonicalCycle
    rw [schmitt_run_append, hhalf1, hhalf2]
  have hd_eq : p.dwell = (p.dwell - 1) + 1 := (nsub_add_cancel hp.2).symm
  have hsw1 : schmittSwitches p SchmittState.init (List.replicate p.dwell p.thetaHigh) = 1 := by
    conv => lhs; rw [hd_eq]
    dsimp only [List.replicate, schmittSwitches, SchmittState.init, schmittSwitched, schmittStep]
    rw [intLeB_true_of_le (ile_refl p.thetaHigh)]
    dsimp only
    rw [schmitt_switches_replicate_high_from_true p hp (p.dwell - 1) (p.dwell - 1)]
  have hsw2 : schmittSwitches p { mode := true, cooldown := 0 } (List.replicate p.dwell p.thetaLow) = 1 := by
    conv => lhs; rw [hd_eq]
    dsimp only [List.replicate, schmittSwitches, schmittSwitched, schmittStep]
    rw [intLeB_true_of_le (ile_refl p.thetaLow)]
    dsimp only
    rw [schmitt_switches_replicate_low_from_false p hp (p.dwell - 1) (p.dwell - 1)]
  refine ⟨hlen, hrun, ?_⟩
  unfold canonicalCycle
  rw [schmitt_switches_append, hhalf1, hsw1, hsw2]

theorem schmitt_stateless_collapse (p : SchmittParams)
    (hadj : p.thetaHigh = p.thetaLow + 1) (hd1 : p.dwell = 1) (w : List Int) :
    schmittOutputs p { mode := false, cooldown := 0 } w =
      schmittOutputs p { mode := true, cooldown := 0 } w := by
  cases w with
  | nil => rfl
  | cons x xs =>
    have hsame : schmittStep p { mode := false, cooldown := 0 } x =
        schmittStep p { mode := true, cooldown := 0 } x := by
      dsimp only [schmittStep]
      rw [hd1]
      cases hhi : intLeB p.thetaHigh x with
      | true =>
        have hx : p.thetaLow < x := by
          have h1 := ile_of_intLeB_true hhi
          rw [hadj] at h1
          exact h1
        rw [intLeB_false_of_lt hx]
      | false =>
        have hlt : x < p.thetaHigh := ilt_of_intLeB_false hhi
        have hle : x ≤ p.thetaLow := by
          rw [hadj] at hlt
          have hf : intLtB p.thetaLow x = false := by
            cases hc : intLtB p.thetaLow x with
            | false => rfl
            | true =>
              have h1 := ilt_of_intLtB_true hc
              exact False.elim (ilt_irrefl x (ilt_of_lt_of_le hlt h1))
          exact ile_of_intLtB_false hf
        rw [intLeB_true_of_le hle]
    dsimp only [schmittOutputs]
    rw [hsame]

theorem schmitt_states_distinguishable_same_mode (p : SchmittParams) (hp : ValidParams p)
    (m : Bool) (c1 c2 : Nat) (hlt : c1 < c2) (hc2 : c2 < p.dwell) :
    ∃ w : List Int, w.length = c1 + 1 ∧
      schmittOutputs p { mode := m, cooldown := c1 } w ≠
      schmittOutputs p { mode := m, cooldown := c2 } w := by
  have _ : c2 < p.dwell := hc2
  cases m with
  | false =>
    let w := List.replicate c1 p.thetaLow ++ [p.thetaHigh]
    refine ⟨w, ?_, ?_⟩
    · rw [list_len_append, list_len_replicate]; rfl
    · intro heq
      rw [schmitt_outputs_append, schmitt_outputs_append] at heq
      have hr1 := schmitt_run_replicate_low_from_false p hp c1 c1
      have hr2 := schmitt_run_replicate_low_from_false p hp c2 c1
      rw [hr1, hr2, Nat.sub_self] at heq
      have hpos : 0 < c2 - c1 := nsub_pos_of_lt hlt
      cases hd : c2 - c1 with
      | zero => rw [hd] at hpos; exact Nat.lt_irrefl 0 hpos
      | succ k =>
        rw [hd] at heq
        have hidx := congrArg (fun bs => listGetBool bs c1) heq
        have hl1 : (schmittOutputs p { mode := false, cooldown := c1 } (List.replicate c1 p.thetaLow)).length = c1 := by
          rw [schmitt_outputs_length, list_len_replicate]
        have hl2 : (schmittOutputs p { mode := false, cooldown := c2 } (List.replicate c1 p.thetaLow)).length = c1 := by
          rw [schmitt_outputs_length, list_len_replicate]
        have hget1 : listGetBool (schmittOutputs p { mode := false, cooldown := c1 } (List.replicate c1 p.thetaLow) ++
            schmittOutputs p { mode := false, cooldown := 0 } [p.thetaHigh]) c1 = true := by
          rw [listGetBool_append_at _ _ c1 hl1]
          dsimp only [schmittOutputs, schmittStep, listGetBool]
          rw [intLeB_true_of_le (ile_refl p.thetaHigh)]
        have hget2 : listGetBool (schmittOutputs p { mode := false, cooldown := c2 } (List.replicate c1 p.thetaLow) ++
            schmittOutputs p { mode := false, cooldown := k + 1 } [p.thetaHigh]) c1 = false := by
          rw [listGetBool_append_at _ _ c1 hl2]
          rfl
        rw [hget1, hget2] at hidx
        cases hidx
  | true =>
    let w := List.replicate c1 p.thetaHigh ++ [p.thetaLow]
    refine ⟨w, ?_, ?_⟩
    · rw [list_len_append, list_len_replicate]; rfl
    · intro heq
      rw [schmitt_outputs_append, schmitt_outputs_append] at heq
      have hr1 := schmitt_run_replicate_high_from_true p hp c1 c1
      have hr2 := schmitt_run_replicate_high_from_true p hp c2 c1
      rw [hr1, hr2, Nat.sub_self] at heq
      have hpos : 0 < c2 - c1 := nsub_pos_of_lt hlt
      cases hd : c2 - c1 with
      | zero => rw [hd] at hpos; exact Nat.lt_irrefl 0 hpos
      | succ k =>
        rw [hd] at heq
        have hidx := congrArg (fun bs => listGetBool bs c1) heq
        have hl1 : (schmittOutputs p { mode := true, cooldown := c1 } (List.replicate c1 p.thetaHigh)).length = c1 := by
          rw [schmitt_outputs_length, list_len_replicate]
        have hl2 : (schmittOutputs p { mode := true, cooldown := c2 } (List.replicate c1 p.thetaHigh)).length = c1 := by
          rw [schmitt_outputs_length, list_len_replicate]
        have hget1 : listGetBool (schmittOutputs p { mode := true, cooldown := c1 } (List.replicate c1 p.thetaHigh) ++
            schmittOutputs p { mode := true, cooldown := 0 } [p.thetaLow]) c1 = false := by
          rw [listGetBool_append_at _ _ c1 hl1]
          dsimp only [schmittOutputs, schmittStep, listGetBool]
          rw [intLeB_true_of_le (ile_refl p.thetaLow)]
        have hget2 : listGetBool (schmittOutputs p { mode := true, cooldown := c2 } (List.replicate c1 p.thetaHigh) ++
            schmittOutputs p { mode := true, cooldown := k + 1 } [p.thetaLow]) c1 = true := by
          rw [listGetBool_append_at _ _ c1 hl2]
          rfl
        rw [hget1, hget2] at hidx
        cases hidx

theorem schmitt_states_distinguishable_diff_mode (p : SchmittParams) (hp : ValidParams p)
    (hnondeg : p.thetaLow + 1 < p.thetaHigh ∨ 2 ≤ p.dwell) (c1 c2 : Nat) :
    ∃ w : List Int, w.length ≤ p.dwell ∧
      schmittOutputs p { mode := false, cooldown := c1 } w ≠
      schmittOutputs p { mode := true, cooldown := c2 } w := by
  cases hnondeg with
  | inl hband =>
    refine ⟨[p.thetaLow + 1], hp.2, ?_⟩
    have hlo : p.thetaLow < p.thetaLow + 1 := ile_refl (p.thetaLow + 1)
    have h1 := (schmitt_deadband_step_invariant p { mode := false, cooldown := c1 } (p.thetaLow + 1) hlo hband).2
    have h2 := (schmitt_deadband_step_invariant p { mode := true, cooldown := c2 } (p.thetaLow + 1) hlo hband).2
    intro heq
    dsimp only [schmittOutputs] at heq
    rw [h1, h2] at heq
    cases heq
  | inr hd2 =>
    cases c1 with
    | succ k1 =>
      refine ⟨[p.thetaHigh], hp.2, ?_⟩
      intro heq
      dsimp only [schmittOutputs, schmittStep] at heq
      cases c2 with
      | succ k2 =>
        dsimp only at heq
        cases heq
      | zero =>
        dsimp only at heq
        rw [intLeB_false_of_lt hp.1] at heq
        cases heq
    | zero =>
      cases c2 with
      | succ k2 =>
        refine ⟨[p.thetaLow], hp.2, ?_⟩
        intro heq
        dsimp only [schmittOutputs, schmittStep] at heq
        rw [intLeB_false_of_lt hp.1] at heq
        cases heq
      | zero =>
        refine ⟨[p.thetaLow, p.thetaHigh], hd2, ?_⟩
        intro heq
        dsimp only [schmittOutputs, schmittStep] at heq
        rw [intLeB_false_of_lt hp.1, intLeB_true_of_le (ile_refl p.thetaLow)] at heq
        dsimp only at heq
        have hdsub : ∃ r, p.dwell - 1 = r + 1 := by
          obtain ⟨r, hr⟩ := Nat.le.dest hd2
          refine ⟨r, ?_⟩
          rw [← hr, Nat.add_comm 2 r]
          change (r + 1) + 1 - 1 = r + 1
          exact nadd_sub_cancel (r + 1) 1
        obtain ⟨r, hr⟩ := hdsub
        rw [hr, intLeB_true_of_le (ile_refl p.thetaHigh)] at heq
        cases heq

theorem schmitt_myhill_nerode_minimal (p : SchmittParams) (hp : ValidParams p)
    (hnondeg : p.thetaLow + 1 < p.thetaHigh ∨ 2 ≤ p.dwell)
    (s1 s2 : SchmittState) (hs1 : s1.cooldown < p.dwell) (hs2 : s2.cooldown < p.dwell)
    (hne : s1 ≠ s2) :
    ∃ w : List Int, w.length ≤ p.dwell ∧
      schmittOutputs p s1 w ≠ schmittOutputs p s2 w := by
  cases s1 with
  | mk m1 c1 =>
    cases s2 with
    | mk m2 c2 =>
      cases m1 with
      | false =>
        cases m2 with
        | false =>
          cases Nat.lt_or_ge c1 c2 with
          | inl hlt =>
            obtain ⟨w, hlen, hsep⟩ := schmitt_states_distinguishable_same_mode p hp false c1 c2 hlt hs2
            exact ⟨w, Nat.le_trans (Nat.le_of_eq hlen) (Nat.le_trans hlt (Nat.le_of_lt hs2)), hsep⟩
          | inr hge =>
            cases Nat.lt_or_ge c2 c1 with
            | inl hlt =>
              obtain ⟨w, hlen, hsep⟩ := schmitt_states_distinguishable_same_mode p hp false c2 c1 hlt hs1
              exact ⟨w, Nat.le_trans (Nat.le_of_eq hlen) (Nat.le_trans hlt (Nat.le_of_lt hs1)),
                fun h => hsep h.symm⟩
            | inr hge2 =>
              have hc : c1 = c2 := Nat.le_antisymm hge2 hge
              rw [hc] at hne
              exact False.elim (hne rfl)
        | true => exact schmitt_states_distinguishable_diff_mode p hp hnondeg c1 c2
      | true =>
        cases m2 with
        | false =>
          obtain ⟨w, hlen, hsep⟩ := schmitt_states_distinguishable_diff_mode p hp hnondeg c2 c1
          exact ⟨w, hlen, fun h => hsep h.symm⟩
        | true =>
          cases Nat.lt_or_ge c1 c2 with
          | inl hlt =>
            obtain ⟨w, hlen, hsep⟩ := schmitt_states_distinguishable_same_mode p hp true c1 c2 hlt hs2
            exact ⟨w, Nat.le_trans (Nat.le_of_eq hlen) (Nat.le_trans hlt (Nat.le_of_lt hs2)), hsep⟩
          | inr hge =>
            cases Nat.lt_or_ge c2 c1 with
            | inl hlt =>
              obtain ⟨w, hlen, hsep⟩ := schmitt_states_distinguishable_same_mode p hp true c2 c1 hlt hs1
              exact ⟨w, Nat.le_trans (Nat.le_of_eq hlen) (Nat.le_trans hlt (Nat.le_of_lt hs1)),
                fun h => hsep h.symm⟩
            | inr hge2 =>
              have hc : c1 = c2 := Nat.le_antisymm hge2 hge
              rw [hc] at hne
              exact False.elim (hne rfl)

/--
Constructive bounded separating-word finder for two Schmitt-PAC guards.
Returns `none` iff parameters are equal, and otherwise returns a witness trace
of length `≤ min(p1.dwell, p2.dwell) + 1`.
-/
def findSeparator (p1 p2 : SchmittParams) : Option (List Int) :=
  match intLtB p1.thetaHigh p2.thetaHigh with
  | true => some [p1.thetaHigh]
  | false =>
    match intLtB p2.thetaHigh p1.thetaHigh with
    | true => some [p2.thetaHigh]
    | false =>
      match Nat.blt p1.dwell p2.dwell with
      | true => some (List.replicate p1.dwell p1.thetaHigh ++ [intMin p1.thetaLow p2.thetaLow])
      | false =>
        match Nat.blt p2.dwell p1.dwell with
        | true => some (List.replicate p2.dwell p2.thetaHigh ++ [intMin p1.thetaLow p2.thetaLow])
        | false =>
          match intLtB p1.thetaLow p2.thetaLow with
          | true => some (List.replicate p1.dwell p1.thetaHigh ++ [p2.thetaLow])
          | false =>
            match intLtB p2.thetaLow p1.thetaLow with
            | true => some (List.replicate p1.dwell p1.thetaHigh ++ [p1.thetaLow])
            | false => none

/-- Finite suite of six canonical bounded witness traces deciding Schmitt-PAC equivalence. -/
def canonicalWitnesses (p1 p2 : SchmittParams) : List (List Int) :=
  let loMin := intMin p1.thetaLow p2.thetaLow
  [ [p1.thetaHigh]
  , [p2.thetaHigh]
  , List.replicate p1.dwell p1.thetaHigh ++ [loMin]
  , List.replicate p2.dwell p2.thetaHigh ++ [loMin]
  , List.replicate p1.dwell p1.thetaHigh ++ [p2.thetaLow]
  , List.replicate p1.dwell p1.thetaHigh ++ [p1.thetaLow] ]

private theorem schmitt_run_replicate_high_init (p : SchmittParams) (hp : ValidParams p)
    (n : Nat) (hn : 1 ≤ n) :
    schmittRun p SchmittState.init (List.replicate n p.thetaHigh) =
      { mode := true, cooldown := (p.dwell - 1) - (n - 1) } := by
  cases n with
  | zero => exact False.elim (Nat.not_succ_le_zero 0 hn)
  | succ n' =>
    dsimp only [List.replicate, schmittRun, SchmittState.init]
    have hstep : schmittStep p { mode := false, cooldown := 0 } p.thetaHigh =
        { mode := true, cooldown := p.dwell - 1 } := by
      dsimp only [schmittStep]
      rw [intLeB_true_of_le (ile_refl p.thetaHigh)]
    rw [hstep, schmitt_run_replicate_high_from_true p hp (p.dwell - 1) n', nadd_sub_cancel]

private theorem traceOutputs_sep_dwell (p1 p2 : SchmittParams)
    (hp1 : ValidParams p1) (hp2 : ValidParams p2)
    (hhi : p1.thetaHigh = p2.thetaHigh) (hd : p1.dwell < p2.dwell) :
    traceOutputs p1 (List.replicate p1.dwell p1.thetaHigh ++ [intMin p1.thetaLow p2.thetaLow]) ≠
      traceOutputs p2 (List.replicate p1.dwell p1.thetaHigh ++ [intMin p1.thetaLow p2.thetaLow]) := by
  intro heq
  unfold traceOutputs at heq
  rw [schmitt_outputs_append, schmitt_outputs_append] at heq
  have hr1 := schmitt_run_replicate_high_init p1 hp1 p1.dwell hp1.2
  rw [Nat.sub_self] at hr1
  have hr2 : schmittRun p2 SchmittState.init (List.replicate p1.dwell p1.thetaHigh) =
      { mode := true, cooldown := (p2.dwell - 1) - (p1.dwell - 1) } := by
    rw [hhi]
    exact schmitt_run_replicate_high_init p2 hp2 p1.dwell hp1.2
  rw [hr1, hr2] at heq
  have hpos : 0 < (p2.dwell - 1) - (p1.dwell - 1) := by
    have hlt' : p1.dwell - 1 < p2.dwell - 1 := by
      have h1 : p1.dwell - 1 + 1 < p2.dwell - 1 + 1 := by
        rw [nsub_add_cancel hp1.2, nsub_add_cancel hp2.2]
        exact hd
      exact Nat.le_of_succ_le_succ h1
    exact nsub_pos_of_lt hlt'
  cases hcd : (p2.dwell - 1) - (p1.dwell - 1) with
  | zero => rw [hcd] at hpos; exact Nat.lt_irrefl 0 hpos
  | succ k =>
    rw [hcd] at heq
    have hidx := congrArg (fun bs => listGetBool bs p1.dwell) heq
    have hl1 : (schmittOutputs p1 SchmittState.init (List.replicate p1.dwell p1.thetaHigh)).length = p1.dwell := by
      rw [schmitt_outputs_length, list_len_replicate]
    have hl2 : (schmittOutputs p2 SchmittState.init (List.replicate p1.dwell p1.thetaHigh)).length = p1.dwell := by
      rw [schmitt_outputs_length, list_len_replicate]
    have hg1 : listGetBool (schmittOutputs p1 SchmittState.init (List.replicate p1.dwell p1.thetaHigh) ++
        schmittOutputs p1 { mode := true, cooldown := 0 } [intMin p1.thetaLow p2.thetaLow]) p1.dwell = false := by
      rw [listGetBool_append_at _ _ p1.dwell hl1]
      dsimp only [schmittOutputs, schmittStep, listGetBool]
      rw [intLeB_true_of_le (intMin_le_left p1.thetaLow p2.thetaLow)]
    have hg2 : listGetBool (schmittOutputs p2 SchmittState.init (List.replicate p1.dwell p1.thetaHigh) ++
        schmittOutputs p2 { mode := true, cooldown := k + 1 } [intMin p1.thetaLow p2.thetaLow]) p1.dwell = true := by
      rw [listGetBool_append_at _ _ p1.dwell hl2]
      rfl
    rw [hg1, hg2] at hidx
    cases hidx

private theorem traceOutputs_sep_low (p1 p2 : SchmittParams)
    (hp1 : ValidParams p1) (hp2 : ValidParams p2)
    (hhi : p1.thetaHigh = p2.thetaHigh) (hd : p1.dwell = p2.dwell)
    (hlo : p1.thetaLow < p2.thetaLow) :
    traceOutputs p1 (List.replicate p1.dwell p1.thetaHigh ++ [p2.thetaLow]) ≠
      traceOutputs p2 (List.replicate p1.dwell p1.thetaHigh ++ [p2.thetaLow]) := by
  intro heq
  unfold traceOutputs at heq
  rw [schmitt_outputs_append, schmitt_outputs_append] at heq
  have hr1 := schmitt_run_replicate_high_init p1 hp1 p1.dwell hp1.2
  rw [Nat.sub_self] at hr1
  have hr2 : schmittRun p2 SchmittState.init (List.replicate p1.dwell p1.thetaHigh) =
      { mode := true, cooldown := 0 } := by
    rw [hhi, hd]
    have h := schmitt_run_replicate_high_init p2 hp2 p2.dwell hp2.2
    rw [Nat.sub_self] at h
    exact h
  rw [hr1, hr2] at heq
  have hidx := congrArg (fun bs => listGetBool bs p1.dwell) heq
  have hl1 : (schmittOutputs p1 SchmittState.init (List.replicate p1.dwell p1.thetaHigh)).length = p1.dwell := by
    rw [schmitt_outputs_length, list_len_replicate]
  have hl2 : (schmittOutputs p2 SchmittState.init (List.replicate p1.dwell p1.thetaHigh)).length = p1.dwell := by
    rw [schmitt_outputs_length, list_len_replicate]
  have hg1 : listGetBool (schmittOutputs p1 SchmittState.init (List.replicate p1.dwell p1.thetaHigh) ++
      schmittOutputs p1 { mode := true, cooldown := 0 } [p2.thetaLow]) p1.dwell = true := by
    rw [listGetBool_append_at _ _ p1.dwell hl1]
    dsimp only [schmittOutputs, schmittStep, listGetBool]
    rw [intLeB_false_of_lt hlo]
  have hg2 : listGetBool (schmittOutputs p2 SchmittState.init (List.replicate p1.dwell p1.thetaHigh) ++
      schmittOutputs p2 { mode := true, cooldown := 0 } [p2.thetaLow]) p1.dwell = false := by
    rw [listGetBool_append_at _ _ p1.dwell hl2]
    dsimp only [schmittOutputs, schmittStep, listGetBool]
    rw [intLeB_true_of_le (ile_refl p2.thetaLow)]
  rw [hg1, hg2] at hidx
  cases hidx

theorem schmitt_separator_sound (p1 p2 : SchmittParams)
    (hp1 : ValidParams p1) (hp2 : ValidParams p2) (w : List Int)
    (hfind : findSeparator p1 p2 = some w) :
    traceOutputs p1 w ≠ traceOutputs p2 w ∧ w.length ≤ natMin p1.dwell p2.dwell + 1 := by
  unfold findSeparator at hfind
  cases h1 : intLtB p1.thetaHigh p2.thetaHigh with
  | true =>
    rw [h1] at hfind
    cases hfind
    refine ⟨?_, nle_add_left (natMin p1.dwell p2.dwell) 1⟩
    intro heq
    dsimp only [traceOutputs, schmittOutputs, SchmittState.init, schmittStep] at heq
    rw [intLeB_true_of_le (ile_refl p1.thetaHigh), intLeB_false_of_lt (ilt_of_intLtB_true h1)] at heq
    cases heq
  | false =>
    rw [h1] at hfind
    cases h2 : intLtB p2.thetaHigh p1.thetaHigh with
    | true =>
      rw [h2] at hfind
      cases hfind
      refine ⟨?_, nle_add_left (natMin p1.dwell p2.dwell) 1⟩
      intro heq
      dsimp only [traceOutputs, schmittOutputs, SchmittState.init, schmittStep] at heq
      rw [intLeB_false_of_lt (ilt_of_intLtB_true h2), intLeB_true_of_le (ile_refl p2.thetaHigh)] at heq
      cases heq
    | false =>
      rw [h2] at hfind
      have hhi : p1.thetaHigh = p2.thetaHigh :=
        ile_antisymm (ile_of_intLtB_false h2) (ile_of_intLtB_false h1)
      cases h3 : Nat.blt p1.dwell p2.dwell with
      | true =>
        rw [h3] at hfind
        cases hfind
        have hlt := nblt_true_lt h3
        refine ⟨traceOutputs_sep_dwell p1 p2 hp1 hp2 hhi hlt, ?_⟩
        rw [list_len_append, list_len_replicate, natMin_eq_left (Nat.le_of_lt hlt)]
        exact Nat.le_refl _
      | false =>
        rw [h3] at hfind
        cases h4 : Nat.blt p2.dwell p1.dwell with
        | true =>
          rw [h4] at hfind
          cases hfind
          have hlt := nblt_true_lt h4
          have hsep := traceOutputs_sep_dwell p2 p1 hp2 hp1 hhi.symm hlt
          have hmin : intMin p2.thetaLow p1.thetaLow = intMin p1.thetaLow p2.thetaLow := by
            unfold intMin
            cases ha : intLeB p2.thetaLow p1.thetaLow with
            | true =>
              cases hb : intLeB p1.thetaLow p2.thetaLow with
              | true => exact ile_antisymm (ile_of_intLeB_true ha) (ile_of_intLeB_true hb)
              | false => rfl
            | false =>
              have hltlo := ilt_of_intLeB_false ha
              rw [intLeB_true_of_le (ile_of_lt hltlo)]
          rw [hmin] at hsep
          refine ⟨fun h => hsep h.symm, ?_⟩
          rw [list_len_append, list_len_replicate, natMin_eq_right (Nat.le_of_lt hlt)]
          exact Nat.le_refl _
        | false =>
          rw [h4] at hfind
          have hd : p1.dwell = p2.dwell :=
            Nat.le_antisymm (nblt_false_le h4) (nblt_false_le h3)
          cases h5 : intLtB p1.thetaLow p2.thetaLow with
          | true =>
            rw [h5] at hfind
            cases hfind
            refine ⟨traceOutputs_sep_low p1 p2 hp1 hp2 hhi hd (ilt_of_intLtB_true h5), ?_⟩
            rw [list_len_append, list_len_replicate, hd, natMin_eq_left (Nat.le_refl _)]
            exact Nat.le_refl _
          | false =>
            rw [h5] at hfind
            cases h6 : intLtB p2.thetaLow p1.thetaLow with
            | true =>
              rw [h6] at hfind
              cases hfind
              have hsep := traceOutputs_sep_low p2 p1 hp2 hp1 hhi.symm hd.symm (ilt_of_intLtB_true h6)
              rw [← hd, ← hhi] at hsep
              refine ⟨fun h => hsep h.symm, ?_⟩
              rw [list_len_append, list_len_replicate, hd, natMin_eq_left (Nat.le_refl _)]
              exact Nat.le_refl _
            | false =>
              rw [h6] at hfind
              cases hfind

theorem schmitt_separator_complete (p1 p2 : SchmittParams) :
    findSeparator p1 p2 = none ↔ p1 = p2 := by
  constructor
  · intro hnone
    unfold findSeparator at hnone
    cases h1 : intLtB p1.thetaHigh p2.thetaHigh with
    | true => rw [h1] at hnone; cases hnone
    | false =>
      rw [h1] at hnone
      cases h2 : intLtB p2.thetaHigh p1.thetaHigh with
      | true => rw [h2] at hnone; cases hnone
      | false =>
        rw [h2] at hnone
        cases h3 : Nat.blt p1.dwell p2.dwell with
        | true => rw [h3] at hnone; cases hnone
        | false =>
          rw [h3] at hnone
          cases h4 : Nat.blt p2.dwell p1.dwell with
          | true => rw [h4] at hnone; cases hnone
          | false =>
            rw [h4] at hnone
            cases h5 : intLtB p1.thetaLow p2.thetaLow with
            | true => rw [h5] at hnone; cases hnone
            | false =>
              rw [h5] at hnone
              cases h6 : intLtB p2.thetaLow p1.thetaLow with
              | true => rw [h6] at hnone; cases hnone
              | false =>
                have hhi : p1.thetaHigh = p2.thetaHigh :=
                  ile_antisymm (ile_of_intLtB_false h2) (ile_of_intLtB_false h1)
                have hd : p1.dwell = p2.dwell :=
                  Nat.le_antisymm (nblt_false_le h4) (nblt_false_le h3)
                have hlo : p1.thetaLow = p2.thetaLow :=
                  ile_antisymm (ile_of_intLtB_false h6) (ile_of_intLtB_false h5)
                cases p1; cases p2
                dsimp only at hhi hd hlo
                rw [hlo, hhi, hd]
  · intro heq
    rw [heq]
    unfold findSeparator
    have hhi : intLtB p2.thetaHigh p2.thetaHigh = false := by
      cases h : intLtB p2.thetaHigh p2.thetaHigh with
      | false => rfl
      | true => exact False.elim (ilt_irrefl _ (ilt_of_intLtB_true h))
    have hlo : intLtB p2.thetaLow p2.thetaLow = false := by
      cases h : intLtB p2.thetaLow p2.thetaLow with
      | false => rfl
      | true => exact False.elim (ilt_irrefl _ (ilt_of_intLtB_true h))
    have hd : Nat.blt p2.dwell p2.dwell = false := by
      cases h : Nat.blt p2.dwell p2.dwell with
      | false => rfl
      | true => exact False.elim (Nat.lt_irrefl _ (nblt_true_lt h))
    rw [hhi, hd, hlo]

private theorem findSeparator_mem_canonical (p1 p2 : SchmittParams) (w : List Int)
    (hfind : findSeparator p1 p2 = some w) :
    w ∈ canonicalWitnesses p1 p2 := by
  unfold findSeparator at hfind
  unfold canonicalWitnesses
  cases h1 : intLtB p1.thetaHigh p2.thetaHigh with
  | true =>
    rw [h1] at hfind; cases hfind
    exact List.Mem.head _
  | false =>
    rw [h1] at hfind
    cases h2 : intLtB p2.thetaHigh p1.thetaHigh with
    | true =>
      rw [h2] at hfind; cases hfind
      exact List.Mem.tail _ (List.Mem.head _)
    | false =>
      rw [h2] at hfind
      cases h3 : Nat.blt p1.dwell p2.dwell with
      | true =>
        rw [h3] at hfind; cases hfind
        exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))
      | false =>
        rw [h3] at hfind
        cases h4 : Nat.blt p2.dwell p1.dwell with
        | true =>
          rw [h4] at hfind; cases hfind
          exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))
        | false =>
          rw [h4] at hfind
          cases h5 : intLtB p1.thetaLow p2.thetaLow with
          | true =>
            rw [h5] at hfind; cases hfind
            exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))
          | false =>
            rw [h5] at hfind
            cases h6 : intLtB p2.thetaLow p1.thetaLow with
            | true =>
              rw [h6] at hfind; cases hfind
              exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))
            | false =>
              rw [h6] at hfind; cases hfind

theorem schmitt_equiv_iff_params_eq (p1 p2 : SchmittParams)
    (hp1 : ValidParams p1) (hp2 : ValidParams p2) :
    (∀ w : List Int, traceOutputs p1 w = traceOutputs p2 w) ↔ p1 = p2 := by
  constructor
  · intro hall
    cases hsep : findSeparator p1 p2 with
    | none => exact (schmitt_separator_complete p1 p2).mp hsep
    | some w =>
      have ⟨hne, _⟩ := schmitt_separator_sound p1 p2 hp1 hp2 w hsep
      exact False.elim (hne (hall w))
  · intro heq w
    rw [heq]

theorem schmitt_order1_equiv_iff_witnesses (p1 p2 : SchmittParams)
    (hp1 : ValidParams p1) (hp2 : ValidParams p2) :
    (∀ w : List Int, traceOutputs p1 w = traceOutputs p2 w) ↔
      (∀ w : List Int, w ∈ canonicalWitnesses p1 p2 → traceOutputs p1 w = traceOutputs p2 w) := by
  constructor
  · intro hall w _
    exact hall w
  · intro hcan
    cases hsep : findSeparator p1 p2 with
    | none =>
      have heq := (schmitt_separator_complete p1 p2).mp hsep
      intro w
      rw [heq]
    | some w =>
      have ⟨hne, _⟩ := schmitt_separator_sound p1 p2 hp1 hp2 w hsep
      have hmem := findSeparator_mem_canonical p1 p2 w hsep
      exact False.elim (hne (hcan w hmem))

theorem schmitt_order1_equiv_decidable (p1 p2 : SchmittParams)
    (hp1 : ValidParams p1) (hp2 : ValidParams p2) :
    (∀ w : List Int, traceOutputs p1 w = traceOutputs p2 w) ∨
      (∃ w : List Int, w.length ≤ natMin p1.dwell p2.dwell + 1 ∧
        traceOutputs p1 w ≠ traceOutputs p2 w) := by
  cases hsep : findSeparator p1 p2 with
  | none =>
    left
    have heq := (schmitt_separator_complete p1 p2).mp hsep
    intro w
    rw [heq]
  | some w =>
    right
    have ⟨hne, hlen⟩ := schmitt_separator_sound p1 p2 hp1 hp2 w hsep
    exact ⟨w, hlen, hne⟩

/-! ## Part B.1 — Forward Differences, Polynomial Vanishing & Unipotent Corners -/

/-- Structural equality test on `Nat` (`[]` axioms). -/
def natBeq : Nat → Nat → Bool
  | 0, 0 => true
  | 0, _ + 1 => false
  | _ + 1, 0 => false
  | a + 1, b + 1 => natBeq a b

private theorem natBeq_refl (a : Nat) : natBeq a a = true := by
  induction a with
  | zero => rfl
  | succ a ih => exact ih

private theorem natBeq_eq_of_true {a b : Nat} (h : natBeq a b = true) : a = b := by
  induction a generalizing b with
  | zero =>
    cases b with
    | zero => rfl
    | succ b => cases h
  | succ a ih =>
    cases b with
    | zero => cases h
    | succ b => exact congrArg Nat.succ (ih h)

private theorem natBeq_ne_of_false {a b : Nat} (h : natBeq a b = false) : a ≠ b := by
  intro heq
  rw [heq, natBeq_refl] at h
  cases h

private theorem natBeq_false_of_ne {a b : Nat} (h : a ≠ b) : natBeq a b = false := by
  cases hb : natBeq a b with
  | false => rfl
  | true => exact False.elim (h (natBeq_eq_of_true hb))

/-- Structural finite sum on `Nat`: `∑_{j=0}^{n-1} f j`. -/
def sumNat : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | n + 1, f => sumNat n f + f n

/-- Structural finite sum on `Int`: `∑_{j=0}^{n-1} f j`. -/
def sumInt : Nat → (Nat → Int) → Int
  | 0, _ => 0
  | n + 1, f => sumInt n f + f n

/-- Structural finite product on `Int`: `∏_{j=0}^{n-1} f j`. -/
def prodInt : Nat → (Nat → Int) → Int
  | 0, _ => 1
  | n + 1, f => prodInt n f * f n

/-- Structural factorial `n!`. -/
def fact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * fact n

/-- Pascal binomial coefficient `C(n, k)`. -/
def binom : Nat → Nat → Nat
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | _ + 1, 0 => 1
  | n + 1, k + 1 => binom n k + binom n (k + 1)

/-- Structural natural exponentiation `b^e`. -/
def powNat : Nat → Nat → Nat
  | _, 0 => 1
  | b, e + 1 => powNat b e * b

/-- Structural integer exponentiation `x^e`. -/
def powInt : Int → Nat → Int
  | _, 0 => 1
  | x, e + 1 => powInt x e * x

/-- Alternating sign `(-1)^k`. -/
def altSign : Nat → Int
  | 0 => 1
  | k + 1 => -(altSign k)

/-- Geometric series `∑_{j=0}^{h-1} x^j`. -/
def geomSum (x : Int) (h : Nat) : Int :=
  sumInt h (fun j => powInt x j)

/-- First forward difference `(Δ f)(n) = f(n + 1) - f(n)`. -/
def fwdDiff (f : Nat → Int) (n : Nat) : Int :=
  f (n + 1) - f n

/-- `k`-th iterated forward difference `(Δ^k f)(n)`. -/
def fwdDiffIter : Nat → (Nat → Int) → Nat → Int
  | 0, f, n => f n
  | k + 1, f, n => fwdDiffIter k f (n + 1) - fwdDiffIter k f n

/-- Falling factorial `n^{\underline{k}} = n(n-1)⋯(n-k+1)` in `Int`. -/
def fallPow (n : Nat) : Nat → Int
  | 0 => 1
  | k + 1 => fallPow n k * ((n : Int) - (k : Int))

/-- Polynomial evaluation in Horner form: `evalPoly [c0, c1, ...] x = c0 + c1*x + ...`. -/
def evalPoly : List Int → Int → Int
  | [], _ => 0
  | c :: cs, x => c + x * evalPoly cs x

/-- Unipotent-idempotent Hensel lift `u_h(x) = 1 - (1 - x^h)^h`. -/
def unipotentLift (x : Int) (h : Nat) : Int :=
  1 - powInt (1 - powInt x h) h

private theorem sumNat_congr (n : Nat) (f g : Nat → Nat) (h : ∀ j, j < n → f j = g j) :
    sumNat n f = sumNat n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    dsimp only [sumNat]
    rw [ih (fun j hj => h j (Nat.lt_trans hj (Nat.lt_succ_self n))), h n (Nat.lt_succ_self n)]

private theorem sumNat_add (n : Nat) (f g : Nat → Nat) :
    sumNat n (fun j => f j + g j) = sumNat n f + sumNat n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    dsimp only [sumNat]
    rw [ih, Nat.add_assoc (sumNat n f), nadd_left_comm (sumNat n g) (f n), ← Nat.add_assoc]

private theorem sumNat_le_sumNat (n : Nat) (f g : Nat → Nat) (h : ∀ j, j < n → f j ≤ g j) :
    sumNat n f ≤ sumNat n g := by
  induction n with
  | zero => exact Nat.le_refl 0
  | succ n ih =>
    dsimp only [sumNat]
    exact nadd_le_add (ih (fun j hj => h j (Nat.lt_trans hj (Nat.lt_succ_self n))))
      (h n (Nat.lt_succ_self n))

private theorem sumNat_const (n c : Nat) : sumNat n (fun _ => c) = n * c := by
  induction n with
  | zero => rw [Nat.zero_mul]; rfl
  | succ n ih =>
    dsimp only [sumNat]
    rw [ih, nadd_mul, Nat.one_mul]

private theorem sumInt_congr (n : Nat) (f g : Nat → Int) (h : ∀ j, j < n → f j = g j) :
    sumInt n f = sumInt n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    dsimp only [sumInt]
    rw [ih (fun j hj => h j (Nat.lt_trans hj (Nat.lt_succ_self n))), h n (Nat.lt_succ_self n)]

private theorem sumInt_zero (n : Nat) : sumInt n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    dsimp only [sumInt]
    rw [ih, iadd_zero]

private theorem ofNat_zero : ((0 : Nat) : Int) = 0 := rfl

private theorem ofNat_one : ((1 : Nat) : Int) = 1 := rfl

private theorem iadd_left_comm (a b c : Int) : a + (b + c) = b + (a + c) := by
  rw [← iadd_assoc, iadd_comm a b, iadd_assoc]

private theorem sumInt_add (n : Nat) (f g : Nat → Int) :
    sumInt n (fun j => f j + g j) = sumInt n f + sumInt n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    dsimp only [sumInt]
    rw [ih, iadd_assoc (sumInt n f), iadd_left_comm (sumInt n g) (f n), ← iadd_assoc]

private theorem sumInt_sub (n : Nat) (f g : Nat → Int) :
    sumInt n (fun j => f j - g j) = sumInt n f - sumInt n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    dsimp only [sumInt]
    rw [ih, isub_eq_add_neg, isub_eq_add_neg, isub_eq_add_neg, ineg_add,
        iadd_assoc (sumInt n f), iadd_left_comm (-(sumInt n g)) (f n), ← iadd_assoc]

private theorem sumInt_scale (n : Nat) (c : Int) (f : Nat → Int) :
    sumInt n (fun j => c * f j) = c * sumInt n f := by
  induction n with
  | zero => dsimp only [sumInt]; rw [imul_zero]
  | succ n ih =>
    dsimp only [sumInt]
    rw [ih, imul_add]

private theorem sumInt_scale_right (n : Nat) (f : Nat → Int) (c : Int) :
    sumInt n (fun j => f j * c) = sumInt n f * c := by
  induction n with
  | zero => dsimp only [sumInt]; rw [izero_mul]
  | succ n ih =>
    dsimp only [sumInt]
    rw [ih, iadd_mul]

private theorem sumInt_succ_shift (n : Nat) (f : Nat → Int) :
    sumInt (n + 1) f = f 0 + sumInt n (fun j => f (j + 1)) := by
  induction n with
  | zero =>
    dsimp only [sumInt]
    rw [izero_add, iadd_zero]
  | succ n ih =>
    change sumInt (n + 1) f + f (n + 1) = f 0 + (sumInt n (fun j => f (j + 1)) + f (n + 1))
    rw [ih, iadd_assoc]

private theorem sumInt_swap (m n : Nat) (F : Nat → Nat → Int) :
    sumInt m (fun i => sumInt n (fun j => F i j)) =
      sumInt n (fun j => sumInt m (fun i => F i j)) := by
  induction m with
  | zero =>
    dsimp only [sumInt]
    exact (sumInt_zero n).symm
  | succ m ih =>
    dsimp only [sumInt]
    rw [ih, ← sumInt_add]

private theorem sumInt_single (n m : Nat) (hm : m < n) (f : Nat → Int)
    (hzero : ∀ j, j < n → j ≠ m → f j = 0) :
    sumInt n f = f m := by
  induction n with
  | zero => exact False.elim (Nat.not_lt_zero m hm)
  | succ n ih =>
    dsimp only [sumInt]
    cases Nat.lt_or_ge m n with
    | inl hlt =>
      have htail : f n = 0 := hzero n (Nat.lt_succ_self n) (fun heq => by
        rw [heq] at hlt
        exact Nat.lt_irrefl m hlt)
      rw [htail, iadd_zero]
      exact ih hlt (fun j hj hne => hzero j (Nat.lt_trans hj (Nat.lt_succ_self n)) hne)
    | inr hge =>
      have hmn : m = n := Nat.le_antisymm (Nat.le_of_succ_le_succ hm) hge
      have hpre : sumInt n f = 0 := by
        rw [sumInt_congr n f (fun _ => 0) (fun j hj => by
          apply hzero j (Nat.lt_trans hj (Nat.lt_succ_self n))
          intro heq
          rw [heq, hmn] at hj
          exact Nat.lt_irrefl n hj)]
        exact sumInt_zero n
      rw [hpre, izero_add, hmn]

private theorem sumInt_extend (n m : Nat) (hle : n ≤ m) (f : Nat → Int)
    (hzero : ∀ j, n ≤ j → j < m → f j = 0) :
    sumInt n f = sumInt m f := by
  obtain ⟨k, rfl⟩ := Nat.le.dest hle
  clear hle
  induction k with
  | zero => rw [Nat.add_zero]
  | succ k ih =>
    have hstep : n + (k + 1) = (n + k) + 1 := (Nat.add_assoc n k 1).symm
    rw [hstep]
    dsimp only [sumInt]
    have hz : f (n + k) = 0 := by
      have h1 : n + k < n + (k + 1) := by
        rw [hstep]
        exact Nat.lt_succ_self (n + k)
      exact hzero (n + k) (nle_add_right n k) h1
    rw [hz, iadd_zero]
    exact ih (fun j hj1 hj2 => hzero j hj1 (by
      rw [hstep]
      exact Nat.lt_trans hj2 (Nat.lt_succ_self (n + k))))

private theorem prodInt_congr (n : Nat) (f g : Nat → Int) (h : ∀ j, j < n → f j = g j) :
    prodInt n f = prodInt n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    dsimp only [prodInt]
    rw [ih (fun j hj => h j (Nat.lt_trans hj (Nat.lt_succ_self n))), h n (Nat.lt_succ_self n)]

private theorem prodInt_zero_of_mem (n m : Nat) (hm : m < n) (f : Nat → Int) (hz : f m = 0) :
    prodInt n f = 0 := by
  induction n with
  | zero => exact False.elim (Nat.not_lt_zero m hm)
  | succ n ih =>
    dsimp only [prodInt]
    cases Nat.lt_or_ge m n with
    | inl hlt => rw [ih hlt, izero_mul]
    | inr hge =>
      have hmn : m = n := Nat.le_antisymm (Nat.le_of_succ_le_succ hm) hge
      rw [← hmn, hz, imul_zero]

private theorem fact_pos (n : Nat) : 0 < fact n := by
  induction n with
  | zero => exact Nat.zero_lt_succ 0
  | succ n ih => exact nmul_pos (Nat.zero_lt_succ n) ih

private theorem binom_zero_right (n : Nat) : binom n 0 = 1 := by
  cases n with
  | zero => rfl
  | succ _ => rfl

private theorem binom_gt_zero {n k : Nat} (h : n < k) : binom n k = 0 := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => exact False.elim (Nat.lt_irrefl 0 h)
    | succ _ => rfl
  | succ n ih =>
    cases k with
    | zero => exact False.elim (Nat.not_lt_zero _ h)
    | succ k =>
      dsimp only [binom]
      have h1 : n < k := Nat.le_of_succ_le_succ h
      have h2 : n < k + 1 := Nat.lt_trans h1 (Nat.lt_succ_self k)
      rw [ih h1, ih h2]

private theorem binom_self (n : Nat) : binom n n = 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    dsimp only [binom]
    rw [ih, binom_gt_zero (Nat.lt_succ_self n)]

private theorem binom_succ_self (n : Nat) : binom (n + 1) n = n + 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change binom (n + 1) n + binom (n + 1) (n + 1) = n + 2
    rw [ih, binom_self (n + 1)]

theorem binom_mul_facts (n k : Nat) (hk : k ≤ n) :
    binom n k * (fact k * fact (n - k)) = fact n := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => rfl
    | succ _ => exact False.elim (Nat.not_succ_le_zero _ hk)
  | succ n ih =>
    cases k with
    | zero =>
      rw [binom_zero_right, Nat.one_mul]
      dsimp only [fact]
      rw [Nat.one_mul]
      rfl
    | succ k =>
      have hkn : k ≤ n := Nat.le_of_succ_le_succ hk
      cases Nat.lt_or_ge k n with
      | inr hge =>
        have heq : k = n := Nat.le_antisymm hkn hge
        rw [heq, binom_self, Nat.sub_self, Nat.one_mul]
        dsimp only [fact]
        rw [Nat.mul_one]
      | inl hlt =>
        have hk1n : k + 1 ≤ n := hlt
        have hsub : n + 1 - (k + 1) = n - k := Nat.succ_sub_succ n k
        have hsub_step : n - k = (n - (k + 1)) + 1 := by
          obtain ⟨d, hd⟩ := Nat.le.dest hk1n
          rw [← hd, Nat.add_assoc, nadd_sub_cancel_left]
          have h1 : k + (1 + d) = (k + 1) + d := (Nat.add_assoc k 1 d).symm
          rw [h1, nadd_sub_cancel_left, Nat.add_comm 1 d]
        dsimp only [binom]
        rw [hsub, nadd_mul]
        have hterm1 : binom n k * (fact (k + 1) * fact (n - k)) = (k + 1) * fact n := by
          dsimp only [fact]
          rw [nmul_assoc (k + 1) (fact k) (fact (n - k)),
              nmul_left_comm (binom n k) (k + 1), ih k hkn]
        have hterm2 : binom n (k + 1) * (fact (k + 1) * fact (n - k)) = (n - k) * fact n := by
          have hf : fact (n - k) = (n - k) * fact (n - (k + 1)) := by
            conv => lhs; rw [hsub_step]
            dsimp only [fact]
            rw [← hsub_step]
          rw [hf, nmul_left_comm (fact (k + 1)) (n - k),
              nmul_left_comm (binom n (k + 1)) (n - k), ih (k + 1) hk1n]
        rw [hterm1, hterm2, ← nadd_mul]
        have hsum : (k + 1) + (n - k) = n + 1 := by
          rw [Nat.add_comm k 1, Nat.add_assoc, Nat.add_comm k (n - k), nsub_add_cancel hkn,
              Nat.add_comm 1 n]
        rw [hsum]
        rfl

theorem sum_binom_eq_two_pow (n : Nat) :
    sumNat (n + 1) (fun k => binom n k) = powNat 2 n := by
  have hshift : ∀ m (f : Nat → Nat), sumNat (m + 1) f = f 0 + sumNat m (fun j => f (j + 1)) := by
    intro m f
    induction m with
    | zero => dsimp only [sumNat]; rw [Nat.zero_add, Nat.add_zero]
    | succ m ihm =>
      change sumNat (m + 1) f + f (m + 1) = f 0 + (sumNat m (fun j => f (j + 1)) + f (m + 1))
      rw [ihm, Nat.add_assoc]
  induction n with
  | zero => rfl
  | succ n ih =>
    have hsplit : sumNat (n + 2) (fun k => binom (n + 1) k) =
        1 + sumNat n (fun k => binom n k + binom n (k + 1)) + 1 := by
      have hlast : sumNat (n + 2) (fun k => binom (n + 1) k) =
          sumNat (n + 1) (fun k => binom (n + 1) k) + binom (n + 1) (n + 1) := rfl
      rw [hlast, binom_self, hshift n (fun k => binom (n + 1) k), binom_zero_right]
      rfl
    rw [hsplit, sumNat_add]
    have h1 : sumNat n (fun k => binom n k) + 1 = sumNat (n + 1) (fun k => binom n k) := by
      change sumNat n (fun k => binom n k) + 1 = sumNat n (fun k => binom n k) + binom n n
      rw [binom_self]
    have h2 : 1 + sumNat n (fun k => binom n (k + 1)) = sumNat (n + 1) (fun k => binom n k) := by
      rw [hshift n (fun k => binom n k), binom_zero_right]
    have hrearr : 1 + (sumNat n (fun k => binom n k) + sumNat n (fun k => binom n (k + 1))) + 1 =
        (sumNat n (fun k => binom n k) + 1) + (1 + sumNat n (fun k => binom n (k + 1))) := by
      rw [Nat.add_assoc 1, Nat.add_comm 1 (((sumNat n fun k => binom n k) + sumNat n fun k => binom n (k + 1)) + 1),
          Nat.add_assoc ((sumNat n fun k => binom n k) + sumNat n fun k => binom n (k + 1)) 1 1,
          Nat.add_assoc (sumNat n fun k => binom n k),
          Nat.add_comm (sumNat n fun k => binom n (k + 1)) (1 + 1),
          ← Nat.add_assoc (sumNat n fun k => binom n k),
          ← Nat.add_assoc (sumNat n fun k => binom n k) 1 1,
          Nat.add_assoc ((sumNat n fun k => binom n k) + 1) 1]
    rw [hrearr, h1, h2, ih]
    dsimp only [powNat]
    rw [Nat.mul_succ, Nat.mul_one]

private theorem altSign_mul_self (k : Nat) : altSign k * altSign k = 1 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    dsimp only [altSign]
    rw [ineg_mul, imul_neg, ineg_neg, ih]

private theorem powInt_add (x : Int) (a b : Nat) :
    powInt x (a + b) = powInt x a * powInt x b := by
  induction b with
  | zero => rw [Nat.add_zero]; dsimp only [powInt]; rw [imul_one]
  | succ b ih =>
    rw [Nat.add_succ]
    dsimp only [powInt]
    rw [ih, imul_assoc]

private theorem powInt_mul_base (x y : Int) (n : Nat) :
    powInt (x * y) n = powInt x n * powInt y n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    dsimp only [powInt]
    rw [ih, imul_assoc, ← imul_assoc (powInt y n) x y, imul_comm (powInt y n) x,
        imul_assoc x (powInt y n) y, ← imul_assoc]

private theorem one_sub_powInt_eq_geomSum (x : Int) (h : Nat) :
    1 - powInt x h = (1 - x) * geomSum x h := by
  induction h with
  | zero =>
    dsimp only [powInt, geomSum, sumInt]
    rw [isub_self, imul_zero]
  | succ h ih =>
    change 1 - powInt x h * x = (1 - x) * (geomSum x h + powInt x h)
    rw [imul_add, ← ih, isub_mul, ione_mul, isub_eq_add_neg, isub_eq_add_neg, isub_eq_add_neg,
        iadd_assoc 1 (-(powInt x h)), ← iadd_assoc (-(powInt x h)) (powInt x h),
        iadd_comm (-(powInt x h)) (powInt x h), iadd_neg_cancel, izero_add, imul_comm x (powInt x h)]

private theorem fwdDiffIter_shift (k : Nat) (f : Nat → Int) (n : Nat) :
    fwdDiffIter (k + 1) f n = fwdDiffIter k (fwdDiff f) n := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
    change fwdDiffIter (k + 1) f (n + 1) - fwdDiffIter (k + 1) f n =
      fwdDiffIter k (fwdDiff f) (n + 1) - fwdDiffIter k (fwdDiff f) n
    rw [ih (n + 1), ih n]

theorem fwdDiffIter_congr (k : Nat) (f g : Nat → Int) (n : Nat)
    (h : ∀ j, j ≤ k → f (n + j) = g (n + j)) :
    fwdDiffIter k f n = fwdDiffIter k g n := by
  induction k generalizing n with
  | zero =>
    dsimp only [fwdDiffIter]
    have h0 := h 0 (Nat.le_refl 0)
    rw [Nat.add_zero] at h0
    exact h0
  | succ k ih =>
    dsimp only [fwdDiffIter]
    have hL : fwdDiffIter k f (n + 1) = fwdDiffIter k g (n + 1) := by
      apply ih (n + 1)
      intro j hj
      have hj' : j + 1 ≤ k + 1 := Nat.succ_le_succ hj
      have heq := h (j + 1) hj'
      have ha : n + (j + 1) = n + 1 + j := by
        rw [Nat.add_comm j 1, ← Nat.add_assoc]
      rw [ha] at heq
      exact heq
    have hR : fwdDiffIter k f n = fwdDiffIter k g n := by
      apply ih n
      intro j hj
      exact h j (Nat.le_succ_of_le hj)
    rw [hL, hR]

theorem fwdDiffIter_add (k : Nat) (f g : Nat → Int) (n : Nat) :
    fwdDiffIter k (fun m => f m + g m) n = fwdDiffIter k f n + fwdDiffIter k g n := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
    dsimp only [fwdDiffIter]
    rw [ih (n + 1), ih n, isub_eq_add_neg, isub_eq_add_neg, isub_eq_add_neg, ineg_add,
        iadd_assoc (fwdDiffIter k f (n + 1)),
        iadd_left_comm (fwdDiffIter k g (n + 1)) (-(fwdDiffIter k f n)),
        ← iadd_assoc]

theorem fwdDiffIter_scale (k : Nat) (c : Int) (f : Nat → Int) (n : Nat) :
    fwdDiffIter k (fun m => c * f m) n = c * fwdDiffIter k f n := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
    dsimp only [fwdDiffIter]
    rw [ih (n + 1), ih n, imul_sub]

private theorem fwdDiffIter_sum (k m : Nat) (F : Nat → Nat → Int) (n : Nat) :
    fwdDiffIter k (fun t => sumInt m (fun j => F j t)) n =
      sumInt m (fun j => fwdDiffIter k (F j) n) := by
  induction m with
  | zero =>
    dsimp only [sumInt]
    induction k generalizing n with
    | zero => rfl
    | succ k ihk =>
      dsimp only [fwdDiffIter]
      rw [ihk (n + 1), ihk n, isub_self]
  | succ m ihm =>
    dsimp only [sumInt]
    rw [fwdDiffIter_add, ihm]

theorem fwdDiff_mul (f g : Nat → Int) (n : Nat) :
    fwdDiff (fun m => f m * g m) n =
      f (n + 1) * fwdDiff g n + fwdDiff f n * g n := by
  dsimp only [fwdDiff]
  rw [imul_sub, isub_mul, isub_eq_add_neg, isub_eq_add_neg, isub_eq_add_neg,
      iadd_assoc (f (n + 1) * g (n + 1)),
      ← iadd_assoc (-(f (n + 1) * g n)) (f (n + 1) * g n),
      iadd_comm (-(f (n + 1) * g n)) (f (n + 1) * g n),
      iadd_neg_cancel, izero_add]

theorem fwdDiffIter_binomial (k : Nat) (f : Nat → Int) (n : Nat) :
    fwdDiffIter k f n =
      sumInt (k + 1) (fun j => altSign (k - j) * ((binom k j : Nat) : Int) * f (n + j)) := by
  induction k generalizing n with
  | zero =>
    dsimp only [fwdDiffIter, sumInt, binom]
    rw [izero_add, Nat.sub_zero, ofNat_one]
    dsimp only [altSign]
    rw [ione_mul, ione_mul, Nat.add_zero]
  | succ k ih =>
    dsimp only [fwdDiffIter]
    rw [ih (n + 1), ih n]
    have hL : sumInt (k + 1) (fun j => altSign (k - j) * ((binom k j : Nat) : Int) * f (n + 1 + j)) =
        sumInt (k + 2) (fun j => match j with
          | 0 => 0
          | j' + 1 => altSign (k - j') * ((binom k j' : Nat) : Int) * f (n + (j' + 1))) := by
      rw [sumInt_succ_shift (k + 1), izero_add]
      apply sumInt_congr
      intro j _
      have ha : n + 1 + j = n + (j + 1) := by rw [Nat.add_assoc, Nat.add_comm 1 j]
      rw [ha]
    have hR : sumInt (k + 1) (fun j => altSign (k - j) * ((binom k j : Nat) : Int) * f (n + j)) =
        sumInt (k + 2) (fun j => match Nat.ble j k with
          | true => altSign (k - j) * ((binom k j : Nat) : Int) * f (n + j)
          | false => 0) := by
      change sumInt (k + 1) (fun j => altSign (k - j) * ((binom k j : Nat) : Int) * f (n + j)) =
        sumInt (k + 1) (fun j => match Nat.ble j k with
          | true => altSign (k - j) * ((binom k j : Nat) : Int) * f (n + j)
          | false => 0) +
        (match Nat.ble (k + 1) k with
          | true => altSign (k - (k + 1)) * ((binom k (k + 1) : Nat) : Int) * f (n + (k + 1))
          | false => 0)
      have hgt : Nat.ble (k + 1) k = false := by
        cases h : Nat.ble (k + 1) k with
        | false => rfl
        | true => exact False.elim (Nat.lt_irrefl k (nble_true_le h))
      rw [hgt]
      dsimp only
      rw [iadd_zero]
      apply sumInt_congr
      intro j hj
      have hle : Nat.ble j k = true := Nat.ble_eq_true_of_le (Nat.le_of_succ_le_succ hj)
      rw [hle]
    rw [hL, hR, ← sumInt_sub]
    apply sumInt_congr
    intro j hj
    cases j with
    | zero =>
      dsimp only
      have h0 : Nat.ble 0 k = true := Nat.ble_eq_true_of_le (Nat.zero_le k)
      rw [h0, Nat.sub_zero, Nat.sub_zero, binom_zero_right, binom_zero_right]
      dsimp only [altSign]
      rw [isub_eq_add_neg, izero_add, ineg_mul, ineg_mul]
    | succ j' =>
      have hj'k : j' ≤ k := Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ hj)
      rw [Nat.succ_sub_succ]
      cases Nat.lt_or_ge j' k with
      | inr hge =>
        have heq : j' = k := Nat.le_antisymm hj'k hge
        rw [heq]
        have hf : Nat.ble (k + 1) k = false := by
          cases h : Nat.ble (k + 1) k with
          | false => rfl
          | true => exact False.elim (Nat.lt_irrefl k (nble_true_le h))
        rw [hf]
        dsimp only
        rw [isub_eq_add_neg]
        change altSign (k - k) * ((binom k k : Nat) : Int) * f (n + (k + 1)) + 0 =
          altSign (k - k) * ((binom (k + 1) (k + 1) : Nat) : Int) * f (n + (k + 1))
        rw [iadd_zero, binom_self, binom_self]
      | inl hlt =>
        have ht : Nat.ble (j' + 1) k = true := Nat.ble_eq_true_of_le hlt
        rw [ht]
        dsimp only
        have hsub : k - j' = (k - (j' + 1)) + 1 := by
          obtain ⟨d, hd⟩ := Nat.le.dest hlt
          have ha : j'.succ + d = j' + (d + 1) := by rw [Nat.succ_add, Nat.add_succ]
          rw [← hd, nadd_sub_cancel_left, ha, nadd_sub_cancel_left]
        dsimp only [binom]
        rw [ofNat_add, imul_add, iadd_mul]
        have hsign : -(altSign (k - (j' + 1))) = altSign (k - j') := by
          rw [hsub]
          rfl
        rw [isub_eq_add_neg, ← ineg_mul, ← ineg_mul, hsign]

private theorem fallPow_succ_base (n k : Nat) :
    fallPow (n + 1) (k + 1) = ((n + 1 : Nat) : Int) * fallPow n k := by
  induction k with
  | zero =>
    dsimp only [fallPow]
    rw [ione_mul, imul_one, isub_eq_add_neg]
    change ((n + 1 : Nat) : Int) + 0 = ((n + 1 : Nat) : Int)
    exact iadd_zero _
  | succ k ih =>
    change fallPow (n + 1) (k + 1) * (((n + 1 : Nat) : Int) - ((k + 1 : Nat) : Int)) =
      ((n + 1 : Nat) : Int) * (fallPow n k * ((n : Int) - (k : Int)))
    rw [ih, imul_assoc]
    have hdiff : ((n + 1 : Nat) : Int) - ((k + 1 : Nat) : Int) = (n : Int) - (k : Int) := by
      rw [ofNat_add, ofNat_add, ofNat_one, isub_eq_add_neg, ineg_add,
          ← iadd_assoc, iadd_assoc (n : Int) 1 (-(k : Int)), iadd_comm (1 : Int) (-(k : Int)),
          ← iadd_assoc (n : Int) (-(k : Int)) 1, iadd_assoc _ 1 (-1),
          iadd_neg_cancel, iadd_zero, ← isub_eq_add_neg]
    rw [hdiff]

theorem fwdDiff_fallPow (k n : Nat) :
    fwdDiff (fun m => fallPow m (k + 1)) n = ((k + 1 : Nat) : Int) * fallPow n k := by
  dsimp only [fwdDiff]
  rw [fallPow_succ_base]
  dsimp only [fallPow]
  rw [imul_comm (fallPow n k), ← isub_mul]
  have hdiff : ((n + 1 : Nat) : Int) - ((n : Int) - (k : Int)) = ((k + 1 : Nat) : Int) := by
    rw [ofNat_add, ofNat_one, isub_eq_add_neg, isub_eq_add_neg, ineg_add, ineg_neg,
        iadd_assoc (n : Int) 1, iadd_comm (1 : Int), ← iadd_assoc (n : Int),
        ← iadd_assoc (n : Int) (-(n : Int)), iadd_neg_cancel, izero_add, ofNat_add, ofNat_one]
  rw [hdiff]

theorem fwdDiffIter_fallPow_self (d n : Nat) :
    fwdDiffIter d (fun m => fallPow m d) n = ((fact d : Nat) : Int) := by
  induction d generalizing n with
  | zero => rfl
  | succ d ih =>
    rw [fwdDiffIter_shift]
    have hcongr := fwdDiffIter_congr d (fwdDiff (fun m => fallPow m (d + 1)))
      (fun m => ((d + 1 : Nat) : Int) * fallPow m d) n (fun j _ => fwdDiff_fallPow d (n + j))
    rw [hcongr, fwdDiffIter_scale, ih n, ← ofNat_mul]
    rfl

theorem fwdDiffIter_fallPow_vanish (d k n : Nat) (h : d < k) :
    fwdDiffIter k (fun m => fallPow m d) n = 0 := by
  obtain ⟨r, hr⟩ := Nat.le.dest h
  rw [← hr]
  clear hr h
  induction r generalizing n with
  | zero =>
    rw [Nat.add_zero]
    dsimp only [fwdDiffIter]
    rw [fwdDiffIter_fallPow_self, fwdDiffIter_fallPow_self, isub_self]
  | succ r ih =>
    rw [Nat.add_succ]
    dsimp only [fwdDiffIter]
    rw [ih (n + 1), ih n, isub_self]

private theorem ipow_add_one (x : Int) (d : Nat) :
    powInt (x + 1) d = sumInt (d + 1) (fun j => ((binom d j : Nat) : Int) * powInt x j) := by
  induction d with
  | zero =>
    dsimp only [powInt, sumInt, binom]
    rw [izero_add, ofNat_one, ione_mul]
  | succ d ih =>
    dsimp only [powInt]
    rw [ih, imul_add, imul_one, ← sumInt_scale_right]
    have hmul : sumInt (d + 1) (fun j => ((binom d j : Nat) : Int) * powInt x j * x) =
        sumInt (d + 2) (fun j => match j with
          | 0 => 0
          | j' + 1 => ((binom d j' : Nat) : Int) * powInt x (j' + 1)) := by
      rw [sumInt_succ_shift (d + 1), izero_add]
      apply sumInt_congr
      intro j _
      rw [imul_assoc]
      rfl
    have hone : sumInt (d + 1) (fun j => ((binom d j : Nat) : Int) * powInt x j) =
        sumInt (d + 2) (fun j => match Nat.ble j d with
          | true => ((binom d j : Nat) : Int) * powInt x j
          | false => 0) := by
      change sumInt (d + 1) (fun j => ((binom d j : Nat) : Int) * powInt x j) =
        sumInt (d + 1) (fun j => match Nat.ble j d with
          | true => ((binom d j : Nat) : Int) * powInt x j
          | false => 0) +
        (match Nat.ble (d + 1) d with
          | true => ((binom d (d + 1) : Nat) : Int) * powInt x (d + 1)
          | false => 0)
      have hf : Nat.ble (d + 1) d = false := by
        cases h : Nat.ble (d + 1) d with
        | false => rfl
        | true => exact False.elim (Nat.lt_irrefl d (nble_true_le h))
      rw [hf]
      dsimp only
      rw [iadd_zero]
      apply sumInt_congr
      intro j hj
      rw [Nat.ble_eq_true_of_le (Nat.le_of_succ_le_succ hj)]
    rw [hmul, hone, ← sumInt_add]
    apply sumInt_congr
    intro j hj
    cases j with
    | zero =>
      dsimp only
      rw [Nat.ble_eq_true_of_le (Nat.zero_le d), izero_add, binom_zero_right, binom_zero_right]
    | succ j' =>
      have hj'd : j' ≤ d := Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ hj)
      cases Nat.lt_or_ge j' d with
      | inr hge =>
        have heq : j' = d := Nat.le_antisymm hj'd hge
        rw [heq]
        have hf : Nat.ble (d + 1) d = false := by
          cases h : Nat.ble (d + 1) d with
          | false => rfl
          | true => exact False.elim (Nat.lt_irrefl d (nble_true_le h))
        rw [hf]
        dsimp only
        rw [iadd_zero, binom_self, binom_self]
      | inl hlt =>
        rw [Nat.ble_eq_true_of_le hlt]
        dsimp only [binom]
        rw [ofNat_add, iadd_mul]

private theorem fwdDiff_pow (d n : Nat) :
    fwdDiff (fun m => powInt (m : Int) (d + 1)) n =
      sumInt (d + 1) (fun j => ((binom (d + 1) j : Nat) : Int) * powInt (n : Int) j) := by
  dsimp only [fwdDiff]
  rw [ofNat_add, ofNat_one, ipow_add_one (n : Int) (d + 1)]
  change sumInt (d + 1) (fun j => ((binom (d + 1) j : Nat) : Int) * powInt (n : Int) j) +
      ((binom (d + 1) (d + 1) : Nat) : Int) * powInt (n : Int) (d + 1) -
      powInt (n : Int) (d + 1) =
    sumInt (d + 1) (fun j => ((binom (d + 1) j : Nat) : Int) * powInt (n : Int) j)
  rw [binom_self, ofNat_one, ione_mul, iadd_sub_cancel]

private theorem fwdDiffIter_pow_vanish_le (D : Nat) :
    ∀ d, d ≤ D → ∀ k n, d < k → fwdDiffIter k (fun m => powInt (m : Int) d) n = 0 := by
  induction D with
  | zero =>
    intro d hd k n h
    cases d with
    | succ _ => exact False.elim (Nat.not_succ_le_zero _ hd)
    | zero =>
      cases k with
      | zero => exact False.elim (Nat.lt_irrefl 0 h)
      | succ k =>
        clear hd h
        rw [fwdDiffIter_shift]
        have hz : fwdDiffIter k (fwdDiff (fun m => powInt (m : Int) 0)) n =
            fwdDiffIter k (fun _ => 0) n := by
          apply fwdDiffIter_congr
          intro j _
          dsimp only [fwdDiff, powInt]
          exact isub_self 1
        rw [hz]
        clear hz
        induction k generalizing n with
        | zero => rfl
        | succ k ihk =>
          dsimp only [fwdDiffIter]
          rw [ihk (n + 1), ihk n, isub_self]
  | succ D ih =>
    intro d hd k n h
    cases Nat.lt_or_ge d (D + 1) with
    | inl hlt => exact ih d (Nat.le_of_succ_le_succ hlt) k n h
    | inr hge =>
      have hdD : d = D + 1 := Nat.le_antisymm hd hge
      rw [hdD] at h ⊢
      cases k with
      | zero => exact False.elim (Nat.not_lt_zero _ h)
      | succ k =>
        have hDk : D < k := Nat.le_of_succ_le_succ h
        rw [fwdDiffIter_shift]
        have hcongr := fwdDiffIter_congr k (fwdDiff (fun m => powInt (m : Int) (D + 1)))
          (fun m => sumInt (D + 1) (fun j => ((binom (D + 1) j : Nat) : Int) * powInt (m : Int) j)) n
          (fun j _ => fwdDiff_pow D (n + j))
        rw [hcongr, fwdDiffIter_sum]
        rw [sumInt_congr (D + 1) _ (fun _ => 0) (fun j hj => by
          rw [fwdDiffIter_scale]
          have hjD : j ≤ D := Nat.le_of_succ_le_succ hj
          have hjk : j < k := Nat.lt_of_le_of_lt hjD hDk
          rw [ih j hjD k n hjk, imul_zero])]
        exact sumInt_zero (D + 1)

theorem fwdDiffIter_pow_vanish (d k n : Nat) (h : d < k) :
    fwdDiffIter k (fun m => powInt (m : Int) d) n = 0 :=
  fwdDiffIter_pow_vanish_le d d (Nat.le_refl d) k n h

theorem fwdDiffIter_pow_self (d n : Nat) :
    fwdDiffIter d (fun m => powInt (m : Int) d) n = ((fact d : Nat) : Int) := by
  induction d generalizing n with
  | zero => rfl
  | succ d ih =>
    rw [fwdDiffIter_shift]
    have hcongr := fwdDiffIter_congr d (fwdDiff (fun m => powInt (m : Int) (d + 1)))
      (fun m => sumInt (d + 1) (fun j => ((binom (d + 1) j : Nat) : Int) * powInt (m : Int) j)) n
      (fun j _ => fwdDiff_pow d (n + j))
    rw [hcongr, fwdDiffIter_sum]
    change sumInt d (fun j => fwdDiffIter d
        (fun m => ((binom (d + 1) j : Nat) : Int) * powInt (m : Int) j) n) +
      fwdDiffIter d (fun m => ((binom (d + 1) d : Nat) : Int) * powInt (m : Int) d) n =
      ((fact (d + 1) : Nat) : Int)
    have hpre : sumInt d (fun j => fwdDiffIter d
        (fun m => ((binom (d + 1) j : Nat) : Int) * powInt (m : Int) j) n) = 0 := by
      rw [sumInt_congr d _ (fun _ => 0) (fun j hj => by
        rw [fwdDiffIter_scale, fwdDiffIter_pow_vanish j d n hj, imul_zero])]
      exact sumInt_zero d
    rw [hpre, izero_add, fwdDiffIter_scale, binom_succ_self, ih n, ← ofNat_mul]
    rfl

private theorem evalPoly_eq_sum (coeffs : List Int) (x : Int) :
    evalPoly coeffs x = sumInt coeffs.length (fun j => listGetInt coeffs j * powInt x j) := by
  induction coeffs with
  | nil => rfl
  | cons c cs ih =>
    dsimp only [evalPoly, List.length]
    rw [sumInt_succ_shift, ih, ← sumInt_scale]
    dsimp only [listGetInt, powInt]
    rw [imul_one]
    apply congrArg (c + ·)
    apply sumInt_congr
    intro j _
    rw [imul_comm x (listGetInt cs j * powInt x j), imul_assoc]

theorem fwdDiffIter_poly_vanish (coeffs : List Int) (k n : Nat) (hk : coeffs.length ≤ k) :
    fwdDiffIter k (fun m => evalPoly coeffs (m : Int)) n = 0 := by
  have hcongr := fwdDiffIter_congr k (fun m => evalPoly coeffs (m : Int))
    (fun m => sumInt coeffs.length (fun j => listGetInt coeffs j * powInt (m : Int) j)) n
    (fun j _ => evalPoly_eq_sum coeffs ((n + j : Nat) : Int))
  rw [hcongr, fwdDiffIter_sum]
  rw [sumInt_congr coeffs.length _ (fun _ => 0) (fun j hj => by
    rw [fwdDiffIter_scale, fwdDiffIter_pow_vanish j k n (Nat.lt_of_lt_of_le hj hk), imul_zero])]
  exact sumInt_zero coeffs.length

theorem newton_gregory_expansion (f : Nat → Int) (n : Nat) :
    f n = sumInt (n + 1) (fun k => ((binom n k : Nat) : Int) * fwdDiffIter k f 0) := by
  induction n generalizing f with
  | zero =>
    dsimp only [sumInt, binom, fwdDiffIter]
    rw [izero_add, ofNat_one, ione_mul]
  | succ n ih =>
    have hstep : f (n + 1) = f n + fwdDiff f n := by
      dsimp only [fwdDiff]
      rw [iadd_comm, isub_add_cancel]
    rw [hstep, ih f, ih (fwdDiff f)]
    have hA : sumInt (n + 1) (fun k => ((binom n k : Nat) : Int) * fwdDiffIter k f 0) =
        sumInt (n + 2) (fun k => match Nat.ble k n with
          | true => ((binom n k : Nat) : Int) * fwdDiffIter k f 0
          | false => 0) := by
      change sumInt (n + 1) (fun k => ((binom n k : Nat) : Int) * fwdDiffIter k f 0) =
        sumInt (n + 1) (fun k => match Nat.ble k n with
          | true => ((binom n k : Nat) : Int) * fwdDiffIter k f 0
          | false => 0) +
        (match Nat.ble (n + 1) n with
          | true => ((binom n (n + 1) : Nat) : Int) * fwdDiffIter (n + 1) f 0
          | false => 0)
      have hf : Nat.ble (n + 1) n = false := by
        cases h : Nat.ble (n + 1) n with
        | false => rfl
        | true => exact False.elim (Nat.lt_irrefl n (nble_true_le h))
      rw [hf]
      dsimp only
      rw [iadd_zero]
      apply sumInt_congr
      intro k hk
      rw [Nat.ble_eq_true_of_le (Nat.le_of_succ_le_succ hk)]
    have hB : sumInt (n + 1) (fun k => ((binom n k : Nat) : Int) * fwdDiffIter k (fwdDiff f) 0) =
        sumInt (n + 2) (fun k => match k with
          | 0 => 0
          | k' + 1 => ((binom n k' : Nat) : Int) * fwdDiffIter (k' + 1) f 0) := by
      rw [sumInt_succ_shift (n + 1), izero_add]
      apply sumInt_congr
      intro k _
      rw [← fwdDiffIter_shift]
    rw [hA, hB, ← sumInt_add]
    apply sumInt_congr
    intro k hk
    cases k with
    | zero =>
      dsimp only
      rw [Nat.ble_eq_true_of_le (Nat.zero_le n), iadd_zero, binom_zero_right, binom_zero_right]
    | succ k' =>
      have hk'n : k' ≤ n := Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ hk)
      cases Nat.lt_or_ge k' n with
      | inr hge =>
        have heq : k' = n := Nat.le_antisymm hk'n hge
        rw [heq]
        have hf : Nat.ble (n + 1) n = false := by
          cases h : Nat.ble (n + 1) n with
          | false => rfl
          | true => exact False.elim (Nat.lt_irrefl n (nble_true_le h))
        rw [hf]
        dsimp only
        rw [izero_add, binom_self, binom_self]
      | inl hlt =>
        rw [Nat.ble_eq_true_of_le hlt]
        dsimp only [binom]
        rw [ofNat_add, iadd_mul, iadd_comm]

private theorem fwdDiffIter_vanish_ge (d : Nat) (f : Nat → Int)
    (hvan : ∀ m, fwdDiffIter d f m = 0) :
    ∀ k, d ≤ k → ∀ m, fwdDiffIter k f m = 0 := by
  intro k hdk
  obtain ⟨r, rfl⟩ := Nat.le.dest hdk
  clear hdk
  induction r with
  | zero => rw [Nat.add_zero]; exact hvan
  | succ r ih =>
    intro m
    rw [Nat.add_succ]
    dsimp only [fwdDiffIter]
    rw [ih (m + 1), ih m, isub_self]

theorem unipotent_corner_truncation (d : Nat) (f : Nat → Int)
    (hvan : ∀ m, fwdDiffIter d f m = 0) (n : Nat) :
    f n = sumInt d (fun k => ((binom n k : Nat) : Int) * fwdDiffIter k f 0) := by
  rw [newton_gregory_expansion f n]
  cases Nat.lt_or_ge n d with
  | inl hlt =>
    exact sumInt_extend (n + 1) d hlt _ (fun j hj _ => by
      rw [binom_gt_zero hj, ofNat_zero, izero_mul])
  | inr hge =>
    exact (sumInt_extend d (n + 1) (Nat.le_succ_of_le hge) _ (fun j hj _ => by
      rw [fwdDiffIter_vanish_ge d f hvan j hj 0, imul_zero])).symm

theorem unipotent_lift_idempotent_amp (x : Int) (h : Nat) :
    unipotentLift x h * (1 - unipotentLift x h) =
      powInt (x * (1 - x)) h * (geomSum (1 - powInt x h) h * powInt (geomSum x h) h) := by
  dsimp only [unipotentLift]
  have h1 : 1 - (1 - powInt (1 - powInt x h) h) = powInt (1 - powInt x h) h := by
    rw [isub_eq_add_neg, isub_eq_add_neg, ineg_add, ineg_neg, ← iadd_assoc,
        iadd_neg_cancel, izero_add]
  rw [h1]
  have h2 : 1 - powInt (1 - powInt x h) h = powInt x h * geomSum (1 - powInt x h) h := by
    rw [one_sub_powInt_eq_geomSum]
    have hsub : 1 - (1 - powInt x h) = powInt x h := by
      rw [isub_eq_add_neg, isub_eq_add_neg, ineg_add, ineg_neg, ← iadd_assoc,
          iadd_neg_cancel, izero_add]
    rw [hsub]
  have h3 : powInt (1 - powInt x h) h = powInt (1 - x) h * powInt (geomSum x h) h := by
    rw [one_sub_powInt_eq_geomSum, powInt_mul_base]
  rw [h2, h3, powInt_mul_base]
  rw [imul_assoc (powInt x h), ← imul_assoc (geomSum (1 - powInt x h) h),
      imul_comm (geomSum (1 - powInt x h) h) (powInt (1 - x) h),
      imul_assoc (powInt (1 - x) h), ← imul_assoc (powInt x h)]

private theorem idempotent_pow_congr (x m t : Int) (hid : x * (1 - x) = m * t) (h : Nat)
    (hh : 1 ≤ h) :
    ∃ c : Int, powInt x h - x = m * c := by
  obtain ⟨r, rfl⟩ := Nat.le.dest hh
  clear hh
  induction r with
  | zero =>
    refine ⟨0, ?_⟩
    dsimp only [powInt]
    rw [ione_mul, isub_self, imul_zero]
  | succ r ih =>
    obtain ⟨c, hc⟩ := ih
    refine ⟨c * x - t, ?_⟩
    have hstep : 1 + (r + 1) = (1 + r) + 1 := (Nat.add_assoc 1 r 1).symm
    rw [hstep]
    dsimp only [powInt]
    have hx2 : x * x - x = -(m * t) := by
      have h0 : -(x * (1 - x)) = -(m * t) := congrArg Neg.neg hid
      rw [imul_sub, imul_one, isub_eq_add_neg, ineg_add, ineg_neg, iadd_comm] at h0
      exact h0
    have hident : powInt x (1 + r) * x - x = (powInt x (1 + r) - x) * x + (x * x - x) := by
      rw [isub_mul, isub_eq_add_neg, isub_eq_add_neg, isub_eq_add_neg,
          iadd_assoc (powInt x (1 + r) * x), ← iadd_assoc (-(x * x)) (x * x),
          iadd_comm (-(x * x)) (x * x), iadd_neg_cancel, izero_add]
    rw [hident, hc, hx2, imul_sub, imul_assoc, isub_eq_add_neg]

theorem unipotent_lift_mod_idempotent (x m t : Int) (h : Nat) (hh : 1 ≤ h)
    (hid : x * (1 - x) = m * t) :
    (∃ c : Int, unipotentLift x h - x = m * c) ∧
      (∃ q : Int, unipotentLift x h * (1 - unipotentLift x h) = powInt m h * q) := by
  constructor
  · obtain ⟨c1, hc1⟩ := idempotent_pow_congr x m t hid h hh
    have hid' : (1 - x) * (1 - (1 - x)) = m * t := by
      have h1 : 1 - (1 - x) = x := by
        rw [isub_eq_add_neg, isub_eq_add_neg, ineg_add, ineg_neg, ← iadd_assoc,
            iadd_neg_cancel, izero_add]
      rw [h1, imul_comm, hid]
    obtain ⟨c2, hc2⟩ := idempotent_pow_congr (1 - x) m t hid' h hh
    have hpow_diff : ∀ a b : Int, ∀ k : Nat, ∃ w : Int, powInt a k - powInt b k = (a - b) * w := by
      intro a b k
      induction k with
      | zero => exact ⟨0, by dsimp only [powInt]; rw [isub_self, imul_zero]⟩
      | succ k ihk =>
        obtain ⟨w, hw⟩ := ihk
        refine ⟨w * a + powInt b k, ?_⟩
        dsimp only [powInt]
        have htel : powInt a k * a - powInt b k * b =
            (powInt a k - powInt b k) * a + powInt b k * (a - b) := by
          rw [isub_mul, imul_sub, isub_eq_add_neg, isub_eq_add_neg, isub_eq_add_neg,
              iadd_assoc (powInt a k * a), ← iadd_assoc (-(powInt b k * a)) (powInt b k * a),
              iadd_comm (-(powInt b k * a)) (powInt b k * a), iadd_neg_cancel, izero_add]
        rw [htel, hw, imul_add, imul_assoc, imul_comm (powInt b k) (a - b)]
    obtain ⟨w, hw⟩ := hpow_diff (1 - powInt x h) (1 - x) h
    refine ⟨c1 * w - c2, ?_⟩
    dsimp only [unipotentLift]
    have hdiff_ab : (1 - powInt x h) - (1 - x) = -(powInt x h - x) := by
      rw [isub_eq_add_neg, isub_eq_add_neg, isub_eq_add_neg, isub_eq_add_neg,
          ineg_add, ineg_add, ineg_neg,
          iadd_assoc 1 (-(powInt x h)), iadd_left_comm (-(powInt x h)) (-1),
          ← iadd_assoc 1 (-1), iadd_neg_cancel, izero_add]
    rw [hdiff_ab, hc1, ineg_mul] at hw
    have hgoal : (1 - powInt (1 - powInt x h) h) - x =
        -(powInt (1 - powInt x h) h - powInt (1 - x) h) - (powInt (1 - x) h - (1 - x)) := by
      rw [isub_eq_add_neg, isub_eq_add_neg, isub_eq_add_neg, isub_eq_add_neg,
          isub_eq_add_neg, isub_eq_add_neg, isub_eq_add_neg,
          ineg_add, ineg_add, ineg_add, ineg_neg, ineg_neg]
      rw [iadd_assoc (-(powInt (1 + -powInt x h) h)) (powInt (1 + -x) h),
          ← iadd_assoc (powInt (1 + -x) h) (-(powInt (1 + -x) h)),
          iadd_neg_cancel, izero_add, ineg_add, ineg_neg,
          iadd_comm (-(powInt (1 + -powInt x h) h)) (1 + -x),
          iadd_assoc 1 (-x), iadd_comm (-x) (-(powInt (1 + -powInt x h) h)),
          ← iadd_assoc]
    rw [hgoal, hw, hc2, ineg_neg, imul_sub, imul_assoc]
  · refine ⟨powInt t h * (geomSum (1 - powInt x h) h * powInt (geomSum x h) h), ?_⟩
    rw [unipotent_lift_idempotent_amp, hid, powInt_mul_base, imul_assoc]

/-! ## Part B.2 — Lagrange Finite-Difference Moment Recovery & Rank-Weighted Trace Moments -/

/-- Cleared-denominator Lagrange basis numerator `∏_{j < L, j ≠ m} (x - j)`. -/
def lagrangeBasisNum (L m : Nat) (x : Int) : Int :=
  prodInt L (fun j => match natBeq j m with | true => 1 | false => x - (j : Int))

/-- Polynomial addition (coefficient lists). -/
def polyAdd : List Int → List Int → List Int
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys => (x + y) :: polyAdd xs ys

/-- Polynomial scalar multiplication. -/
def polyScale (c : Int) : List Int → List Int
  | [] => []
  | x :: xs => (c * x) :: polyScale c xs

/-- Multiply a polynomial by the linear factor `(x - a)`. -/
def polyMulLinear (cs : List Int) (a : Int) : List Int :=
  polyAdd (0 :: cs) (polyScale (-a) cs)

/-- Explicit integer coefficient list of `lagrangeBasisNum L m`. -/
def lagrangeCoeffs : Nat → Nat → List Int
  | 0, _ => [1]
  | L + 1, m =>
    match natBeq L m with
    | true => lagrangeCoeffs L m
    | false => polyMulLinear (lagrangeCoeffs L m) (L : Int)

/-- Count of `true` entries in a Boolean trace. -/
def countTrue : List Bool → Nat
  | [] => 0
  | true :: xs => countTrue xs + 1
  | false :: xs => countTrue xs

/-- `k`-th exact integer rank-weighted alarm moment `∑_{i : bs[i] = true} i^k`. -/
def rankMoment (k : Nat) (bs : List Bool) : Int :=
  sumInt bs.length (fun i => match listGetBool bs i with | true => powInt (i : Int) k | false => 0)

/-- Sum of polynomial evaluations over active alarm indices of a Boolean trace. -/
def polyTraceSum (cs : List Int) (bs : List Bool) : Int :=
  sumInt bs.length (fun i => match listGetBool bs i with | true => evalPoly cs (i : Int) | false => 0)

theorem lagrange_poly_newton_recovery (coeffs : List Int) (n : Nat) :
    evalPoly coeffs (n : Int) =
      sumInt coeffs.length
        (fun k => ((binom n k : Nat) : Int) *
          fwdDiffIter k (fun m => evalPoly coeffs (m : Int)) 0) :=
  unipotent_corner_truncation coeffs.length (fun m => evalPoly coeffs (m : Int))
    (fun m => fwdDiffIter_poly_vanish coeffs coeffs.length m (Nat.le_refl _)) n

theorem lagrange_poly_uniqueness (c1 c2 : List Int) (N : Nat)
    (h1 : c1.length ≤ N) (h2 : c2.length ≤ N)
    (hagree : ∀ j, j < N → evalPoly c1 (j : Int) = evalPoly c2 (j : Int)) :
    ∀ n : Nat, evalPoly c1 (n : Int) = evalPoly c2 (n : Int) := by
  intro n
  have e1 := unipotent_corner_truncation N (fun m => evalPoly c1 (m : Int))
    (fun m => fwdDiffIter_poly_vanish c1 N m h1) n
  have e2 := unipotent_corner_truncation N (fun m => evalPoly c2 (m : Int))
    (fun m => fwdDiffIter_poly_vanish c2 N m h2) n
  rw [e1, e2]
  apply sumInt_congr
  intro k hk
  apply congrArg (((binom n k : Nat) : Int) * ·)
  apply fwdDiffIter_congr
  intro j hj
  rw [Nat.zero_add]
  exact hagree j (Nat.lt_of_le_of_lt hj hk)

private theorem prodInt_falling_fact (m : Nat) :
    prodInt m (fun j => (m : Int) - (j : Int)) = ((fact m : Nat) : Int) := by
  have hgen : ∀ n k, k ≤ n →
      prodInt k (fun j => (n : Int) - (j : Int)) * ((fact (n - k) : Nat) : Int) =
        ((fact n : Nat) : Int) := by
    intro n k
    induction k with
    | zero =>
      intro _
      dsimp only [prodInt]
      rw [ione_mul, Nat.sub_zero]
    | succ k ih =>
      intro hk
      dsimp only [prodInt]
      have hkn : k ≤ n := Nat.le_of_lt hk
      have hsub : n - k = (n - (k + 1)) + 1 := by
        obtain ⟨d, hd⟩ := Nat.le.dest hk
        rw [← hd, Nat.add_assoc, nadd_sub_cancel_left]
        have h1 : k + (1 + d) = (k + 1) + d := (Nat.add_assoc k 1 d).symm
        rw [h1, nadd_sub_cancel_left, Nat.add_comm 1 d]
      have hf : ((fact (n - k) : Nat) : Int) = ((n : Int) - (k : Int)) * ((fact (n - (k + 1)) : Nat) : Int) := by
        have hsubInt : ((n - k : Nat) : Int) = (n : Int) - (k : Int) := by
          have hs : (n - k) + k = n := nsub_add_cancel hkn
          have hs' : ((n - k : Nat) : Int) + (k : Int) = (n : Int) := by
            rw [← ofNat_add, hs]
          rw [← hs', iadd_sub_cancel]
        rw [← hsubInt, ← ofNat_mul]
        apply congrArg (fun t => (t : Int))
        conv => lhs; rw [hsub]
        dsimp only [fact]
        rw [← hsub]
      rw [imul_assoc, ← hf]
      exact ih hkn
  have h := hgen m m (Nat.le_refl m)
  rw [Nat.sub_self] at h
  dsimp only [fact] at h
  rw [ofNat_one, imul_one] at h
  exact h

theorem lagrange_cleared_indicator (L m : Nat) (hm : m < L) :
    (∀ k, k < L → k ≠ m → lagrangeBasisNum L m (k : Int) = 0) ∧
      lagrangeBasisNum L m (m : Int) =
        altSign (L - 1 - m) * ((fact m * fact (L - 1 - m) : Nat) : Int) := by
  constructor
  · intro k hk hne
    unfold lagrangeBasisNum
    apply prodInt_zero_of_mem L k hk
    rw [natBeq_false_of_ne hne, isub_self]
  · unfold lagrangeBasisNum
    obtain ⟨r, hr⟩ := Nat.le.dest hm
    have hsub : L - 1 - m = r := by
      rw [← hr]
      have h1 : m + 1 + r = (m + r) + 1 := by
        rw [Nat.add_assoc, Nat.add_comm 1 r, ← Nat.add_assoc]
      rw [h1, nadd_sub_cancel, nadd_sub_cancel_left]
    rw [hsub, ← hr]
    clear hr hsub hm
    induction r with
    | zero =>
      rw [Nat.add_zero]
      dsimp only [prodInt, altSign, fact]
      rw [natBeq_refl, imul_one, Nat.mul_one, ione_mul]
      rw [prodInt_congr m _ (fun j => (m : Int) - (j : Int)) (fun j hj => by
        rw [natBeq_false_of_ne (fun heq => by rw [heq] at hj; exact Nat.lt_irrefl m hj)])]
      exact prodInt_falling_fact m
    | succ r ih =>
      rw [Nat.add_succ]
      dsimp only [prodInt]
      have hne : m + 1 + r ≠ m := by
        intro heq
        have hlt : m < m + 1 + r := Nat.lt_of_lt_of_le (Nat.lt_succ_self m) (nle_add_right (m + 1) r)
        rw [heq] at hlt
        exact Nat.lt_irrefl m hlt
      rw [natBeq_false_of_ne hne, ih]
      have hdiff : (m : Int) - ((m + 1 + r : Nat) : Int) = -(((r + 1 : Nat) : Int)) := by
        rw [ofNat_add, ofNat_add, isub_eq_add_neg, ineg_add, ineg_add,
            ← iadd_assoc, ← iadd_assoc, iadd_neg_cancel, izero_add,
            ← ineg_add, ← ofNat_add, Nat.add_comm 1 r]
      rw [hdiff]
      dsimp only [altSign, fact]
      rw [imul_neg, ← ineg_mul, ofNat_mul, ofNat_mul, ofNat_mul,
          ineg_mul, ineg_mul, imul_assoc (altSign r), imul_assoc ((fact m : Nat) : Int),
          imul_comm ((fact r : Nat) : Int) (((r + 1 : Nat) : Int))]

theorem lagrange_factorial_interpolation (f : Nat → Int) (L k : Nat) (hk : k < L) :
    ((fact (L - 1) : Nat) : Int) * f k =
      sumInt L (fun m =>
        altSign (L - 1 - m) * ((binom (L - 1) m : Nat) : Int) *
          lagrangeBasisNum L m (k : Int) * f m) := by
  symm
  rw [sumInt_single L k hk _ (fun m hm hne => by
    have hzero := (lagrange_cleared_indicator L m hm).1 k hk (fun heq => hne heq.symm)
    rw [hzero, imul_zero, izero_mul])]
  have hdiag := (lagrange_cleared_indicator L k hk).2
  rw [hdiag]
  have hkle : k ≤ L - 1 := nsub_le_sub_right hk 1
  have hbm := binom_mul_facts (L - 1) k hkle
  rw [imul_assoc (altSign (L - 1 - k)),
      imul_comm (((binom (L - 1) k : Nat) : Int)) (altSign (L - 1 - k) * ((fact k * fact (L - 1 - k) : Nat) : Int)),
      imul_assoc (altSign (L - 1 - k)) ((fact k * fact (L - 1 - k) : Nat) : Int),
      ← imul_assoc (altSign (L - 1 - k)) (altSign (L - 1 - k)),
      altSign_mul_self, ione_mul, imul_comm ((fact k * fact (L - 1 - k) : Nat) : Int),
      ← ofNat_mul, hbm]

private theorem evalPoly_polyAdd (p q : List Int) (x : Int) :
    evalPoly (polyAdd p q) x = evalPoly p x + evalPoly q x := by
  induction p generalizing q with
  | nil =>
    dsimp only [polyAdd, evalPoly]
    rw [izero_add]
  | cons a ps ih =>
    cases q with
    | nil =>
      dsimp only [polyAdd, evalPoly]
      rw [iadd_zero]
    | cons b qs =>
      dsimp only [polyAdd, evalPoly]
      rw [ih qs, imul_add, iadd_assoc a b, ← iadd_assoc b (x * evalPoly ps x),
          iadd_comm b (x * evalPoly ps x), iadd_assoc (x * evalPoly ps x) b, ← iadd_assoc]

private theorem evalPoly_polyScale (c : Int) (p : List Int) (x : Int) :
    evalPoly (polyScale c p) x = c * evalPoly p x := by
  induction p with
  | nil => dsimp only [polyScale, evalPoly]; rw [imul_zero]
  | cons a ps ih =>
    dsimp only [polyScale, evalPoly]
    rw [ih, imul_add, ← imul_assoc, imul_comm x c, imul_assoc]

private theorem evalPoly_polyMulLinear (p : List Int) (a x : Int) :
    evalPoly (polyMulLinear p a) x = evalPoly p x * (x - a) := by
  dsimp only [polyMulLinear]
  rw [evalPoly_polyAdd, evalPoly_polyScale]
  dsimp only [evalPoly]
  rw [izero_add, ineg_mul, imul_sub, imul_comm x (evalPoly p x), imul_comm a (evalPoly p x),
      isub_eq_add_neg]

private theorem evalPoly_lagrangeCoeffs (L m : Nat) (x : Int) :
    evalPoly (lagrangeCoeffs L m) x = lagrangeBasisNum L m x := by
  induction L with
  | zero =>
    dsimp only [lagrangeCoeffs, lagrangeBasisNum, prodInt, evalPoly]
    rw [imul_zero, iadd_zero]
  | succ L ih =>
    change evalPoly (match natBeq L m with
        | true => lagrangeCoeffs L m
        | false => polyMulLinear (lagrangeCoeffs L m) (L : Int)) x =
      lagrangeBasisNum L m x * (match natBeq L m with | true => 1 | false => x - (L : Int))
    cases h : natBeq L m with
    | true => dsimp only; rw [ih, imul_one]
    | false => dsimp only; rw [evalPoly_polyMulLinear, ih]

private theorem polyAdd_length (p q : List Int) :
    (polyAdd p q).length ≤ p.length + q.length := by
  induction p generalizing q with
  | nil => dsimp only [polyAdd, List.length]; rw [Nat.zero_add]; exact Nat.le_refl _
  | cons a ps ih =>
    cases q with
    | nil => dsimp only [polyAdd, List.length]; rw [Nat.add_zero]; exact Nat.le_refl _
    | cons b qs =>
      dsimp only [polyAdd, List.length]
      rw [Nat.succ_add]
      exact Nat.le_succ_of_le (Nat.succ_le_succ (ih qs))

private theorem polyScale_length (c : Int) (p : List Int) :
    (polyScale c p).length = p.length := by
  induction p with
  | nil => rfl
  | cons _ ps ih => exact congrArg Nat.succ ih

private theorem polyAdd_length_max_le {p q : List Int} {n : Nat}
    (hp : p.length ≤ n) (hq : q.length ≤ n) : (polyAdd p q).length ≤ n := by
  induction p generalizing q n with
  | nil => exact hq
  | cons _ ps ih =>
    cases q with
    | nil => exact hp
    | cons _ qs =>
      cases n with
      | zero => exact False.elim (Nat.not_succ_le_zero _ hp)
      | succ n =>
        dsimp only [polyAdd, List.length]
        exact Nat.succ_le_succ (ih (Nat.le_of_succ_le_succ hp) (Nat.le_of_succ_le_succ hq))

private theorem lagrangeCoeffs_length_le (L m : Nat) (hm : m < L) :
    (lagrangeCoeffs L m).length ≤ L := by
  have hgen : ∀ n, (lagrangeCoeffs n m).length ≤
      match Nat.blt m n with | true => n | false => n + 1 := by
    intro n
    induction n with
    | zero => exact Nat.le_refl 1
    | succ n ih =>
      dsimp only [lagrangeCoeffs]
      cases h : natBeq n m with
      | true =>
        have hnm : n = m := natBeq_eq_of_true h
        rw [hnm] at ih ⊢
        dsimp only
        have hf : Nat.blt m m = false := by
          cases hb : Nat.blt m m with
          | false => rfl
          | true => exact False.elim (Nat.lt_irrefl m (nblt_true_lt hb))
        have ht : Nat.blt m (m + 1) = true := Nat.ble_eq_true_of_le (Nat.le_refl (m + 1))
        rw [hf] at ih
        rw [ht]
        exact ih
      | false =>
        have hne : n ≠ m := natBeq_ne_of_false h
        dsimp only [polyMulLinear]
        have hml : ∀ cs : List Int, ∀ a : Int,
            (polyAdd (0 :: cs) (polyScale (-a) cs)).length ≤ cs.length + 1 := by
          intro cs a
          apply polyAdd_length_max_le
          · exact Nat.le_refl (cs.length + 1)
          · rw [polyScale_length]; exact Nat.le_succ_of_le (Nat.le_refl cs.length)
        have hstep := hml (lagrangeCoeffs n m) (n : Int)
        cases Nat.lt_or_ge m n with
        | inl hlt =>
          have ht1 : Nat.blt m n = true := Nat.ble_eq_true_of_le hlt
          have ht2 : Nat.blt m (n + 1) = true := Nat.ble_eq_true_of_le (Nat.lt_trans hlt (Nat.lt_succ_self n))
          rw [ht1] at ih
          rw [ht2]
          exact Nat.le_trans hstep (Nat.succ_le_succ ih)
        | inr hge =>
          have hgt : n < m := by
            cases Nat.lt_or_ge n m with
            | inl h1 => exact h1
            | inr h2 => exact False.elim (hne (Nat.le_antisymm hge h2))
          have hf1 : Nat.blt m n = false := by
            cases hb : Nat.blt m n with
            | false => rfl
            | true => exact False.elim (Nat.lt_irrefl m (Nat.lt_trans (nblt_true_lt hb) hgt))
          have hf2 : Nat.blt m (n + 1) = false := by
            cases hb : Nat.blt m (n + 1) with
            | false => rfl
            | true =>
              have h1 := nblt_true_lt hb
              have h2 : m ≤ n := Nat.le_of_succ_le_succ h1
              exact False.elim (Nat.lt_irrefl n (Nat.lt_of_lt_of_le hgt h2))
          rw [hf1] at ih
          rw [hf2]
          exact Nat.le_trans hstep (Nat.succ_le_succ ih)
  have h := hgen L
  have ht : Nat.blt m L = true := Nat.ble_eq_true_of_le hm
  rw [ht] at h
  exact h

theorem rankMoment_zero_eq_count (bs : List Bool) :
    rankMoment 0 bs = ((countTrue bs : Nat) : Int) := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    unfold rankMoment
    dsimp only [List.length, countTrue]
    rw [sumInt_succ_shift]
    dsimp only [listGetBool, powInt]
    have htail : sumInt bs.length (fun j => match listGetBool bs j with | true => (1 : Int) | false => 0) =
        ((countTrue bs : Nat) : Int) := ih
    rw [htail]
    cases b with
    | false => dsimp only [countTrue]; rw [izero_add]
    | true => dsimp only [countTrue]; rw [ofNat_add, ofNat_one, iadd_comm]

theorem polyTraceSum_eq_moment_linear (cs : List Int) (bs : List Bool) :
    polyTraceSum cs bs = sumInt cs.length (fun r => listGetInt cs r * rankMoment r bs) := by
  unfold polyTraceSum rankMoment
  have hcongr : sumInt bs.length
      (fun i => match listGetBool bs i with | true => evalPoly cs (i : Int) | false => 0) =
      sumInt bs.length (fun i => sumInt cs.length (fun r =>
        listGetInt cs r * (match listGetBool bs i with | true => powInt (i : Int) r | false => 0))) := by
    apply sumInt_congr
    intro i _
    cases listGetBool bs i with
    | false =>
      rw [sumInt_congr cs.length _ (fun _ => 0) (fun r _ => imul_zero _), sumInt_zero]
    | true =>
      exact evalPoly_eq_sum cs (i : Int)
  rw [hcongr, sumInt_swap]
  apply sumInt_congr
  intro r _
  rw [sumInt_scale]

theorem rankMoment_recovers_trace_bit (bs : List Bool) (m : Nat) (hm : m < bs.length) :
    sumInt (lagrangeCoeffs bs.length m).length
        (fun r => listGetInt (lagrangeCoeffs bs.length m) r * rankMoment r bs) =
      match listGetBool bs m with
      | true => altSign (bs.length - 1 - m) * ((fact m * fact (bs.length - 1 - m) : Nat) : Int)
      | false => 0 := by
  rw [← polyTraceSum_eq_moment_linear]
  unfold polyTraceSum
  rw [sumInt_congr bs.length _
    (fun i => match listGetBool bs i with | true => lagrangeBasisNum bs.length m (i : Int) | false => 0)
    (fun i _ => by
      cases listGetBool bs i with
      | false => rfl
      | true => exact evalPoly_lagrangeCoeffs bs.length m (i : Int))]
  rw [sumInt_single bs.length m hm _ (fun i hi hne => by
    cases listGetBool bs i with
    | false => rfl
    | true => exact (lagrange_cleared_indicator bs.length m hm).1 i hi hne)]
  cases listGetBool bs m with
  | false => rfl
  | true => exact (lagrange_cleared_indicator bs.length m hm).2

private theorem listBool_ext (xs ys : List Bool) (hlen : xs.length = ys.length)
    (hget : ∀ i, i < xs.length → listGetBool xs i = listGetBool ys i) :
    xs = ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons _ _ => cases hlen
  | cons x xs ih =>
    cases ys with
    | nil => cases hlen
    | cons y ys =>
      have h0 := hget 0 (Nat.zero_lt_succ xs.length)
      dsimp only [listGetBool] at h0
      have htl := ih ys (Nat.succ.inj hlen) (fun i hi => hget (i + 1) (Nat.succ_le_succ hi))
      rw [h0, htl]

theorem schmitt_moment_determines_trace (bs1 bs2 : List Bool) (hlen : bs1.length = bs2.length)
    (hmom : ∀ r, r < bs1.length → rankMoment r bs1 = rankMoment r bs2) :
    bs1 = bs2 := by
  apply listBool_ext bs1 bs2 hlen
  intro m hm
  have hm2 : m < bs2.length := by rw [← hlen]; exact hm
  have h1 := rankMoment_recovers_trace_bit bs1 m hm
  have h2 := rankMoment_recovers_trace_bit bs2 m hm2
  rw [← hlen] at h2
  have hclen := lagrangeCoeffs_length_le bs1.length m hm
  have hsum : sumInt (lagrangeCoeffs bs1.length m).length
        (fun r => listGetInt (lagrangeCoeffs bs1.length m) r * rankMoment r bs1) =
      sumInt (lagrangeCoeffs bs1.length m).length
        (fun r => listGetInt (lagrangeCoeffs bs1.length m) r * rankMoment r bs2) := by
    apply sumInt_congr
    intro r hr
    rw [hmom r (Nat.lt_of_lt_of_le hr hclen)]
  rw [h1, h2] at hsum
  have hnz : altSign (bs1.length - 1 - m) *
      ((fact m * fact (bs1.length - 1 - m) : Nat) : Int) ≠ 0 := by
    intro hz
    have hsq : altSign (bs1.length - 1 - m) *
        (altSign (bs1.length - 1 - m) * ((fact m * fact (bs1.length - 1 - m) : Nat) : Int)) = 0 := by
      rw [hz, imul_zero]
    rw [← imul_assoc, altSign_mul_self, ione_mul] at hsq
    have hnat : fact m * fact (bs1.length - 1 - m) = 0 := Int.ofNat.inj hsq
    have hpos : 0 < fact m * fact (bs1.length - 1 - m) :=
      nmul_pos (fact_pos m) (fact_pos (bs1.length - 1 - m))
    rw [hnat] at hpos
    exact Nat.lt_irrefl 0 hpos
  cases hb1 : listGetBool bs1 m with
  | true =>
    cases hb2 : listGetBool bs2 m with
    | true => rfl
    | false =>
      rw [hb1, hb2] at hsum
      exact False.elim (hnz hsum)
  | false =>
    cases hb2 : listGetBool bs2 m with
    | false => rfl
    | true =>
      rw [hb1, hb2] at hsum
      exact False.elim (hnz hsum.symm)

theorem schmitt_trace_eq_iff_moments (bs1 bs2 : List Bool) (hlen : bs1.length = bs2.length) :
    bs1 = bs2 ↔ ∀ r, r < bs1.length → rankMoment r bs1 = rankMoment r bs2 := by
  constructor
  · intro heq r _
    rw [heq]
  · exact schmitt_moment_determines_trace bs1 bs2 hlen

/-! ## Part B.3 — Presburger-Census `(cap, mod)` Gauge Invariance & Periodic Transfer -/

/-- Exact `(cap, mod)` Presburger-census equivalence relation on `Nat`. -/
def PresburgerAlike (cap mod a b : Nat) : Prop :=
  (a < cap → a = b) ∧ (b < cap → a = b) ∧ (cap ≤ a → cap ≤ b → natMod a mod = natMod b mod)

/-- Canonical finite quotient key in `{0, ..., cap + mod - 1}`. -/
def presburgerKey (cap mod a : Nat) : Nat :=
  match Nat.blt a cap with
  | true => a
  | false => cap + natMod a mod

private theorem natMod_add_compat (a1 b1 a2 b2 m : Nat) (hm : 0 < m)
    (h1 : natMod a1 m = natMod b1 m) (h2 : natMod a2 m = natMod b2 m) :
    natMod (a1 + a2) m = natMod (b1 + b2) m := by
  have s1 := natDivMod_spec a1 m hm
  have s2 := natDivMod_spec b1 m hm
  have s3 := natDivMod_spec a2 m hm
  have s4 := natDivMod_spec b2 m hm
  have sa := natDivMod_spec (a1 + a2) m hm
  have sb := natDivMod_spec (b1 + b2) m hm
  have sr := natDivMod_spec (natMod a1 m + natMod a2 m) m hm
  have ha : (natDiv a1 m + natDiv a2 m + natDiv (natMod a1 m + natMod a2 m) m) * m +
      natMod (natMod a1 m + natMod a2 m) m = a1 + a2 := by
    rw [nadd_mul, nadd_mul, Nat.add_assoc, sr.2]
    have e : natDiv a1 m * m + natDiv a2 m * m + (natMod a1 m + natMod a2 m) =
        (natDiv a1 m * m + natMod a1 m) + (natDiv a2 m * m + natMod a2 m) := by
      rw [Nat.add_assoc (natDiv a1 m * m), nadd_left_comm (natDiv a2 m * m) (natMod a1 m),
          ← Nat.add_assoc]
    rw [e, s1.2, s3.2]
  have hb : (natDiv b1 m + natDiv b2 m + natDiv (natMod a1 m + natMod a2 m) m) * m +
      natMod (natMod a1 m + natMod a2 m) m = b1 + b2 := by
    rw [nadd_mul, nadd_mul, Nat.add_assoc, sr.2, h1, h2]
    have e : natDiv b1 m * m + natDiv b2 m * m + (natMod b1 m + natMod b2 m) =
        (natDiv b1 m * m + natMod b1 m) + (natDiv b2 m * m + natMod b2 m) := by
      rw [Nat.add_assoc (natDiv b1 m * m), nadd_left_comm (natDiv b2 m * m) (natMod b1 m),
          ← Nat.add_assoc]
    rw [e, s2.2, s4.2]
  have ea := (natDivMod_unique sr.1 sa.1 ha sa.2).2
  have eb := (natDivMod_unique sr.1 sb.1 hb sb.2).2
  exact ea.symm.trans eb

private theorem natMod_mul_left_compat (c a b m : Nat) (hm : 0 < m)
    (h : natMod a m = natMod b m) :
    natMod (c * a) m = natMod (c * b) m := by
  induction c with
  | zero => rw [Nat.zero_mul, Nat.zero_mul]
  | succ c ih =>
    rw [nadd_mul, nadd_mul, Nat.one_mul, Nat.one_mul]
    exact natMod_add_compat (c * a) (c * b) a b m hm ih h

private theorem natMod_dvd_compat (m1 m2 a b : Nat) (hm1 : 0 < m1) (hdvd : m1 ∣ m2)
    (h : natMod a m2 = natMod b m2) :
    natMod a m1 = natMod b m1 := by
  obtain ⟨k, rfl⟩ := hdvd
  cases k with
  | zero =>
    rw [Nat.mul_zero] at h
    dsimp only [natMod] at h
    rw [h]
  | succ k =>
    have hm2 : 0 < m1 * (k + 1) := nmul_pos hm1 (Nat.zero_lt_succ k)
    have sa2 := natDivMod_spec a (m1 * (k + 1)) hm2
    have sb2 := natDivMod_spec b (m1 * (k + 1)) hm2
    have sr := natDivMod_spec (natMod a (m1 * (k + 1))) m1 hm1
    have sa1 := natDivMod_spec a m1 hm1
    have sb1 := natDivMod_spec b m1 hm1
    have ha : (natDiv a (m1 * (k + 1)) * (k + 1) + natDiv (natMod a (m1 * (k + 1))) m1) * m1 +
        natMod (natMod a (m1 * (k + 1))) m1 = a := by
      rw [nadd_mul, Nat.add_assoc, sr.2, nmul_assoc, Nat.mul_comm (k + 1) m1, sa2.2]
    have hb : (natDiv b (m1 * (k + 1)) * (k + 1) + natDiv (natMod a (m1 * (k + 1))) m1) * m1 +
        natMod (natMod a (m1 * (k + 1))) m1 = b := by
      rw [nadd_mul, Nat.add_assoc, sr.2, h, nmul_assoc, Nat.mul_comm (k + 1) m1, sb2.2]
    have ea := (natDivMod_unique sr.1 sa1.1 ha sa1.2).2
    have eb := (natDivMod_unique sr.1 sb1.1 hb sb1.2).2
    exact ea.symm.trans eb

theorem presburgerAlike_refl (cap mod a : Nat) : PresburgerAlike cap mod a a :=
  ⟨fun _ => rfl, fun _ => rfl, fun _ _ => rfl⟩

theorem presburgerAlike_symm {cap mod a b : Nat} (h : PresburgerAlike cap mod a b) :
    PresburgerAlike cap mod b a :=
  ⟨fun hb => (h.2.1 hb).symm, fun ha => (h.1 ha).symm, fun hb ha => (h.2.2 ha hb).symm⟩

theorem presburgerAlike_trans {cap mod a b c : Nat}
    (h1 : PresburgerAlike cap mod a b) (h2 : PresburgerAlike cap mod b c) :
    PresburgerAlike cap mod a c := by
  refine ⟨?_, ?_, ?_⟩
  · intro ha
    have hab := h1.1 ha
    rw [hab] at ha
    exact hab.trans (h2.1 ha)
  · intro hc
    have hbc := h2.2.1 hc
    rw [← hbc] at hc
    exact (h1.2.1 hc).trans hbc
  · intro ha hc
    cases Nat.lt_or_ge b cap with
    | inl hlt =>
      have hab := h1.2.1 hlt
      rw [← hab] at hlt
      exact False.elim (Nat.lt_irrefl a (Nat.lt_of_lt_of_le hlt ha))
    | inr hge =>
      exact (h1.2.2 ha hge).trans (h2.2.2 hge hc)

theorem presburgerAlike_add (cap mod a1 b1 a2 b2 : Nat) (hm : 0 < mod)
    (h1 : PresburgerAlike cap mod a1 b1) (h2 : PresburgerAlike cap mod a2 b2) :
    PresburgerAlike cap mod (a1 + a2) (b1 + b2) := by
  have heq_case : ∀ x1 y1 x2 y2, PresburgerAlike cap mod x1 y1 → PresburgerAlike cap mod x2 y2 →
      x1 + x2 < cap → x1 + x2 = y1 + y2 := by
    intro x1 y1 x2 y2 hx hy hlt
    have hx1 := hx.1 (Nat.lt_of_le_of_lt (nle_add_right x1 x2) hlt)
    have hx2 := hy.1 (Nat.lt_of_le_of_lt (nle_add_left x1 x2) hlt)
    rw [hx1, hx2]
  refine ⟨heq_case a1 b1 a2 b2 h1 h2,
          fun hb => (heq_case b1 a1 b2 a2 (presburgerAlike_symm h1) (presburgerAlike_symm h2) hb).symm,
          ?_⟩
  intro _ _
  have hm1 : natMod a1 mod = natMod b1 mod := by
    cases Nat.lt_or_ge a1 cap with
    | inl hlt => rw [h1.1 hlt]
    | inr hge =>
      cases Nat.lt_or_ge b1 cap with
      | inl hlt => rw [h1.2.1 hlt]
      | inr hge2 => exact h1.2.2 hge hge2
  have hm2 : natMod a2 mod = natMod b2 mod := by
    cases Nat.lt_or_ge a2 cap with
    | inl hlt => rw [h2.1 hlt]
    | inr hge =>
      cases Nat.lt_or_ge b2 cap with
      | inl hlt => rw [h2.2.1 hlt]
      | inr hge2 => exact h2.2.2 hge hge2
  exact natMod_add_compat a1 b1 a2 b2 mod hm hm1 hm2

theorem presburgerAlike_mul_const (cap mod c a b : Nat) (hm : 0 < mod)
    (h : PresburgerAlike cap mod a b) :
    PresburgerAlike cap mod (c * a) (c * b) := by
  induction c with
  | zero => rw [Nat.zero_mul, Nat.zero_mul]; exact presburgerAlike_refl cap mod 0
  | succ c ih =>
    rw [nadd_mul, nadd_mul, Nat.one_mul, Nat.one_mul]
    exact presburgerAlike_add cap mod (c * a) (c * b) a b hm ih h

theorem presburgerAlike_coarsen (cap1 cap2 mod1 mod2 a b : Nat)
    (hcap : cap1 ≤ cap2) (hm1 : 0 < mod1) (hdvd : mod1 ∣ mod2)
    (h : PresburgerAlike cap2 mod2 a b) :
    PresburgerAlike cap1 mod1 a b := by
  refine ⟨fun ha => h.1 (Nat.lt_of_lt_of_le ha hcap),
          fun hb => h.2.1 (Nat.lt_of_lt_of_le hb hcap), ?_⟩
  intro _ _
  cases Nat.lt_or_ge a cap2 with
  | inl hlt => rw [h.1 hlt]
  | inr hge =>
    cases Nat.lt_or_ge b cap2 with
    | inl hlt => rw [h.2.1 hlt]
    | inr hge2 => exact natMod_dvd_compat mod1 mod2 a b hm1 hdvd (h.2.2 hge hge2)

theorem presburgerAlike_iff_key_eq (cap mod a b : Nat) :
    PresburgerAlike cap mod a b ↔ presburgerKey cap mod a = presburgerKey cap mod b := by
  constructor
  · intro h
    unfold presburgerKey
    cases ha : Nat.blt a cap with
    | true =>
      have hab := h.1 (nblt_true_lt ha)
      rw [hab] at ha
      rw [ha, hab]
    | false =>
      have hgeA := nblt_false_le ha
      cases hb : Nat.blt b cap with
      | true =>
        have hab := h.2.1 (nblt_true_lt hb)
        rw [← hab] at hb
        rw [ha] at hb
        cases hb
      | false =>
        have hgeB := nblt_false_le hb
        exact congrArg (cap + ·) (h.2.2 hgeA hgeB)
  · intro hkey
    unfold presburgerKey at hkey
    cases ha : Nat.blt a cap with
    | true =>
      have hltA := nblt_true_lt ha
      cases hb : Nat.blt b cap with
      | true =>
        rw [ha, hb] at hkey
        dsimp only at hkey
        rw [hkey]
        exact presburgerAlike_refl cap mod b
      | false =>
        rw [ha, hb] at hkey
        dsimp only at hkey
        have hge : cap ≤ a := by rw [hkey]; exact nle_add_right cap (natMod b mod)
        exact False.elim (Nat.lt_irrefl cap (Nat.lt_of_le_of_lt hge hltA))
    | false =>
      have hgeA := nblt_false_le ha
      cases hb : Nat.blt b cap with
      | true =>
        have hltB := nblt_true_lt hb
        rw [ha, hb] at hkey
        dsimp only at hkey
        have hge : cap ≤ b := by rw [← hkey]; exact nle_add_right cap (natMod a mod)
        exact False.elim (Nat.lt_irrefl cap (Nat.lt_of_le_of_lt hge hltB))
      | false =>
        have hgeB := nblt_false_le hb
        rw [ha, hb] at hkey
        dsimp only at hkey
        have hmod := nadd_left_cancel hkey
        refine ⟨fun hlt => False.elim (Nat.lt_irrefl a (Nat.lt_of_lt_of_le hlt hgeA)),
                fun hlt => False.elim (Nat.lt_irrefl b (Nat.lt_of_lt_of_le hlt hgeB)),
                fun _ _ => hmod⟩

theorem presburgerKey_lt (cap mod a : Nat) (hm : 0 < mod) :
    presburgerKey cap mod a < cap + mod := by
  unfold presburgerKey
  cases ha : Nat.blt a cap with
  | true =>
    exact Nat.lt_of_lt_of_le (nblt_true_lt ha) (nle_add_right cap mod)
  | false =>
    exact nadd_lt_add_left (natDivMod_spec a mod hm).1 cap

theorem schmitt_periodic_presburger_switches (p : SchmittParams) (s : SchmittState)
    (u : List Int) (hfix : schmittRun p s u = s) (cap mod k1 k2 : Nat) (hm : 0 < mod)
    (hpa : PresburgerAlike cap mod k1 k2) :
    PresburgerAlike cap mod
      (schmittSwitches p s (repeatList k1 u))
      (schmittSwitches p s (repeatList k2 u)) := by
  rw [schmitt_periodic_switches_linear p s u hfix k1,
      schmitt_periodic_switches_linear p s u hfix k2,
      Nat.mul_comm k1, Nat.mul_comm k2]
  exact presburgerAlike_mul_const cap mod (schmittSwitches p s u) k1 k2 hm hpa

/-! ## Part B.4 — Constructive `gcd`/`lcm`, Bezout & `[]`-Axiom Nair/Chebyshev Factorial Sieve -/

/-- Symmetric absolute distance `|x - y|` on `Nat`. -/
def natDist (x y : Nat) : Nat := (x - y) + (y - x)

/-- Fuel-bounded structural Euclidean GCD (`[]` axioms). -/
def gcdFuel : Nat → Nat → Nat → Nat
  | 0, a, _ => a
  | _ + 1, a, 0 => a
  | fuel + 1, a, b + 1 => gcdFuel fuel (b + 1) (natMod a (b + 1))

/-- Constructive greatest common divisor on `Nat` (`[]` axioms). -/
def natGcd (a b : Nat) : Nat := gcdFuel (b + 1) a b

/-- Constructive least common multiple on `Nat` (`[]` axioms). -/
def natLcm : Nat → Nat → Nat
  | 0, _ => 0
  | _, 0 => 0
  | a + 1, b + 1 => natDiv (a + 1) (natGcd (a + 1) (b + 1)) * (b + 1)

/-- LCM of `n` consecutive integers starting at `lo`: `lcm(lo, lo + 1, ..., lo + n - 1)`. -/
def lcmFrom (lo : Nat) : Nat → Nat
  | 0 => 1
  | n + 1 => natLcm (lcmFrom lo n) (lo + n)

/-- LCM of all integers `k` with `lo ≤ k ≤ hi` (`1` when `hi < lo`). -/
def lcmRange (lo hi : Nat) : Nat :=
  match Nat.ble lo hi with
  | true => lcmFrom lo (hi - lo + 1)
  | false => 1

/-- Integer Beta denominator `(a + b + 1) * C(a + b, a)`. -/
def betaDen (a b : Nat) : Nat :=
  (a + b + 1) * binom (a + b) a

/-- Cleared-denominator alternating Nair sum `∑_{j=0}^b (-1)^j C(b, j) (M / (a + j + 1))`. -/
def betaSum (a b M : Nat) : Int :=
  sumInt (b + 1) (fun j => altSign j * ((binom b j : Nat) : Int) * ((natDiv M (a + j + 1) : Nat) : Int))

/-- Constructive search for a separating modulus `q ∈ [lo, lo + count - 1]` with `x % q ≠ y % q`. -/
def findSieveModulusAux (lo : Nat) : Nat → Nat → Nat → Option Nat
  | 0, _, _ => none
  | count + 1, x, y =>
    match natBeq (natMod x lo) (natMod y lo) with
    | false => some lo
    | true => findSieveModulusAux (lo + 1) count x y

/-- Constructive factorial-sieve modulus separator scanning `q ∈ [e + 1, 2 * e + 1]`. -/
def findSieveModulus (e x y : Nat) : Option Nat :=
  findSieveModulusAux (e + 1) (e + 1) x y

private theorem ndvd_refl (a : Nat) : a ∣ a :=
  ⟨1, (Nat.mul_one a).symm⟩

private theorem ndvd_zero (a : Nat) : a ∣ 0 :=
  ⟨0, (Nat.mul_zero a).symm⟩

private theorem ndvd_trans {a b c : Nat} (h1 : a ∣ b) (h2 : b ∣ c) : a ∣ c := by
  obtain ⟨k1, rfl⟩ := h1
  obtain ⟨k2, rfl⟩ := h2
  exact ⟨k1 * k2, nmul_assoc a k1 k2⟩

private theorem ndvd_add {d a b : Nat} (h1 : d ∣ a) (h2 : d ∣ b) : d ∣ a + b := by
  obtain ⟨k1, rfl⟩ := h1
  obtain ⟨k2, rfl⟩ := h2
  exact ⟨k1 + k2, (Nat.mul_add d k1 k2).symm⟩

private theorem ndvd_mul_left (d c : Nat) : d ∣ c * d :=
  ⟨c, Nat.mul_comm c d⟩

private theorem ndvd_mul_right (d c : Nat) : d ∣ d * c :=
  ⟨c, rfl⟩

private theorem ndvd_le {a b : Nat} (hb : 0 < b) (h : a ∣ b) : a ≤ b := by
  obtain ⟨k, rfl⟩ := h
  cases k with
  | zero => rw [Nat.mul_zero] at hb; exact False.elim (Nat.lt_irrefl 0 hb)
  | succ k =>
    have h1 : a * 1 ≤ a * (k + 1) := nmul_le_mul_left (Nat.zero_lt_succ k) a
    rw [Nat.mul_one] at h1
    exact h1

private theorem ndvd_antisymm {a b : Nat} (h1 : a ∣ b) (h2 : b ∣ a) : a = b := by
  cases a with
  | zero =>
    obtain ⟨k, hk⟩ := h1
    rw [Nat.zero_mul] at hk
    exact hk.symm
  | succ a =>
    cases b with
    | zero =>
      obtain ⟨k, hk⟩ := h2
      rw [Nat.zero_mul] at hk
      exact hk
    | succ b =>
      exact Nat.le_antisymm (ndvd_le (Nat.zero_lt_succ b) h1) (ndvd_le (Nat.zero_lt_succ a) h2)

private theorem ndvd_mul_div_exact {a b : Nat} (hb : 0 < b) (h : b ∣ a) :
    natDiv a b * b = a ∧ natMod a b = 0 := by
  obtain ⟨k, rfl⟩ := h
  have hspec := natDivMod_spec (b * k) b hb
  have heq : k * b + 0 = b * k := by rw [Nat.add_zero, Nat.mul_comm]
  have huniq := natDivMod_unique hspec.1 hb hspec.2 heq
  refine ⟨?_, huniq.2⟩
  rw [huniq.1, Nat.mul_comm]

private theorem gcdFuel_dvd_both (fuel a b : Nat) (hb : b < fuel) :
    gcdFuel fuel a b ∣ a ∧ gcdFuel fuel a b ∣ b := by
  induction fuel generalizing a b with
  | zero => exact False.elim (Nat.not_lt_zero b hb)
  | succ fuel ih =>
    cases b with
    | zero =>
      dsimp only [gcdFuel]
      exact ⟨ndvd_refl a, ndvd_zero a⟩
    | succ b =>
      dsimp only [gcdFuel]
      have hspec := natDivMod_spec a (b + 1) (Nat.zero_lt_succ b)
      have hlt : natMod a (b + 1) < fuel :=
        Nat.lt_of_lt_of_le hspec.1 (Nat.le_of_succ_le_succ hb)
      have ⟨hd1, hd2⟩ := ih (b + 1) (natMod a (b + 1)) hlt
      refine ⟨?_, hd1⟩
      have hcomb := ndvd_add (ndvd_trans hd1 (ndvd_mul_left (b + 1) (natDiv a (b + 1)))) hd2
      rw [hspec.2] at hcomb
      exact hcomb

theorem natGcd_dvd_both (a b : Nat) : natGcd a b ∣ a ∧ natGcd a b ∣ b :=
  gcdFuel_dvd_both (b + 1) a b (Nat.lt_succ_self b)

private theorem gcdFuel_pos (fuel a b : Nat) (hb : b < fuel) (hne : 0 < a ∨ 0 < b) :
    0 < gcdFuel fuel a b := by
  induction fuel generalizing a b with
  | zero => exact False.elim (Nat.not_lt_zero b hb)
  | succ fuel ih =>
    cases b with
    | zero =>
      dsimp only [gcdFuel]
      cases hne with
      | inl ha => exact ha
      | inr hz => exact False.elim (Nat.lt_irrefl 0 hz)
    | succ b =>
      dsimp only [gcdFuel]
      have hspec := natDivMod_spec a (b + 1) (Nat.zero_lt_succ b)
      have hlt : natMod a (b + 1) < fuel :=
        Nat.lt_of_lt_of_le hspec.1 (Nat.le_of_succ_le_succ hb)
      exact ih (b + 1) (natMod a (b + 1)) hlt (Or.inl (Nat.zero_lt_succ b))

private theorem natGcd_pos_left {a b : Nat} (ha : 0 < a) : 0 < natGcd a b :=
  gcdFuel_pos (b + 1) a b (Nat.lt_succ_self b) (Or.inl ha)

private theorem gcdFuel_bezout (fuel a b : Nat) (hb : b < fuel) :
    ∃ u v : Int, ((gcdFuel fuel a b : Nat) : Int) = u * (a : Int) + v * (b : Int) := by
  induction fuel generalizing a b with
  | zero => exact False.elim (Nat.not_lt_zero b hb)
  | succ fuel ih =>
    cases b with
    | zero =>
      dsimp only [gcdFuel]
      refine ⟨1, 0, ?_⟩
      rw [ione_mul, izero_mul, iadd_zero]
    | succ b =>
      dsimp only [gcdFuel]
      have hspec := natDivMod_spec a (b + 1) (Nat.zero_lt_succ b)
      have hlt : natMod a (b + 1) < fuel :=
        Nat.lt_of_lt_of_le hspec.1 (Nat.le_of_succ_le_succ hb)
      obtain ⟨u, v, huv⟩ := ih (b + 1) (natMod a (b + 1)) hlt
      refine ⟨v, u - v * ((natDiv a (b + 1) : Nat) : Int), ?_⟩
      have hrem : ((natMod a (b + 1) : Nat) : Int) =
          (a : Int) - ((natDiv a (b + 1) : Nat) : Int) * ((b + 1 : Nat) : Int) := by
        have hcast : ((natDiv a (b + 1) * (b + 1) + natMod a (b + 1) : Nat) : Int) = (a : Int) :=
          congrArg Int.ofNat hspec.2
        rw [ofNat_add, ofNat_mul] at hcast
        rw [← hcast, iadd_comm, iadd_sub_cancel]
      rw [huv, hrem, imul_sub, isub_mul, imul_assoc, isub_eq_add_neg, isub_eq_add_neg,
          iadd_comm (u * ((b + 1 : Nat) : Int)),
          iadd_assoc (v * (a : Int)),
          iadd_comm (-(v * (((natDiv a (b + 1) : Nat) : Int) * ((b + 1 : Nat) : Int)))) (u * ((b + 1 : Nat) : Int))]

theorem natGcd_bezout (a b : Nat) :
    ∃ u v : Int, ((natGcd a b : Nat) : Int) = u * (a : Int) + v * (b : Int) :=
  gcdFuel_bezout (b + 1) a b (Nat.lt_succ_self b)

private theorem int_mul_eq_ofNat_dvd {a m : Nat} (ha : 0 < a) (c : Int)
    (h : (m : Int) = (a : Int) * c) : a ∣ m := by
  cases c with
  | ofNat q =>
    refine ⟨q, Int.ofNat.inj ?_⟩
    change ((m : Nat) : Int) = ((a * q : Nat) : Int)
    rw [ofNat_mul]
    exact h
  | negSucc q =>
    have hneg : (a : Int) * Int.negSucc q = -(((a * (q + 1) : Nat) : Int)) := by
      have h1 : Int.negSucc q = -(((q + 1 : Nat) : Int)) := rfl
      rw [h1, imul_neg, ← ofNat_mul]
    rw [hneg] at h
    have hsum : (m : Int) + ((a * (q + 1) : Nat) : Int) = 0 := by
      rw [h, iadd_comm, iadd_neg_cancel]
    rw [← ofNat_add] at hsum
    have hz : m + a * (q + 1) = 0 := Int.ofNat.inj hsum
    have hpos : 0 < m + a * (q + 1) :=
      Nat.lt_of_lt_of_le (nmul_pos ha (Nat.zero_lt_succ q)) (nle_add_left m (a * (q + 1)))
    rw [hz] at hpos
    exact False.elim (Nat.lt_irrefl 0 hpos)

private theorem natLcm_pos {a b : Nat} (ha : 0 < a) (hb : 0 < b) : 0 < natLcm a b := by
  cases a with
  | zero => exact False.elim (Nat.lt_irrefl 0 ha)
  | succ a =>
    cases b with
    | zero => exact False.elim (Nat.lt_irrefl 0 hb)
    | succ b =>
      dsimp only [natLcm]
      have hgpos := natGcd_pos_left (b := b + 1) (Nat.zero_lt_succ a)
      have hda := (natGcd_dvd_both (a + 1) (b + 1)).1
      have hq := (ndvd_mul_div_exact hgpos hda).1
      have hqpos : 0 < natDiv (a + 1) (natGcd (a + 1) (b + 1)) := by
        cases hd : natDiv (a + 1) (natGcd (a + 1) (b + 1)) with
        | zero =>
          rw [hd, Nat.zero_mul] at hq
          cases hq
        | succ q => exact Nat.zero_lt_succ q
      exact nmul_pos hqpos (Nat.zero_lt_succ b)

theorem natLcm_universal (a b : Nat) (ha : 0 < a) (hb : 0 < b) :
    a ∣ natLcm a b ∧ b ∣ natLcm a b ∧ ∀ m, a ∣ m → b ∣ m → natLcm a b ∣ m := by
  have hmul : natLcm a b * natGcd a b = a * b := by
    cases a with
    | zero => exact False.elim (Nat.lt_irrefl 0 ha)
    | succ a =>
      cases b with
      | zero => exact False.elim (Nat.lt_irrefl 0 hb)
      | succ b =>
        dsimp only [natLcm]
        have hgpos := natGcd_pos_left (b := b + 1) (Nat.zero_lt_succ a)
        have hda := (natGcd_dvd_both (a + 1) (b + 1)).1
        rw [nmul_assoc, Nat.mul_comm (b + 1), ← nmul_assoc, (ndvd_mul_div_exact hgpos hda).1]
  have ha_dvd : a ∣ natLcm a b := by
    cases a with
    | zero => exact False.elim (Nat.lt_irrefl 0 ha)
    | succ a =>
      cases b with
      | zero => exact False.elim (Nat.lt_irrefl 0 hb)
      | succ b =>
        dsimp only [natLcm]
        have hgpos := natGcd_pos_left (b := b + 1) (Nat.zero_lt_succ a)
        have ⟨hda, hdb⟩ := natGcd_dvd_both (a + 1) (b + 1)
        obtain ⟨kb, hkb⟩ := hdb
        refine ⟨kb, ?_⟩
        conv => lhs; arg 2; rw [hkb]
        rw [← nmul_assoc, (ndvd_mul_div_exact hgpos hda).1]
  have hb_dvd : b ∣ natLcm a b := by
    cases a with
    | zero => exact False.elim (Nat.lt_irrefl 0 ha)
    | succ a =>
      cases b with
      | zero => exact False.elim (Nat.lt_irrefl 0 hb)
      | succ b =>
        dsimp only [natLcm]
        exact ndvd_mul_left (b + 1) _
  refine ⟨ha_dvd, hb_dvd, ?_⟩
  intro m hma hmb
  obtain ⟨ka, hka⟩ := hma
  obtain ⟨kb, hkb⟩ := hmb
  obtain ⟨u, v, huv⟩ := natGcd_bezout a b
  have hgpos := natGcd_pos_left (b := b) ha
  have hLpos := natLcm_pos ha hb
  have heq : ((natGcd a b : Nat) : Int) * (m : Int) =
      ((natGcd a b : Nat) : Int) * (((natLcm a b : Nat) : Int) * (u * (kb : Int) + v * (ka : Int))) := by
    conv => lhs; rw [huv]
    rw [iadd_mul]
    have ht1 : u * (a : Int) * (m : Int) = ((a * b : Nat) : Int) * (u * (kb : Int)) := by
      rw [hkb, ofNat_mul, ofNat_mul, imul_assoc u (a : Int), ← imul_assoc (a : Int) (b : Int),
          imul_comm u (((a : Int) * (b : Int)) * (kb : Int)), imul_assoc ((a : Int) * (b : Int)),
          imul_comm (kb : Int) u]
    have ht2 : v * (b : Int) * (m : Int) = ((a * b : Nat) : Int) * (v * (ka : Int)) := by
      rw [hka, ofNat_mul, ofNat_mul, imul_assoc v (b : Int), ← imul_assoc (b : Int) (a : Int),
          imul_comm (b : Int) (a : Int), imul_comm v (((a : Int) * (b : Int)) * (ka : Int)),
          imul_assoc ((a : Int) * (b : Int)), imul_comm (ka : Int) v]
    rw [ht1, ht2, ← imul_add, ← hmul, ofNat_mul, imul_comm ((natLcm a b : Nat) : Int), imul_assoc]
  have hcancel := imul_left_cancel_pos hgpos heq
  exact int_mul_eq_ofNat_dvd hLpos (u * (kb : Int) + v * (ka : Int)) hcancel

private theorem lcmFrom_pos (lo n : Nat) (hlo : 0 < lo) : 0 < lcmFrom lo n := by
  induction n with
  | zero => exact Nat.zero_lt_succ 0
  | succ n ih =>
    dsimp only [lcmFrom]
    exact natLcm_pos ih (Nat.lt_of_lt_of_le hlo (nle_add_right lo n))

private theorem lcmFrom_dvd_mem (lo n k : Nat) (hlo : 0 < lo)
    (h1 : lo ≤ k) (h2 : k < lo + n) : k ∣ lcmFrom lo n := by
  induction n with
  | zero =>
    rw [Nat.add_zero] at h2
    exact False.elim (Nat.lt_irrefl k (Nat.lt_of_lt_of_le h2 h1))
  | succ n ih =>
    dsimp only [lcmFrom]
    have hpos1 := lcmFrom_pos lo n hlo
    have hpos2 : 0 < lo + n := Nat.lt_of_lt_of_le hlo (nle_add_right lo n)
    have hu := natLcm_universal (lcmFrom lo n) (lo + n) hpos1 hpos2
    cases Nat.lt_or_ge k (lo + n) with
    | inl hlt => exact ndvd_trans (ih hlt) hu.1
    | inr hge =>
      have hk : k = lo + n := Nat.le_antisymm (Nat.le_of_succ_le_succ (by rw [← Nat.add_succ]; exact h2)) hge
      rw [hk]
      exact hu.2.1

private theorem lcmFrom_dvd_of_all (lo n m : Nat) (hlo : 0 < lo)
    (hall : ∀ k, lo ≤ k → k < lo + n → k ∣ m) : lcmFrom lo n ∣ m := by
  induction n with
  | zero => exact ⟨m, (Nat.one_mul m).symm⟩
  | succ n ih =>
    dsimp only [lcmFrom]
    have hpos1 := lcmFrom_pos lo n hlo
    have hpos2 : 0 < lo + n := Nat.lt_of_lt_of_le hlo (nle_add_right lo n)
    have hu := natLcm_universal (lcmFrom lo n) (lo + n) hpos1 hpos2
    apply hu.2.2 m
    · exact ih (fun k hk1 hk2 => hall k hk1 (Nat.lt_trans hk2 (by rw [Nat.add_succ]; exact Nat.lt_succ_self (lo + n))))
    · exact hall (lo + n) (nle_add_right lo n) (by rw [Nat.add_succ]; exact Nat.lt_succ_self (lo + n))

private theorem lcmRange_pos (lo hi : Nat) (hlo : 0 < lo) : 0 < lcmRange lo hi := by
  unfold lcmRange
  cases Nat.ble lo hi with
  | false => exact Nat.zero_lt_succ 0
  | true => exact lcmFrom_pos lo (hi - lo + 1) hlo

private theorem lcmRange_dvd_mem (lo hi k : Nat) (hlo : 0 < lo)
    (h1 : lo ≤ k) (h2 : k ≤ hi) : k ∣ lcmRange lo hi := by
  unfold lcmRange
  have hle : lo ≤ hi := Nat.le_trans h1 h2
  rw [Nat.ble_eq_true_of_le hle]
  apply lcmFrom_dvd_mem lo (hi - lo + 1) k hlo h1
  have heq : lo + (hi - lo + 1) = hi + 1 := by
    rw [← Nat.add_assoc, Nat.add_comm lo (hi - lo), nsub_add_cancel hle]
  rw [heq]
  exact Nat.succ_le_succ h2

private theorem lcmRange_dvd_of_all (lo hi m : Nat) (hlo : 0 < lo)
    (hall : ∀ k, lo ≤ k → k ≤ hi → k ∣ m) : lcmRange lo hi ∣ m := by
  unfold lcmRange
  cases hb : Nat.ble lo hi with
  | false => exact ⟨m, (Nat.one_mul m).symm⟩
  | true =>
    have hle := nble_true_le hb
    apply lcmFrom_dvd_of_all lo (hi - lo + 1) m hlo
    intro k hk1 hk2
    have heq : lo + (hi - lo + 1) = hi + 1 := by
      rw [← Nat.add_assoc, Nat.add_comm lo (hi - lo), nsub_add_cancel hle]
    rw [heq] at hk2
    exact hall k hk1 (Nat.le_of_succ_le_succ hk2)

private theorem powNat_add (b m n : Nat) : powNat b (m + n) = powNat b m * powNat b n := by
  induction n with
  | zero => rw [Nat.add_zero]; dsimp only [powNat]; rw [Nat.mul_one]
  | succ n ih =>
    rw [Nat.add_succ]
    dsimp only [powNat]
    rw [ih, nmul_assoc]

private theorem powNat_four_eq_two_double (e : Nat) : powNat 4 e = powNat 2 (2 * e) := by
  induction e with
  | zero => rfl
  | succ e ih =>
    dsimp only [powNat]
    rw [ih]
    have h2 : 2 * (e + 1) = 2 * e + 2 := by rw [Nat.mul_add, Nat.mul_one]
    rw [h2, powNat_add]
    rfl

private theorem fact_sq_le_symmetric (k d : Nat) :
    fact (k + d) * fact (k + d) ≤ fact k * fact (k + 2 * d) := by
  induction d with
  | zero => rw [Nat.mul_zero, Nat.add_zero]; exact Nat.le_refl _
  | succ d ih =>
    have h1 : k + (d + 1) = (k + d) + 1 := (Nat.add_assoc k d 1).symm
    have h2 : k + 2 * (d + 1) = (k + 2 * d + 1) + 1 := by
      rw [Nat.mul_add, Nat.mul_one, ← Nat.add_assoc]
    rw [h1, h2]
    change ((k + d + 1) * fact (k + d)) * ((k + d + 1) * fact (k + d)) ≤
      fact k * ((k + 2 * d + 2) * ((k + 2 * d + 1) * fact (k + 2 * d)))
    have hL : ((k + d + 1) * fact (k + d)) * ((k + d + 1) * fact (k + d)) =
        ((k + d + 1) * (k + d + 1)) * (fact (k + d) * fact (k + d)) := by
      rw [nmul_assoc, nmul_left_comm (fact (k + d)) (k + d + 1), ← nmul_assoc]
    have hR : fact k * ((k + 2 * d + 2) * ((k + 2 * d + 1) * fact (k + 2 * d))) =
        ((k + 2 * d + 2) * (k + 2 * d + 1)) * (fact k * fact (k + 2 * d)) := by
      rw [← nmul_assoc (k + 2 * d + 2), nmul_left_comm (fact k)]
    rw [hL, hR]
    have hdle : d ≤ 2 * d := by
      have h : 1 * d ≤ 2 * d := nmul_le_mul_right (Nat.le_succ_of_le (Nat.le_refl 1)) d
      rw [Nat.one_mul] at h
      exact h
    have hf1 : k + d + 1 ≤ k + 2 * d + 2 :=
      Nat.le_succ_of_le (nadd_le_add_right (nadd_le_add_left hdle k) 1)
    have hf2 : k + d + 1 ≤ k + 2 * d + 1 :=
      nadd_le_add_right (nadd_le_add_left hdle k) 1
    exact nmul_le_mul (nmul_le_mul hf1 hf2) ih

private theorem binom_le_central (e k : Nat) (hk : k ≤ 2 * e) :
    binom (2 * e) k ≤ binom (2 * e) e := by
  have h2e : 2 * e - e = e := by
    have h : 2 * e = e + e := by rw [Nat.mul_comm, Nat.mul_succ, Nat.mul_one]
    rw [h, nadd_sub_cancel]
  have hfact_le : fact e * fact e ≤ fact k * fact (2 * e - k) := by
    cases Nat.lt_or_ge k e with
    | inl hlt =>
      obtain ⟨d, hd⟩ := Nat.le.dest (Nat.le_of_lt hlt)
      have hsub : 2 * e - k = k + 2 * d := by
        have heq : 2 * e = k + (k + 2 * d) := by
          rw [← hd, Nat.mul_add, Nat.mul_comm 2 k, Nat.mul_succ k 1, Nat.mul_one,
              Nat.add_assoc k k (2 * d)]
        rw [heq, nadd_sub_cancel_left]
      rw [hsub, ← hd]
      exact fact_sq_le_symmetric k d
    | inr hge =>
      obtain ⟨d, hd⟩ := Nat.le.dest hge
      have hkle : k ≤ 2 * e := hk
      have hsub : 2 * e - k + d = e := by
        have h2 : 2 * e = e + e := by rw [Nat.mul_comm, Nat.mul_succ, Nat.mul_one]
        have hsum : e + (2 * e - k + d) = e + e := by
          calc
            e + (2 * e - k + d) = (2 * e - k) + (e + d) := by
              rw [← Nat.add_assoc, Nat.add_comm e (2 * e - k), Nat.add_assoc]
            _ = (2 * e - k) + k := by rw [hd]
            _ = 2 * e := nsub_add_cancel hkle
            _ = e + e := h2
        exact nadd_left_cancel hsum
      have hk_eq : k = (2 * e - k) + 2 * d := by
        calc
          k = e + d := hd.symm
          _ = (2 * e - k + d) + d := by rw [hsub]
          _ = (2 * e - k) + (d + d) := Nat.add_assoc _ d d
          _ = (2 * e - k) + 2 * d := by rw [Nat.mul_comm 2 d, Nat.mul_succ d 1, Nat.mul_one]
      have htarget := fact_sq_le_symmetric (2 * e - k) d
      rw [hsub, ← hk_eq, Nat.mul_comm (fact (2 * e - k)) (fact k)] at htarget
      exact htarget
  have hpos : 0 < fact e * fact e := nmul_pos (fact_pos e) (fact_pos e)
  have h1 := binom_mul_facts (2 * e) k hk
  have h2 := binom_mul_facts (2 * e) e (by
    have h : 2 * e = e + e := by rw [Nat.mul_comm, Nat.mul_succ, Nat.mul_one]
    rw [h]; exact nle_add_right e e)
  rw [h2e] at h2
  have hmul : (fact e * fact e) * binom (2 * e) k ≤ (fact e * fact e) * binom (2 * e) e := by
    rw [Nat.mul_comm (fact e * fact e) (binom (2 * e) k),
        Nat.mul_comm (fact e * fact e) (binom (2 * e) e), h2, ← h1]
    exact nmul_le_mul_left hfact_le (binom (2 * e) k)
  exact nle_of_mul_le_mul_left hpos hmul

theorem central_binom_scaled_lower (e : Nat) :
    powNat 4 e ≤ (2 * e + 1) * binom (2 * e) e := by
  rw [powNat_four_eq_two_double, ← sum_binom_eq_two_pow (2 * e), ← sumNat_const (2 * e + 1)]
  apply sumNat_le_sumNat
  intro k hk
  exact binom_le_central e k (Nat.le_of_succ_le_succ hk)

theorem factorial_sieve_lower_bound (e : Nat) :
    powNat 4 e * (fact e * fact e) ≤ fact (2 * e + 1) := by
  have h1 := nmul_le_mul_right (central_binom_scaled_lower e) (fact e * fact e)
  have h2e : 2 * e - e = e := by
    have h : 2 * e = e + e := by rw [Nat.mul_comm, Nat.mul_succ, Nat.mul_one]
    rw [h, nadd_sub_cancel]
  have hbm := binom_mul_facts (2 * e) e (by
    have h : 2 * e = e + e := by rw [Nat.mul_comm, Nat.mul_succ, Nat.mul_one]
    rw [h]; exact nle_add_right e e)
  rw [h2e] at hbm
  rw [nmul_assoc, hbm] at h1
  exact h1

private theorem betaSum_succ (a b M : Nat) :
    betaSum a (b + 1) M = betaSum a b M - betaSum (a + 1) b M := by
  unfold betaSum
  have hA : sumInt (b + 1) (fun j => altSign j * ((binom b j : Nat) : Int) *
        ((natDiv M (a + j + 1) : Nat) : Int)) =
      sumInt (b + 2) (fun j => match Nat.ble j b with
        | true => altSign j * ((binom b j : Nat) : Int) * ((natDiv M (a + j + 1) : Nat) : Int)
        | false => 0) := by
    change sumInt (b + 1) (fun j => altSign j * ((binom b j : Nat) : Int) * ((natDiv M (a + j + 1) : Nat) : Int)) =
      sumInt (b + 1) (fun j => match Nat.ble j b with
        | true => altSign j * ((binom b j : Nat) : Int) * ((natDiv M (a + j + 1) : Nat) : Int)
        | false => 0) +
      (match Nat.ble (b + 1) b with
        | true => altSign (b + 1) * ((binom b (b + 1) : Nat) : Int) * ((natDiv M (a + (b + 1) + 1) : Nat) : Int)
        | false => 0)
    have hf : Nat.ble (b + 1) b = false := by
      cases h : Nat.ble (b + 1) b with
      | false => rfl
      | true => exact False.elim (Nat.lt_irrefl b (nble_true_le h))
    rw [hf]
    dsimp only
    rw [iadd_zero]
    apply sumInt_congr
    intro j hj
    rw [Nat.ble_eq_true_of_le (Nat.le_of_succ_le_succ hj)]
  have hB : sumInt (b + 1) (fun j => altSign j * ((binom b j : Nat) : Int) *
        ((natDiv M (a + 1 + j + 1) : Nat) : Int)) =
      sumInt (b + 2) (fun j => match j with
        | 0 => 0
        | j' + 1 => altSign j' * ((binom b j' : Nat) : Int) * ((natDiv M (a + (j' + 1) + 1) : Nat) : Int)) := by
    rw [sumInt_succ_shift (b + 1), izero_add]
    apply sumInt_congr
    intro j _
    have ha : a + 1 + j = a + (j + 1) := by rw [Nat.add_assoc, Nat.add_comm 1 j]
    rw [ha]
  rw [hA, hB, ← sumInt_sub]
  apply sumInt_congr
  intro j hj
  cases j with
  | zero =>
    dsimp only
    rw [Nat.ble_eq_true_of_le (Nat.zero_le b), binom_zero_right, binom_zero_right]
    dsimp only
    rw [isub_eq_add_neg]
    change altSign 0 * ((1 : Nat) : Int) * ((natDiv M (a + 0 + 1) : Nat) : Int) =
      altSign 0 * ((1 : Nat) : Int) * ((natDiv M (a + 0 + 1) : Nat) : Int) + 0
    rw [iadd_zero]
  | succ j' =>
    have hj'b : j' ≤ b := Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ hj)
    cases Nat.lt_or_ge j' b with
    | inr hge =>
      have heq : j' = b := Nat.le_antisymm hj'b hge
      rw [heq]
      have hf : Nat.ble (b + 1) b = false := by
        cases h : Nat.ble (b + 1) b with
        | false => rfl
        | true => exact False.elim (Nat.lt_irrefl b (nble_true_le h))
      rw [hf]
      dsimp only
      rw [binom_self, binom_self, isub_eq_add_neg, izero_add]
      dsimp only [altSign]
      rw [ineg_mul, ineg_mul]
    | inl hlt =>
      rw [Nat.ble_eq_true_of_le hlt]
      dsimp only [binom, altSign]
      rw [ofNat_add, imul_add, iadd_mul, ineg_mul, ineg_mul, ineg_mul,
          isub_eq_add_neg, iadd_comm]

private theorem betaDen_rec1 (a b : Nat) :
    (b + 1) * betaDen a (b + 1) = (a + b + 2) * betaDen a b := by
  unfold betaDen
  have hpos : 0 < fact a * fact b := nmul_pos (fact_pos a) (fact_pos b)
  apply nmul_left_cancel hpos
  have ha1 : a + (b + 1) - a = b + 1 := by
    rw [nadd_sub_cancel_left]
  have ha2 : a + b - a = b := nadd_sub_cancel_left a b
  have hb1 := binom_mul_facts (a + (b + 1)) a (nle_add_right a (b + 1))
  rw [ha1] at hb1
  have hb2 := binom_mul_facts (a + b) a (nle_add_right a b)
  rw [ha2] at hb2
  have hL : (fact a * fact b) * ((b + 1) * ((a + (b + 1) + 1) * binom (a + (b + 1)) a)) =
      (a + b + 2) * fact (a + b + 1) := by
    have hstep : a + (b + 1) = a + b + 1 := (Nat.add_assoc a b 1).symm
    have hstep2 : a + (b + 1) + 1 = a + b + 2 := by rw [hstep]
    rw [hstep2]
    have hr : (fact a * fact b) * ((b + 1) * ((a + b + 2) * binom (a + (b + 1)) a)) =
        (a + b + 2) * (binom (a + (b + 1)) a * (fact a * fact (b + 1))) := by
      dsimp only [fact]
      rw [nmul_left_comm (fact a * fact b) (b + 1),
          nmul_left_comm (fact a * fact b) (a + b + 2),
          nmul_left_comm (b + 1) (a + b + 2),
          nmul_left_comm (b + 1) (fact a * fact b)]
      refine congrArg ((a + b + 2) * ·) ?_
      rw [Nat.mul_comm (b + 1) (binom (a + (b + 1)) a),
          ← nmul_assoc (fact a * fact b),
          Nat.mul_comm (fact a * fact b) (binom (a + (b + 1)) a),
          nmul_assoc (binom (a + (b + 1)) a),
          nmul_assoc (fact a) (fact b) (b + 1),
          Nat.mul_comm (fact b) (b + 1)]
    rw [hr, hb1, hstep]
  have hR : (fact a * fact b) * ((a + b + 2) * ((a + b + 1) * binom (a + b) a)) =
      (a + b + 2) * fact (a + b + 1) := by
    have hr : (fact a * fact b) * ((a + b + 2) * ((a + b + 1) * binom (a + b) a)) =
        (a + b + 2) * ((a + b + 1) * (binom (a + b) a * (fact a * fact b))) := by
      rw [nmul_left_comm (fact a * fact b) (a + b + 2),
          nmul_left_comm (fact a * fact b) (a + b + 1),
          Nat.mul_comm (fact a * fact b) (binom (a + b) a)]
    rw [hr, hb2]
    rfl
  rw [hL, hR]

private theorem betaDen_rec2 (a b : Nat) :
    (a + 1) * betaDen (a + 1) b = (a + b + 2) * betaDen a b := by
  unfold betaDen
  have hpos : 0 < fact a * fact b := nmul_pos (fact_pos a) (fact_pos b)
  apply nmul_left_cancel hpos
  have ha1 : a + 1 + b - (a + 1) = b := nadd_sub_cancel_left (a + 1) b
  have ha2 : a + b - a = b := nadd_sub_cancel_left a b
  have hb1 := binom_mul_facts (a + 1 + b) (a + 1) (nle_add_right (a + 1) b)
  rw [ha1] at hb1
  have hb2 := binom_mul_facts (a + b) a (nle_add_right a b)
  rw [ha2] at hb2
  have hL : (fact a * fact b) * ((a + 1) * ((a + 1 + b + 1) * binom (a + 1 + b) (a + 1))) =
      (a + b + 2) * fact (a + b + 1) := by
    have hstep : a + 1 + b = a + b + 1 := by
      rw [Nat.add_assoc a 1 b, Nat.add_comm 1 b, ← Nat.add_assoc]
    have hstep2 : a + 1 + b + 1 = a + b + 2 := by rw [hstep]
    rw [hstep2]
    have hr : (fact a * fact b) * ((a + 1) * ((a + b + 2) * binom (a + 1 + b) (a + 1))) =
        (a + b + 2) * (binom (a + 1 + b) (a + 1) * (fact (a + 1) * fact b)) := by
      dsimp only [fact]
      rw [nmul_left_comm (fact a * fact b) (a + 1),
          nmul_left_comm (fact a * fact b) (a + b + 2),
          nmul_left_comm (a + 1) (a + b + 2),
          nmul_left_comm (a + 1) (fact a * fact b)]
      refine congrArg ((a + b + 2) * ·) ?_
      rw [Nat.mul_comm (a + 1) (binom (a + 1 + b) (a + 1)),
          ← nmul_assoc (fact a * fact b),
          Nat.mul_comm (fact a * fact b) (binom (a + 1 + b) (a + 1)),
          nmul_assoc (binom (a + 1 + b) (a + 1)),
          Nat.mul_comm (fact a * fact b) (a + 1),
          ← nmul_assoc (a + 1) (fact a) (fact b)]
    rw [hr, hb1, hstep]
  have hR : (fact a * fact b) * ((a + b + 2) * ((a + b + 1) * binom (a + b) a)) =
      (a + b + 2) * fact (a + b + 1) := by
    have hr : (fact a * fact b) * ((a + b + 2) * ((a + b + 1) * binom (a + b) a)) =
        (a + b + 2) * ((a + b + 1) * (binom (a + b) a * (fact a * fact b))) := by
      rw [nmul_left_comm (fact a * fact b) (a + b + 2),
          nmul_left_comm (fact a * fact b) (a + b + 1),
          Nat.mul_comm (fact a * fact b) (binom (a + b) a)]
    rw [hr, hb2]
    rfl
  rw [hL, hR]

theorem nair_beta_cleared_identity (a b M : Nat)
    (hdvd : ∀ j, j ≤ b → (a + j + 1) ∣ M) :
    ((betaDen a b : Nat) : Int) * betaSum a b M = (M : Int) := by
  induction b generalizing a with
  | zero =>
    unfold betaDen betaSum
    dsimp only [sumInt, altSign, binom]
    rw [Nat.add_zero a, binom_self, Nat.mul_one, izero_add, ofNat_one, ione_mul, ione_mul,
        ← ofNat_mul, Nat.mul_comm]
    have h0 := hdvd 0 (Nat.le_refl 0)
    rw [Nat.add_zero] at h0
    rw [(ndvd_mul_div_exact (Nat.zero_lt_succ a) h0).1]
  | succ b ih =>
    apply imul_left_cancel_pos (Nat.zero_lt_succ b)
    rw [betaSum_succ, imul_sub, imul_sub, ← imul_assoc, ← imul_assoc, ← ofNat_mul,
        betaDen_rec1 a b]
    have hih1 : ((betaDen a b : Nat) : Int) * betaSum a b M = (M : Int) :=
      ih a (fun j hj => hdvd j (Nat.le_succ_of_le hj))
    have hih2 : ((betaDen (a + 1) b : Nat) : Int) * betaSum (a + 1) b M = (M : Int) :=
      ih (a + 1) (fun j hj => by
        have h := hdvd (j + 1) (Nat.succ_le_succ hj)
        have ha : a + (j + 1) + 1 = a + 1 + j + 1 := by
          rw [Nat.add_assoc a 1 j, Nat.add_comm 1 j, ← Nat.add_assoc]
        rw [← ha]
        exact h)
    have ht1 : (((a + b + 2) * betaDen a b : Nat) : Int) * betaSum a b M =
        ((a + b + 2 : Nat) : Int) * (M : Int) := by
      rw [ofNat_mul, imul_assoc, hih1]
    have ht2 : (((a + b + 2) * betaDen a b : Nat) : Int) * betaSum (a + 1) b M =
        ((a + 1 : Nat) : Int) * (M : Int) := by
      rw [← betaDen_rec2 a b, ofNat_mul, imul_assoc, hih2]
    rw [ht1, ht2, ← isub_mul]
    have hdiff : ((a + b + 2 : Nat) : Int) - ((a + 1 : Nat) : Int) = ((b + 1 : Nat) : Int) := by
      have hn : (a + 1) + (b + 1) = a + b + 2 := by
        rw [Nat.add_assoc a 1 (b + 1), Nat.add_comm 1 (b + 1), ← Nat.add_assoc, ← Nat.add_assoc]
      rw [← hn, ofNat_add, iadd_comm ((a + 1 : Nat) : Int), iadd_sub_cancel]
    rw [hdiff]

theorem nair_lcm_divisible_by_central (e : Nat) :
    ((2 * e + 1) * binom (2 * e) e) ∣ lcmRange (e + 1) (2 * e + 1) := by
  have h2e : e + e = 2 * e := by rw [Nat.mul_comm, Nat.mul_succ, Nat.mul_one]
  have hden_eq : betaDen e e = (2 * e + 1) * binom (2 * e) e := by
    unfold betaDen
    rw [h2e]
  have hden_pos : 0 < betaDen e e := by
    rw [hden_eq]
    have hge := central_binom_scaled_lower e
    have h4pos : 0 < powNat 4 e := by
      clear h2e hden_eq hge
      induction e with
      | zero => exact Nat.zero_lt_succ 0
      | succ e ih => exact nmul_pos ih (Nat.zero_lt_succ 3)
    exact Nat.lt_of_lt_of_le h4pos hge
  have hid := nair_beta_cleared_identity e e (lcmRange (e + 1) (2 * e + 1)) (fun j hj => by
    apply lcmRange_dvd_mem (e + 1) (2 * e + 1) (e + j + 1) (Nat.zero_lt_succ e)
    · have h1 : e + 1 = e + 0 + 1 := by rw [Nat.add_zero]
      rw [h1]
      exact nadd_le_add_right (nadd_le_add_left (Nat.zero_le j) e) 1
    · rw [← h2e]
      exact nadd_le_add_right (nadd_le_add_left hj e) 1)
  have hdvd := int_mul_eq_ofNat_dvd hden_pos (betaSum e e (lcmRange (e + 1) (2 * e + 1))) hid.symm
  rw [hden_eq] at hdvd
  exact hdvd

theorem nair_lcm_ge_four_pow (e : Nat) :
    powNat 4 e ≤ lcmRange (e + 1) (2 * e + 1) := by
  have hpos := lcmRange_pos (e + 1) (2 * e + 1) (Nat.zero_lt_succ e)
  exact Nat.le_trans (central_binom_scaled_lower e) (ndvd_le hpos (nair_lcm_divisible_by_central e))

theorem lcmRange_half_eq_full (e : Nat) :
    lcmRange (e + 1) (2 * e + 1) = lcmRange 1 (2 * e + 1) := by
  apply ndvd_antisymm
  · apply lcmRange_dvd_of_all (e + 1) (2 * e + 1) (lcmRange 1 (2 * e + 1)) (Nat.zero_lt_succ e)
    intro k hk1 hk2
    exact lcmRange_dvd_mem 1 (2 * e + 1) k (Nat.zero_lt_succ 0)
      (Nat.le_trans (Nat.succ_le_succ (Nat.zero_le e)) hk1) hk2
  · apply lcmRange_dvd_of_all 1 (2 * e + 1) (lcmRange (e + 1) (2 * e + 1)) (Nat.zero_lt_succ 0)
    have hstrong : ∀ d k, 1 ≤ k → k ≤ 2 * e + 1 → 2 * e + 1 - k ≤ d →
        k ∣ lcmRange (e + 1) (2 * e + 1) := by
      intro d
      induction d with
      | zero =>
        intro k _ hk2 hsub
        have hge : 2 * e + 1 ≤ k := by
          cases Nat.lt_or_ge k (2 * e + 1) with
          | inr h => exact h
          | inl hlt =>
            have hp := nsub_pos_of_lt hlt
            exact False.elim (Nat.lt_irrefl 0 (Nat.lt_of_lt_of_le hp hsub))
        have hk : k = 2 * e + 1 := Nat.le_antisymm hk2 hge
        rw [hk]
        apply lcmRange_dvd_mem (e + 1) (2 * e + 1) (2 * e + 1) (Nat.zero_lt_succ e)
        · have h2e : 2 * e = e + e := by rw [Nat.mul_comm, Nat.mul_succ, Nat.mul_one]
          rw [h2e]
          exact nadd_le_add_right (nle_add_right e e) 1
        · exact Nat.le_refl _
      | succ d ih =>
        intro k hk1 hk2 hsub
        cases Nat.lt_or_ge k (e + 1) with
        | inr hge =>
          exact lcmRange_dvd_mem (e + 1) (2 * e + 1) k (Nat.zero_lt_succ e) hge hk2
        | inl hlt =>
          have hke : k ≤ e := Nat.le_of_succ_le_succ hlt
          have h2k_le : 2 * k ≤ 2 * e + 1 :=
            Nat.le_succ_of_le (nmul_le_mul_left hke 2)
          have h2k_ge : 1 ≤ 2 * k :=
            Nat.le_trans hk1 (by
              have h : 1 * k ≤ 2 * k := nmul_le_mul_right (Nat.le_succ_of_le (Nat.le_refl 1)) k
              rw [Nat.one_mul] at h
              exact h)
          have hlt2k : k < 2 * k := by
            have h : 2 * k = k + k := by rw [Nat.mul_comm, Nat.mul_succ, Nat.mul_one]
            rw [h]
            have h0 : k + 0 < k + k := nadd_lt_add_left hk1 k
            rw [Nat.add_zero] at h0
            exact h0
          have hsub2 : 2 * e + 1 - 2 * k ≤ d := by
            have hlt_sub : 2 * e + 1 - 2 * k < 2 * e + 1 - k := by
              have hsum1 : (2 * e + 1 - 2 * k) + 2 * k = 2 * e + 1 := nsub_add_cancel h2k_le
              have hsum2 : (2 * e + 1 - k) + k = 2 * e + 1 := nsub_add_cancel hk2
              cases Nat.lt_or_ge (2 * e + 1 - 2 * k) (2 * e + 1 - k) with
              | inl h => exact h
              | inr hge' =>
                have hgt := nadd_lt_add_left hlt2k (2 * e + 1 - k)
                have hle := nadd_le_add_right hge' (2 * k)
                have hcontra := Nat.lt_of_lt_of_le hgt hle
                rw [hsum1, hsum2] at hcontra
                exact False.elim (Nat.lt_irrefl _ hcontra)
            exact Nat.le_of_succ_le_succ (Nat.lt_of_lt_of_le hlt_sub hsub)
          have hdvd2k := ih (2 * k) h2k_ge h2k_le hsub2
          exact ndvd_trans (ndvd_mul_left k 2) hdvd2k
    intro k hk1 hk2
    exact hstrong (2 * e + 1) k hk1 hk2 (Nat.sub_le (2 * e + 1) k)

private theorem natDist_pos_of_ne {x y : Nat} (h : x ≠ y) : 0 < natDist x y := by
  unfold natDist
  cases Nat.lt_or_ge x y with
  | inl hlt => exact Nat.lt_of_lt_of_le (nsub_pos_of_lt hlt) (nle_add_left (x - y) (y - x))
  | inr hge =>
    cases Nat.lt_or_ge y x with
    | inl hlt => exact Nat.lt_of_lt_of_le (nsub_pos_of_lt hlt) (nle_add_right (x - y) (y - x))
    | inr hge2 => exact False.elim (h (Nat.le_antisymm hge2 hge))

private theorem dvd_natDist_of_natMod_eq {q x y : Nat} (hq : 0 < q)
    (hmod : natMod x q = natMod y q) : q ∣ natDist x y := by
  have hle_case : ∀ a b, b ≤ a → natMod a q = natMod b q → q ∣ natDist a b := by
    intro a b hba hm
    unfold natDist
    rw [nsub_eq_zero_of_le hba, Nat.add_zero]
    have sa := natDivMod_spec a q hq
    have sb := natDivMod_spec b q hq
    have hqle : natDiv b q ≤ natDiv a q := by
      cases Nat.lt_or_ge (natDiv a q) (natDiv b q) with
      | inr h => exact h
      | inl hlt =>
        have h1 : natDiv a q * q + q ≤ natDiv b q * q := by
          have h0 : (natDiv a q + 1) * q ≤ natDiv b q * q := nmul_le_mul_right hlt q
          rw [nadd_mul, Nat.one_mul] at h0
          exact h0
        have h2 : a < natDiv a q * q + q := by
          have hlt' : natDiv a q * q + natMod a q < natDiv a q * q + q :=
            nadd_lt_add_left sa.1 (natDiv a q * q)
          rw [sa.2] at hlt'
          exact hlt'
        have h3 : natDiv b q * q ≤ b := by
          have hle' : natDiv b q * q ≤ natDiv b q * q + natMod b q :=
            nle_add_right (natDiv b q * q) (natMod b q)
          rw [sb.2] at hle'
          exact hle'
        have hcontra := Nat.lt_of_lt_of_le h2 (Nat.le_trans h1 h3)
        exact False.elim (Nat.lt_irrefl a (Nat.lt_of_lt_of_le hcontra hba))
    refine ⟨natDiv a q - natDiv b q, ?_⟩
    have hsum : q * (natDiv a q - natDiv b q) + b = a := by
      calc
        q * (natDiv a q - natDiv b q) + b
          = (natDiv a q - natDiv b q) * q + (natDiv b q * q + natMod b q) := by
              rw [Nat.mul_comm q, sb.2]
        _ = ((natDiv a q - natDiv b q) * q + natDiv b q * q) + natMod a q := by
              rw [← hm, ← Nat.add_assoc]
        _ = ((natDiv a q - natDiv b q) + natDiv b q) * q + natMod a q := by
              rw [← nadd_mul]
        _ = natDiv a q * q + natMod a q := by
              rw [nsub_add_cancel hqle]
        _ = a := sa.2
    calc
      a - b = (q * (natDiv a q - natDiv b q) + b) - b := by rw [hsum]
      _ = q * (natDiv a q - natDiv b q) := nadd_sub_cancel _ _
  cases Nat.le_total x y with
  | inl hxy =>
    have h := hle_case y x hxy hmod.symm
    have hcomm : natDist x y = natDist y x := Nat.add_comm (x - y) (y - x)
    rw [hcomm]
    exact h
  | inr hyx => exact hle_case x y hyx hmod

private theorem findSieveModulusAux_sound (lo count x y q : Nat)
    (h : findSieveModulusAux lo count x y = some q) :
    lo ≤ q ∧ q < lo + count ∧ natMod x q ≠ natMod y q := by
  induction count generalizing lo with
  | zero => cases h
  | succ count ih =>
    dsimp only [findSieveModulusAux] at h
    cases hb : natBeq (natMod x lo) (natMod y lo) with
    | false =>
      rw [hb] at h
      cases h
      refine ⟨Nat.le_refl q, ?_, natBeq_ne_of_false hb⟩
      rw [Nat.add_succ]
      exact Nat.lt_of_le_of_lt (nle_add_right q count) (Nat.lt_succ_self (q + count))
    | true =>
      rw [hb] at h
      have ⟨h1, h2, h3⟩ := ih (lo + 1) h
      refine ⟨Nat.le_trans (Nat.le_succ_of_le (Nat.le_refl lo)) h1, ?_, h3⟩
      have ha : lo + 1 + count = lo + (count + 1) := by
        rw [Nat.add_assoc, Nat.add_comm 1 count]
      rw [← ha]
      exact h2

private theorem findSieveModulusAux_none (lo count x y : Nat)
    (h : findSieveModulusAux lo count x y = none) :
    ∀ k, lo ≤ k → k < lo + count → natMod x k = natMod y k := by
  induction count generalizing lo with
  | zero =>
    intro k hk1 hk2
    rw [Nat.add_zero] at hk2
    exact False.elim (Nat.lt_irrefl k (Nat.lt_of_lt_of_le hk2 hk1))
  | succ count ih =>
    dsimp only [findSieveModulusAux] at h
    cases hb : natBeq (natMod x lo) (natMod y lo) with
    | false => rw [hb] at h; cases h
    | true =>
      rw [hb] at h
      intro k hk1 hk2
      cases Nat.lt_or_ge lo k with
      | inr hge =>
        have hk : k = lo := Nat.le_antisymm hge hk1
        rw [hk]
        exact natBeq_eq_of_true hb
      | inl hlt =>
        have ha : lo + 1 + count = lo + (count + 1) := by
          rw [Nat.add_assoc, Nat.add_comm 1 count]
        rw [← ha] at hk2
        exact ih (lo + 1) h k hlt hk2

theorem factorial_sieve_separating_modulus (e x y : Nat)
    (hne : x ≠ y) (hdist : natDist x y < powNat 4 e) :
    ∃ q, findSieveModulus e x y = some q ∧
      e + 1 ≤ q ∧ q ≤ 2 * e + 1 ∧ natMod x q ≠ natMod y q := by
  cases hres : findSieveModulus e x y with
  | some q =>
    have ⟨h1, h2, h3⟩ := findSieveModulusAux_sound (e + 1) (e + 1) x y q hres
    refine ⟨q, rfl, h1, ?_, h3⟩
    have hhi : e + 1 + (e + 1) = (2 * e + 1) + 1 := by
      have h2e : 2 * e = e + e := by rw [Nat.mul_comm, Nat.mul_succ, Nat.mul_one]
      rw [h2e, ← Nat.add_assoc, Nat.add_assoc e 1 e, Nat.add_comm 1 e, ← Nat.add_assoc]
    rw [hhi] at h2
    exact Nat.le_of_succ_le_succ h2
  | none =>
    have hall := findSieveModulusAux_none (e + 1) (e + 1) x y hres
    have hdvd_lcm : lcmRange (e + 1) (2 * e + 1) ∣ natDist x y := by
      apply lcmRange_dvd_of_all (e + 1) (2 * e + 1) (natDist x y) (Nat.zero_lt_succ e)
      intro k hk1 hk2
      have hhi : e + 1 + (e + 1) = (2 * e + 1) + 1 := by
        have h2e : 2 * e = e + e := by rw [Nat.mul_comm, Nat.mul_succ, Nat.mul_one]
        rw [h2e, ← Nat.add_assoc, Nat.add_assoc e 1 e, Nat.add_comm 1 e, ← Nat.add_assoc]
      have hmod := hall k hk1 (by rw [hhi]; exact Nat.succ_le_succ hk2)
      exact dvd_natDist_of_natMod_eq (Nat.lt_of_lt_of_le (Nat.zero_lt_succ e) hk1) hmod
    have hpos := natDist_pos_of_ne hne
    have hle := Nat.le_trans (nair_lcm_ge_four_pow e) (ndvd_le hpos hdvd_lcm)
    exact False.elim (Nat.lt_irrefl _ (Nat.lt_of_lt_of_le hdist hle))

end Order1Schmitt
