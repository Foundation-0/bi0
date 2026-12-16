import WFFolded.Base

namespace WFFolded
open Ring
variable {R : Type} [Ring R]

def cubic (a b c d x : R) := a+b*x+c*x*x+d*x*x*x

def Anti (h : R → R) := ∀ x, h (1-x) = 0-h x
def Corners (h : R → R) := h 0 = 0 ∧ h 1 = 0

theorem linearOdd (half : R) (unit : two*half = 1) : Anti (fun x => x-half) := by
  intro x
  change 1-x-half = 0-(x-half)
  rw [← unit]
  poly

theorem linearNonzero (half : R) (unit : two*half = 1) (nz : (1:R) ≠ 0) :
    (0:R)-half ≠ 0 := by
  intro h
  have k := undo (0:R) half
  rw [h, za] at k
  rw [k, mz] at unit
  exact nz unit.symm

variable {a b c d half : R}

theorem cornerCoeffs (corners : Corners (cubic a b c d)) :
    a = 0 ∧ b+c+d = 0 := by
  obtain ⟨l,r⟩ := corners
  unfold cubic at l r
  rw [mz, mz, mz, az, az, az] at l
  rw [l, za, mo, mo, mo, mo, mo, mo] at r
  exact ⟨l,r⟩

theorem cubicCoeffs (unit : two*half = 1)
    (odd : Anti (cubic a b c d)) (corners : Corners (cubic a b c d)) :
    a = 0 ∧ c = 0-three*b ∧ d = two*b := by
  obtain ⟨l,r⟩ := cornerCoeffs corners
  have e := odd two
  rw [show (1:R)-two = 0-1 by poly] at e
  have k : two*(d-two*b) = 0 := by
    calc
      _ = cubic a b c d (1+1)+cubic a b c d (0-1) -
          (four+1)*(b+c+d)-two*a := by unfold cubic; poly
      _ = 0 := by rw [← show (two:R) = 1+1 from rfl, e, r, l]; poly
  have hd : d = two*b := by
    apply divCancel unit
    calc
      _ = two*(d-two*b)+two*(two*b) := by poly
      _ = _ := by rw [k, za]
  rw [hd] at r
  refine ⟨l, ?_, hd⟩
  apply subIntro
  exact (show c+three*b = b+c+two*b by poly).trans r

theorem cubicUnique (unit : two*half = 1)
    (odd : Anti (cubic a b c d)) (corners : Corners (cubic a b c d)) (x : R) :
    cubic a b c d x = b*skew x := by
  obtain ⟨h,j,k⟩ := cubicCoeffs unit odd corners
  unfold cubic
  rw [h,j,k,expandSkew]
  poly

theorem quadraticZero (unit : two*half = 1)
    (odd : Anti (cubic a b c 0)) (corners : Corners (cubic a b c 0)) :
    a = 0 ∧ b = 0 ∧ c = 0 := by
  obtain ⟨h,j,k⟩ := cubicCoeffs unit odd corners
  have hb : b = 0 := divCancel unit (by rw [mz, ← k])
  rw [hb, mz, sz] at j
  exact ⟨h,hb,j⟩

theorem quarticLeading (x y : R) :
    skew x*(x-y) = two*x*x*x*x+(0-three-two*y)*x*x*x+(1+three*y)*x*x-y*x := by
  rw [expandSkew]
  poly

/- Weighted Bernstein coordinates. Write U_i,V_i for the two endpoint
   columns after multiplying row i by choose(n,i). The coefficients on
   the diagonal are U_0, V_i+U_{i+1}, V_n. Hence the neutral rows
   are consecutive edges (e_i,-e_{i+1}), with e_0=e_{n+1}=0.
   Fixation kills e_1,e_n. Folding negates and reverses the remaining
   n-2 entries. -/

def neg (a : R) := 0-a

theorem neutralEdge (u v : R) : v+u = 0 ↔ v = neg u := by
  constructor
  · exact subIntro
  · intro h; rw [h]; exact undo _ _

theorem negNeg (u : R) : neg (neg u) = u := by unfold neg; poly

theorem centerZero (unit : two*half = 1) (u : R) (h : u = neg u) : u = 0 := by
  apply divCancel unit
  rw [mz, show two*u = u+u by poly]
  exact (congrArg (· + u) h).trans (undo _ _)

def foldedEdges (xs : List R) := xs = (xs.map neg).reverse

theorem noEdges : foldedEdges ([] : List R) := rfl

theorem oneEdge (unit : two*half = 1) (u : R) : foldedEdges [u] ↔ u = 0 := by
  constructor
  · intro h; exact centerZero unit u (List.cons.inj h).1
  · intro h; rw [h]; change [(0:R)] = [0-0]; rw [sz]

theorem twoEdges (u v : R) : foldedEdges [u,v] ↔ v = neg u := by
  constructor
  · intro h; exact (List.cons.inj (List.cons.inj h).2).1
  · intro h; rw [h]; change [u,neg u] = [neg (neg u),neg u]; rw [negNeg]

theorem threeEdges (unit : two*half = 1) (u v w : R) :
    foldedEdges [u,v,w] ↔ v = 0 ∧ w = neg u := by
  constructor
  · intro h
    have e := List.cons.inj (List.cons.inj h).2
    exact ⟨centerZero unit v e.1,(List.cons.inj e.2).1⟩
  · rintro ⟨h,k⟩
    rw [h,k]
    change [u,0,neg u] = [neg (neg u),0-0,neg u]
    rw [negNeg, sz]

theorem fourEdges (u v w z : R) :
    foldedEdges [u,v,w,z] ↔ w = neg v ∧ z = neg u := by
  constructor
  · intro h
    have e := List.cons.inj (List.cons.inj (List.cons.inj h).2).2
    exact ⟨e.1,(List.cons.inj e.2).1⟩
  · rintro ⟨h,k⟩
    rw [h,k]
    change [u,v,neg v,neg u] = [neg (neg u),neg (neg v),neg v,neg u]
    rw [negNeg, negNeg]

/-- A coordinate chart with a linear inverse given by taking the first k
    entries. This certifies both spanning and independence. -/
def chart (R : Type) [Ring R] (n k : Nat) (build : List R → List R) :=
  (∀ xs, List.length xs = n-2 → foldedEdges xs → build (xs.take k) = xs) ∧
  (∀ cs, List.length cs = k → (build cs).length = n-2 ∧
    foldedEdges (build cs) ∧ (build cs).take k = cs)

def basis4 (cs : List R) : List R :=
  List.casesOn cs [] fun u _ => [u,neg u]
def basis5 (cs : List R) : List R :=
  List.casesOn cs [] fun u _ => [u,0,neg u]
def basis6 (cs : List R) : List R :=
  List.casesOn cs [] fun u tail =>
    List.casesOn tail [] fun v _ => [u,v,neg v,neg u]

macro "badLength" h:ident : tactic =>
  `(tactic| repeat' first | contradiction | replace $h := Nat.succ.inj $h)

theorem dim12 (n : Nat) (h : n-2 = 0) : chart R n 0 (fun _ => []) := by
  constructor
  · intro xs len _
    rw [h] at len
    cases xs <;> first | rfl | contradiction
  · intro cs len
    cases cs with
    | nil => exact ⟨h.symm,noEdges,rfl⟩
    | cons => badLength len

theorem dim3 (unit : two*half = 1) : chart R 3 0 (fun _ => [0]) := by
  constructor
  · intro xs len fold
    cases xs with
    | nil => badLength len
    | cons u us =>
      cases us with
      | cons => badLength len
      | nil => rw [(oneEdge unit u).mp fold]
  · intro cs len
    cases cs with
    | nil => exact ⟨rfl,(oneEdge unit 0).mpr rfl,rfl⟩
    | cons => badLength len

theorem dim4 : chart R 4 1 basis4 := by
  constructor
  · intro xs len fold
    cases xs with
    | nil => badLength len
    | cons u xs =>
    cases xs with
    | nil => badLength len
    | cons v xs =>
    cases xs with
    | cons => badLength len
    | nil =>
      have e := (twoEdges u v).mp fold
      rw [e]; rfl
  · intro cs len
    cases cs with
    | nil => badLength len
    | cons u cs =>
    cases cs with
    | cons => badLength len
    | nil =>
      exact ⟨rfl,(twoEdges u _).mpr rfl,rfl⟩

theorem dim5 (unit : two*half = 1) : chart R 5 1 basis5 := by
  constructor
  · intro xs len fold
    cases xs with
    | nil => badLength len
    | cons u xs =>
    cases xs with
    | nil => badLength len
    | cons v xs =>
    cases xs with
    | nil => badLength len
    | cons w xs =>
    cases xs with
    | cons => badLength len
    | nil =>
      have e := (threeEdges unit u v w).mp fold
      rw [e.1,e.2]; rfl
  · intro cs len
    cases cs with
    | nil => badLength len
    | cons u cs =>
    cases cs with
    | cons => badLength len
    | nil =>
      exact ⟨rfl,(threeEdges unit u _ _).mpr ⟨rfl,rfl⟩,rfl⟩

theorem dim6 : chart R 6 2 basis6 := by
  constructor
  · intro xs len fold
    cases xs with
    | nil => badLength len
    | cons u xs =>
    cases xs with
    | nil => badLength len
    | cons v xs =>
    cases xs with
    | nil => badLength len
    | cons w xs =>
    cases xs with
    | nil => badLength len
    | cons z xs =>
    cases xs with
    | cons => badLength len
    | nil =>
      have e := (fourEdges u v w z).mp fold
      rw [e.1,e.2]; rfl
  · intro cs len
    cases cs with
    | nil => badLength len
    | cons u cs =>
    cases cs with
    | nil => badLength len
    | cons v cs =>
    cases cs with
    | cons => badLength len
    | nil =>
      exact ⟨rfl,(fourEdges u _ _ _).mpr ⟨rfl,rfl⟩,rfl⟩
/-- The interior diagonal constraints on U₂,…,Uₙ₋₁ and V₁,…,Vₙ₋₂.
    The two adjacent endpoint entries U₁ and Vₙ₋₁ are forced to zero
    by the diagonal equations against the zero fixation rows. -/
def diagonal : List R → List R → Prop
  | [], vs => vs = []
  | u::us, vs => List.casesOn vs False fun v tail =>
      v+u = 0 ∧ diagonal us tail

theorem diagonalIff (us vs : List R) :
    diagonal us vs ↔ vs = us.map neg := by
  induction us generalizing vs with
  | nil => exact Iff.rfl
  | cons u us ih =>
    cases vs with
    | nil =>
      constructor
      · intro h; exact False.elim h
      · intro h; cases h
    | cons v vs =>
      change (v+u = 0 ∧ diagonal us vs) ↔ v::vs = neg u::us.map neg
      constructor
      · rintro ⟨h,k⟩
        rw [(neutralEdge u v).mp h,(ih vs).mp k]
      · intro h
        have e := List.cons.inj h
        exact ⟨(neutralEdge u v).mpr e.1,(ih vs).mpr e.2⟩

theorem foldedColumns (us vs : List R) :
    (diagonal us vs ∧ us = vs.reverse) ↔ (foldedEdges us ∧ vs = us.map neg) := by
  constructor
  · rintro ⟨h,k⟩
    have e := (diagonalIff us vs).mp h
    rw [e] at k
    exact ⟨k,e⟩
  · rintro ⟨h,k⟩
    exact ⟨(diagonalIff us vs).mpr k,by rw [k]; exact h⟩

theorem noTestLeThree (unit : two*half = 1) (us vs : List R)
    (small : us.length ≤ 1) (diag : diagonal us vs) (fold : us = vs.reverse) :
    us = [] ∧ vs = [] ∨ us = [0] ∧ vs = [0] := by
  obtain ⟨h,k⟩ := (foldedColumns us vs).mp ⟨diag,fold⟩
  rw [k]
  cases us with
  | nil => exact .inl ⟨rfl,rfl⟩
  | cons u us =>
    cases us with
    | nil =>
      rw [(oneEdge unit u).mp h]
      exact .inr ⟨rfl,congrArg (fun z : R => [z]) (sz 0)⟩
    | cons v vs =>
      have e : vs.length.succ ≤ 0 := Nat.le_of_succ_le_succ small
      exact False.elim (Nat.not_succ_le_zero _ e)
end WFFolded
