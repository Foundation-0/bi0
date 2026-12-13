import Init

namespace SleepConsolidation

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1000000

/- Arithmetic by differences of naturals. Cancellation of a common offset
   lets us reason about signed expressions without quotient constructions. -/
private theorem ndis (x y z : Nat) : (x+y)*z = x*z+y*z := by
  rw [Nat.mul_comm, Nat.mul_add, Nat.mul_comm z x, Nat.mul_comm z y]

private theorem nass (x y z : Nat) : x*y*z = x*(y*z) := by
  induction z with
  | zero => rfl
  | succ z ih => rw [Nat.mul_succ, ih, Nat.mul_succ y, Nat.mul_add]

private theorem nlc (x y z : Nat) : x*(y*z) = y*(x*z) := by
  rw [← nass, Nat.mul_comm x y, nass]

private theorem ncut (x y : Nat) : x+y-y = x := by
  induction y with
  | zero => rfl
  | succ y ih => rw [Nat.add_succ, Nat.succ_sub_succ, ih]

private abbrev D := Int.subNatNat

private theorem shift (a b k : Nat) : D (a+k) (b+k) = D a b := by
  induction k with
  | zero => rfl
  | succ k ih =>
    unfold D Int.subNatNat at *
    rw [Nat.add_succ, Nat.add_succ, Nat.succ_sub_succ, Nat.succ_sub_succ, ih]

private theorem dz (a : Nat) : D a 0 = ↑a := by
  exact Int.subNatNat_of_sub_eq_zero (Nat.zero_sub a)
private theorem zd (a : Nat) : D 0 a = -↑a := by cases a <;> rfl

private theorem diff (a b : Nat) : D a b = (a : Int) - ↑b := by
  cases b with
  | zero => exact dz a
  | succ b => rfl

private theorem rep (x : Int) : ∃ a b, x = D a b := by
  cases x with
  | ofNat a => exact ⟨a,0,(dz a).symm⟩
  | negSucc b => exact ⟨0,b+1,rfl⟩

private theorem reducePair (P : Nat → Nat → Prop)
    (up : ∀ a b k, P a b → P (a+k) (b+k))
    (left : ∀ a, P a 0) (right : ∀ b, P 0 b) (a b : Nat) : P a b := by
  cases Nat.le_total a b with
  | inl h =>
    obtain ⟨k,rfl⟩ := Nat.le.dest h
    rw [Nat.add_comm]
    have e := up 0 k a (right k)
    rw [Nat.zero_add] at e
    exact e
  | inr h =>
    obtain ⟨k,rfl⟩ := Nat.le.dest h
    rw [Nat.add_comm]
    have e := up k 0 b (left k)
    rw [Nat.zero_add] at e
    exact e

private theorem da (a b c d : Nat) : D a b + D c d = D (a+c) (b+d) := by
  revert a b c d
  refine reducePair (fun a b => ∀ c d, D a b + D c d = D (a+c) (b+d)) ?_ ?_ ?_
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

private theorem ac (x y : Int) : x+y=y+x := by
  obtain ⟨a,b,rfl⟩ := rep x
  obtain ⟨c,d,rfl⟩ := rep y
  rw [da, da, Nat.add_comm a, Nat.add_comm b]

private theorem aa (x y z : Int) : x+y+z=x+(y+z) := by
  obtain ⟨a,b,rfl⟩ := rep x
  obtain ⟨c,d,rfl⟩ := rep y
  obtain ⟨e,f,rfl⟩ := rep z
  rw [da, da, da, da, Nat.add_assoc, Nat.add_assoc]

private theorem al (x y z : Int) : x+(y+z)=y+(x+z) := by rw [← aa, ac x y, aa]
private theorem za (x : Int) : 0+x=x := by rw [ac, Int.add_zero]
private theorem an (x : Int) : x + -x = 0 := by
  cases x with
  | ofNat a => exact (diff a a).symm.trans (Int.subNatNat_self a)
  | negSucc b => exact Int.subNatNat_self (b+1)

private theorem cancel (x y : Int) : x + (-x + y) = y := by rw [← aa, an, za]
private theorem negUnique {x y : Int} (h : x+y=0) : -x=y := by
  calc
    -x = -x + (x+y) := by rw [h, Int.add_zero]
    _ = y := by rw [← aa, ac (-x), an, za]
private theorem negSum (x y : Int) : -(x+y) = -x + -y := by
  apply negUnique
  rw [aa, al y, cancel, an]
private theorem negD (a b : Nat) : -D a b = D b a := by
  apply negUnique
  rw [da, Nat.add_comm b]; exact Int.subNatNat_self _

private theorem mc (x y : Int) : x*y=y*x := by
  cases x <;> cases y
  · exact congrArg Int.ofNat (Nat.mul_comm ..)
  · exact congrArg Int.negOfNat (Nat.mul_comm ..)
  · exact congrArg Int.negOfNat (Nat.mul_comm ..)
  · exact congrArg Int.ofNat (Nat.mul_comm ..)
private theorem mz (x : Int) : 0*x=0 := by rw [mc, Int.mul_zero]
private theorem mo (x : Int) : x*1=x := by rw [mc, Int.one_mul]

private theorem mn (x y : Int) : (-x)*y= -(x*y) := by
  cases x with
  | ofNat a =>
    cases a with
    | zero => change 0*y= -(0*y); rw [mz]; rfl
    | succ a =>
      cases y with
      | ofNat b => rfl
      | negSucc b => exact (Int.neg_neg (↑((a+1)*(b+1) : Nat))).symm
  | negSucc a =>
    cases y with
    | ofNat b => exact (Int.neg_neg (↑((a+1)*b : Nat))).symm
    | negSucc b => rfl
private theorem nm (x y : Int) : x*(-y)= -(x*y) := by rw [mc, mn, mc y]

private theorem ma (x y z : Int) : x*y*z=x*(y*z) := by
  rcases Int.natAbs_eq x with h|h <;> rw [h]
  all_goals
    rcases Int.natAbs_eq y with g|g <;> rw [g]
    all_goals
      rcases Int.natAbs_eq z with e|e <;> rw [e] <;>
        simp only [-eq_self, mn, nm, ← Int.natCast_mul, nass] <;> rfl

private theorem ml (x y z : Int) : x*(y*z)=y*(x*z) := by rw [← ma, mc x y, ma]
private theorem dm (k a b : Nat) : (k : Int)*D a b = D (k*a) (k*b) := by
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

private theorem dist (x y z : Int) : x*(y+z)=x*y+x*z := by
  obtain ⟨a,b,rfl⟩ := rep y
  obtain ⟨c,d,rfl⟩ := rep z
  rcases Int.natAbs_eq x with h|h <;> rw [h] <;>
    simp only [-eq_self, mn, da, dm, Nat.mul_add, negD] <;> rfl

private theorem disr (x y z : Int) : (x+y)*z=x*z+y*z := by rw [mc, dist, mc z x, mc z y]
private theorem ds (x y z : Int) : x*(y-z)=x*y-x*z := by rw [Int.sub_eq_add_neg, dist, nm]; rfl
private theorem sd (x y z : Int) : (x-y)*z=x*z-y*z := by rw [mc, ds, mc z x, mc z y]



private theorem subCancel (x y : Int) : x-(x-y)=y := by
  rw [Int.sub_eq_add_neg, Int.sub_eq_add_neg, negSum, Int.neg_neg, cancel]
private theorem subAdd (x y : Int) : x-y+y=x := by
  rw [Int.sub_eq_add_neg, aa, ac (-y), an, Int.add_zero]
private theorem addSub (x y : Int) : x+y-y=x := by
  rw [Int.sub_eq_add_neg, aa, an, Int.add_zero]
private theorem subBoth (x y z : Int) : (x+y)-(x+z)=y-z := by
  rw [Int.sub_eq_add_neg, negSum, aa, al y, cancel]; rfl
private theorem zeroSub (x : Int) : 0-x= -x := za _
private theorem subZero (x : Int) : x-0=x := Int.add_zero _
private theorem negSub (x y : Int) : -(x-y)=y-x := by
  rw [Int.sub_eq_add_neg, negSum, Int.neg_neg, ac]; rfl

private theorem ltSub {x y : Int} : x < y ↔ 0 < y-x := by
  change Int.NonNeg (y-(x+1)) ↔ Int.NonNeg (y-x-1)
  rw [Int.sub_eq_add_neg, negSum, ← aa]
  exact Iff.rfl

private theorem posCast {x : Int} : 0 < x ↔ ∃ k : Nat, x = ↑(k+1) := by
  constructor
  · intro h
    obtain ⟨k,e⟩ := (Int.nonneg_def (a := x-1)).mp h
    exact ⟨k, (subAdd x 1).symm.trans (congrArg (· + 1) e)⟩
  · rintro ⟨k,rfl⟩
    change Int.NonNeg ((k : Int)+1-1)
    rw [addSub]
    exact .mk k

private theorem posN {n : Nat} (h : 0 < n) : (0 : Int) < n := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt h)
  exact posCast.mpr ⟨k,rfl⟩

private theorem nnCast {x : Int} : 0 ≤ x ↔ ∃ k : Nat, x = ↑k := by
  change Int.NonNeg (x-0) ↔ _
  rw [subZero]
  exact Int.nonneg_def

private theorem nonneg {x : Int} (h : 0 < x) : 0 ≤ x := by
  obtain ⟨k,e⟩ := posCast.mp h
  exact nnCast.mpr ⟨_,e⟩
private theorem posAdd {x y : Int} (h : 0 < x) (g : 0 < y) : 0 < x+y := by
  obtain ⟨k,rfl⟩ := posCast.mp h
  obtain ⟨m,rfl⟩ := posCast.mp g
  exact posCast.mpr ⟨k+1+m,rfl⟩
private theorem posMul {x y : Int} (h : 0 < x) (g : 0 < y) : 0 < x*y := by
  obtain ⟨k,rfl⟩ := posCast.mp h
  obtain ⟨m,rfl⟩ := posCast.mp g
  exact posN (Nat.mul_pos (Nat.succ_pos k) (Nat.succ_pos m))
private theorem ltMul {x y z : Int} (h : x < y) (g : 0 < z) : x*z < y*z := by
  apply ltSub.mpr
  rw [← sd]
  exact posMul (ltSub.mp h) g
private theorem ltChain {x y z : Int} (h : x < y) (g : y < z) : x < z := by
  have e := posAdd (ltSub.mp g) (ltSub.mp h)
  rw [Int.sub_eq_add_neg (a := y), ← aa, subAdd] at e
  exact ltSub.mpr e

private theorem notPos {x : Int} (h : x ≤ 0) (g : 0 < x) : False := by
  obtain ⟨k,rfl⟩ := posCast.mp g
  change Int.NonNeg (0 - (↑(k+1) : Int)) at h
  rw [zeroSub] at h
  change Int.NonNeg (Int.negSucc k) at h
  cases h

private theorem leZero {x : Int} (h : ¬0 < x) : x ≤ 0 := by
  change Int.NonNeg (0-x)
  rw [zeroSub]
  cases x with
  | ofNat n =>
    cases n with
    | zero => exact .mk 0
    | succ k => exact False.elim (h (posCast.mpr ⟨k,rfl⟩))
  | negSucc k => exact .mk _
private theorem reflectPos {c x : Int} (hc : 0 < c) (hx : 0 < c*x) : 0 < x := by
  by_cases h : 0 < x
  · exact h
  obtain ⟨n,e⟩ := Int.nonneg_def.mp (leZero h)
  rw [zeroSub] at e
  obtain ⟨k,rfl⟩ := posCast.mp hc
  refine False.elim (notPos ?_ hx)
  change Int.NonNeg (0 - ↑(k+1)*x)
  rw [zeroSub, ← nm, e]
  exact .mk _
private theorem reflectNeg {c x : Int} (hc : 0 < c) (hx : c*x < 0) : x < 0 := by
  apply ltSub.mpr
  apply reflectPos hc
  rw [ds, Int.mul_zero]
  exact ltSub.mp hx

private theorem powNext (x : Int) (hx : 0 < x) (k : Nat) : x^(k+1)=x^k*x := by
  obtain ⟨m,rfl⟩ := posCast.mp hx
  rfl
private theorem powPos {x : Int} (h : 0 < x) (k : Nat) : 0 < x^k := by
  obtain ⟨m,rfl⟩ := posCast.mp h
  exact posN (Nat.pow_pos (Nat.succ_pos m))
private theorem powLt {x y : Int} (h : 0 < x) (g : x < y) {k : Nat} (hk : 0 < k) :
    x^k < y^k := by
  obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk)
  have f := ltChain h g
  induction l with
  | zero =>
    rw [powNext x h, powNext y f]
    obtain ⟨m,rfl⟩ := posCast.mp h
    obtain ⟨n,rfl⟩ := posCast.mp f
    change 1 * _ < 1 * _
    rw [Int.one_mul, Int.one_mul]; exact g
  | succ l ih =>
    rw [powNext x h, powNext y f]
    apply ltChain (ltMul (ih (Nat.succ_pos _)) h)
    rw [mc, mc _ y]
    exact ltMul g (powPos f _)

abbrev Vec (n : Nat) := Fin n → Int
abbrev Mat (n : Nat) := Fin n → Vec n
variable {n : Nat}

def vsum : {n : Nat} → Vec n → Int
  | 0, _ => 0
  | m+1, f => vsum (fun i : Fin m => f i.castSucc) + f ⟨m,Nat.lt_succ_self m⟩

def vecAdd (x y : Vec n) : Vec n := fun i => x i + y i
def vecSub (x y : Vec n) : Vec n := fun i => x i - y i
def vecScale (c : Int) (x : Vec n) : Vec n := fun i => c*x i
def dot (x y : Vec n) := vsum (fun i => x i*y i)
def normSq (x : Vec n) := dot x x
def matVec (H : Mat n) (x : Vec n) : Vec n := fun i => dot (H i) x
def quadForm (H : Mat n) (x : Vec n) := dot x (matVec H x)
def Symmetric (H : Mat n) := ∀ i j, H i j = H j i

theorem vsum_congr {f g : Vec n} (h : ∀ i, f i = g i) : vsum f = vsum g := by
  induction n with
  | zero => rfl
  | succ m ih => rw [vsum, vsum, ih (fun i => h i.castSucc), h]

theorem vsum_const (c : Int) : vsum (fun _ : Fin n => c) = ↑n*c := by
  induction n with
  | zero => exact (mz c).symm
  | succ m ih => rw [vsum, ih, Int.natCast_succ, disr, Int.one_mul]

theorem vsum_add (x y : Vec n) : vsum (fun i => x i+y i)=vsum x+vsum y := by
  induction n with
  | zero => rfl
  | succ m ih =>
    rw [vsum, vsum, vsum, ih (fun i => x i.castSucc) (fun i => y i.castSucc)]
    (simp only [-eq_self, ma, ml, mc, Int.mul_zero, mz, Int.one_mul, mo, aa, al, ac, Int.add_zero, za, Int.neg_neg, Int.neg_zero] <;> rfl)

theorem vsum_scale (c : Int) (x : Vec n) : vsum (fun i => c*x i)=c*vsum x := by
  induction n with
  | zero => exact (Int.mul_zero c).symm
  | succ m ih => rw [vsum, vsum, ih (fun i => x i.castSucc), dist]

theorem vsum_exchange {m : Nat} (f : Fin n → Fin m → Int) :
    vsum (fun i => vsum (f i)) = vsum (fun j => vsum (fun i => f i j)) := by
  induction n with
  | zero => exact (vsum_const 0 |>.trans (Int.mul_zero _)).symm
  | succ k ih =>
    rw [vsum, ih (fun i => f i.castSucc), ← vsum_add]
    rfl

theorem dot_comm (x y : Vec n) : dot x y=dot y x := vsum_congr fun _ => mc _ _
theorem dot_congr {x y : Vec n} (z : Vec n) (h : ∀ i, x i=y i) :
    dot z x=dot z y := vsum_congr fun i => congrArg (z i * ·) (h i)
theorem dot_add (x y z : Vec n) : dot x (vecAdd y z) = dot x y + dot x z := by
  unfold dot
  rw [← vsum_add]
  exact vsum_congr fun i => dist (x i) (y i) (z i)
theorem dot_scale (x y : Vec n) (c : Int) : dot x (vecScale c y) = c*dot x y := by
  unfold dot
  rw [← vsum_scale]
  exact vsum_congr fun i => ml (x i) c (y i)
theorem dot_sub (x y z : Vec n) : dot x (vecSub y z) = dot x y - dot x z := by
  have e := dot_add x y (vecScale (-1) z)
  rw [dot_scale, mn, Int.one_mul] at e
  refine Eq.trans (dot_congr x ?_) e
  intro i
  unfold vecSub vecAdd vecScale
  rw [mn, Int.one_mul]; rfl

theorem dot_zero {x : Vec n} (y : Vec n) (h : ∀ i, x i=0) : dot y x=0 := by
  unfold dot
  refine Eq.trans (vsum_congr (g := fun _ => 0) ?_) ((vsum_const _).trans (Int.mul_zero _))
  intro i
  rw [h, Int.mul_zero]

theorem symmetric_exchange {H : Mat n} (s : Symmetric H) (x y : Vec n) :
    dot x (matVec H y) = dot y (matVec H x) := by
  let f := fun i j => x i * (H i j * y j)
  calc
    _ = vsum (fun i => vsum (f i)) := vsum_congr fun i => (vsum_scale _ _).symm
    _ = _ := vsum_exchange f
    _ = dot y (matVec H x) := by
      apply vsum_congr
      intro j
      unfold matVec dot
      rw [← vsum_scale]
      apply vsum_congr
      intro i
      unfold f
      rw [s i j]
      (simp only [-eq_self, ma, ml, mc, Int.mul_zero, mz, Int.one_mul, mo, aa, al, ac, Int.add_zero, za, Int.neg_neg, Int.neg_zero] <;> rfl)


/- Protected and uniform scaling, both cleared by the same denominator. -/
def shyScaled (a b : Int) (t u : Vec n) := vecAdd (vecScale b t) (vecScale a u)
def uniformScaled (a : Int) (w : Vec n) := vecScale a w
def loss (H : Mat n) (b : Int) (w y : Vec n) := quadForm H (vecSub y (vecScale b w))

theorem shy_diff_eq (a b : Int) (t u : Vec n) (i : Fin n) :
    vecSub (shyScaled a b t u) (vecScale b (vecAdd t u)) i = (a-b)*u i := by
  change (b*t i+a*u i)-b*(t i+u i)=_
  rw [dist, subBoth, sd]

theorem quad_congr (H : Mat n) {x y : Vec n} (h : ∀ i, x i=y i) :
    quadForm H x = quadForm H y := by
  unfold quadForm
  rw [dot_congr x (x := matVec H x) (y := matVec H y) (fun i => dot_congr (H i) h), dot_comm,
      dot_congr _ h, dot_comm]

theorem quad_scale (H : Mat n) (x : Vec n) (c : Int) :
    quadForm H (vecScale c x)=c*c*quadForm H x := by
  unfold quadForm
  rw [dot_congr _ (x := matVec H (vecScale c x)) (y := vecScale c (matVec H x)) (fun i => dot_scale (H i) x c),
    dot_scale, dot_comm, dot_scale, dot_comm, ma]

theorem shy_zero_calibration_loss {H : Mat n} (a b : Int) (t u : Vec n)
    (h : ∀ i, matVec H u i=0) :
    loss H b (vecAdd t u) (shyScaled a b t u) = 0 := by
  unfold loss
  rw [quad_congr H (y := vecScale (a-b) u) (shy_diff_eq a b t u), quad_scale,
    quadForm, dot_zero u h, Int.mul_zero]

theorem norm_add_orth {t u : Vec n} (h : dot t u=0) :
    normSq (vecAdd t u)=normSq t+normSq u := by
  unfold normSq
  rw [dot_add, dot_comm, dot_add, dot_comm (vecAdd t u) u, dot_add, dot_comm u t,
    h, Int.add_zero, za]

theorem norm_scale (c : Int) (x : Vec n) : normSq (vecScale c x) = c*c*normSq x := by
  unfold normSq
  rw [dot_scale, dot_comm, dot_scale, ma]

theorem shy_energy_identity (a b : Int) {t u : Vec n} (h : dot t u=0) :
    normSq (shyScaled a b t u) = b*b*normSq t+a*a*normSq u := by
  have g : dot (vecScale b t) (vecScale a u)=0 := by
    rw [dot_scale, dot_comm, dot_scale, dot_comm, h, Int.mul_zero, Int.mul_zero]
  rw [shyScaled, norm_add_orth g, norm_scale, norm_scale]

theorem shy_energy_drop_identity (a b : Int) {t u : Vec n} (h : dot t u=0) :
    b*b*normSq (vecAdd t u)-normSq (shyScaled a b t u) = (b*b-a*a)*normSq u := by
  rw [shy_energy_identity a b h, norm_add_orth h, dist, subBoth, sd]

theorem shy_strict_energy_contraction {a b : Int} {t u : Vec n} (h : dot t u=0)
    (ha : 0 < a) (hb : a < b) (hu : 0 < normSq u) :
    normSq (shyScaled a b t u) < b*b*normSq (vecAdd t u) := by
  apply ltSub.mpr
  rw [shy_energy_drop_identity a b h]
  have g := ltMul hb (ltChain ha hb)
  rw [mc a b] at g
  exact posMul (ltSub.mp (ltChain (ltMul hb ha) g)) hu

def cycles (c : Int) (v : Vec n) : Nat → Vec n
  | 0 => v
  | k+1 => vecScale c (cycles c v k)
def shyIter (a b : Int) (t u : Vec n) (k : Nat) := vecAdd (cycles b t k) (cycles a u k)

theorem cycles_formula {c : Int} (h : 0 < c) (x : Vec n) (k : Nat) (i : Fin n) :
    cycles c x k i = c^k*x i := by
  induction k with
  | zero =>
    obtain ⟨m,rfl⟩ := posCast.mp h
    exact (Int.one_mul _).symm
  | succ k ih => rw [cycles, vecScale, ih, powNext c h, ma, ml]

theorem shy_iterated_formula {a b : Int} (ha : 0 < a) (hb : a < b)
    (t u : Vec n) (k : Nat) (i : Fin n) :
    shyIter a b t u k i = b^k*t i + a^k*u i := by
  rw [shyIter, vecAdd, cycles_formula (ltChain ha hb), cycles_formula ha]

theorem shy_iterated_zero_loss {a b : Int} (ha : 0 < a) (hb : a < b)
    {H : Mat n} (t u : Vec n) (h : ∀ i, matVec H u i=0) (k : Nat) :
    loss H (b^k) (vecAdd t u) (shyIter a b t u k)=0 := by
  refine Eq.trans (quad_congr H ?_) (shy_zero_calibration_loss (a^k) (b^k) t u h)
  intro i
  unfold vecSub
  rw [shy_iterated_formula ha hb]; rfl

theorem shy_iterated_strict_contraction {a b : Int} (ha : 0 < a) (hb : a < b)
    {t u : Vec n} (h : dot t u=0) (hu : 0 < normSq u) {k : Nat} (hk : 0 < k) :
    normSq (shyIter a b t u k) < b^k*b^k*normSq (vecAdd t u) := by
  have e : normSq (shyIter a b t u k) = normSq (shyScaled (a^k) (b^k) t u) := by
    apply vsum_congr
    intro i
    rw [shy_iterated_formula ha hb]; rfl
  rw [e]
  exact shy_strict_energy_contraction h (powPos ha _) (powLt ha hb hk) hu

def magnitude (z : Int) : Int := z.natAbs
theorem shy_untagged_coord_contraction {a b : Int} (ha : 0 < a) (hb : a < b)
    (t u : Vec n) (i : Fin n) (ht : t i=0) (hu : u i ≠ 0) :
    magnitude (shyScaled a b t u i) < b*magnitude (vecAdd t u i) := by
  unfold shyScaled vecAdd vecScale
  rw [ht, Int.mul_zero, za, za]
  have g : 0 < (u i).natAbs := by
    cases e : u i with
    | ofNat k => exact Nat.pos_of_ne_zero (fun h => hu (e.trans (congrArg Int.ofNat h)))
    | negSucc k => exact Nat.succ_pos _
  have f : magnitude (a*u i)=a*magnitude (u i) := by
    rcases Int.natAbs_eq (u i) with e|e <;> conv => lhs; rw [e]
    · obtain ⟨m,rfl⟩ := posCast.mp ha
      rfl
    · rw [nm, magnitude, Int.natAbs_neg]
      obtain ⟨m,rfl⟩ := posCast.mp ha
      rfl
  rw [f]
  exact ltMul hb (posN g)

theorem uniform_shrinkage_loss_identity {H : Mat n} (s : Symmetric H)
    (a b : Int) (t u : Vec n) (h : ∀ i, matVec H u i=0) :
    loss H b (vecAdd t u) (uniformScaled a (vecAdd t u)) = (a-b)*(a-b)*quadForm H t := by
  have e : ∀ i, matVec H (vecAdd t u) i=matVec H t i := by
    intro i
    unfold matVec at *
    rw [dot_add, h, Int.add_zero]
  unfold loss
  rw [quad_congr H (x := vecSub (uniformScaled a (vecAdd t u)) (vecScale b (vecAdd t u))) (y := vecScale (a-b) (vecAdd t u)) (fun i => (sd a b _).symm),
    quad_scale, quadForm, dot_congr _ e, dot_comm, dot_add, dot_comm _ u,
    symmetric_exchange s u t, dot_zero t h, Int.add_zero, dot_comm]
  rfl

theorem uniform_shrinkage_strict_positive_loss {H : Mat n} (s : Symmetric H)
    {a b : Int} (_ha : 0 < a) (hb : a < b) (t u : Vec n) (h : ∀ i, matVec H u i=0)
    (ht : 0 < quadForm H t) :
    0 < loss H b (vecAdd t u) (uniformScaled a (vecAdd t u)) ∧
    loss H b (vecAdd t u) (shyScaled a b t u)=0 := by
  refine ⟨?_, shy_zero_calibration_loss a b t u h⟩
  rw [uniform_shrinkage_loss_identity s a b t u h, ← negSub b a, mn, nm, Int.neg_neg]
  exact posMul (posMul (ltSub.mp hb) (ltSub.mp hb)) ht

def curvature : Mat 4 := fun i j => if i=j then
  (if i.val=0 then 2 else if i.val=1 then 3 else 0) else 0
def tagged : Vec 4 := fun i => if i.val=0 then 2 else if i.val=1 then -1 else 0
def clutter : Vec 4 := fun i => if i.val=2 then 8 else if i.val=3 then -5 else 0
def larger (x y : Int) := if x < y then y else x
def peak4 (v : Vec 4) := larger (larger (magnitude (v ⟨0,by decide⟩)) (magnitude (v ⟨1,by decide⟩)))
  (larger (magnitude (v ⟨2,by decide⟩)) (magnitude (v ⟨3,by decide⟩)))

theorem shy_untagged_vs_uniform_witness :
    let w := vecAdd tagged clutter
    let y := shyScaled 3 4 tagged clutter
    dot tagged clutter=0 ∧ (∀ i, matVec curvature clutter i=0) ∧
    loss curvature 4 w y=0 ∧ 0 < loss curvature 4 w (uniformScaled 3 w) ∧
    normSq y < 16*normSq w ∧ peak4 y < 4*peak4 w := by decide

theorem shy_missing_tag_positive_loss_witness :
    let t : Vec 4 := fun i => if i.val=0 then 2 else 0
    let u := vecSub (vecAdd tagged clutter) t
    loss curvature 4 (vecAdd t u) (shyScaled 3 4 t u)=3 ∧
    0 < loss curvature 4 (vecAdd t u) (shyScaled 3 4 t u) := by decide


/- Full Hebbian outer products, including the diagonal. -/
abbrev Field (n : Nat) := Vec n → Vec n
def IsBipolar (x : Vec n) := ∀ i, x i=1 ∨ x i= -1
def hebbianApply (v x : Vec n) := vecScale (dot v x) v
def hebbianSum {m : Nat} (pats : Fin m → Vec n) (x : Vec n) : Vec n :=
  fun i => vsum (fun j => hebbianApply (pats j) x i)
def hebbian3 (a b c x : Vec n) :=
  vecAdd (vecAdd (hebbianApply a x) (hebbianApply b x)) (hebbianApply c x)
def remApply (W : Field n) (u : Vec n) (p q : Int) (x : Vec n) :=
  vecSub (vecScale q (W x)) (vecScale p (hebbianApply u x))
def negQuad (W : Field n) (x : Vec n) := -dot x (W x)
def Stable (W : Field n) (x : Vec n) := ∀ i, 0 < x i*W x i
def Unstable (W : Field n) (x : Vec n) := ∃ i, x i*W x i < 0

variable (W : Field n) {u v : Vec n} (p q : Int)

theorem rem_orth_preserves_true_field (h : dot u v=0) (i : Fin n) :
    remApply W u p q v i = vecScale q (W v) i := by
  change q*W v i - p*(dot u v*u i)=_
  rw [h, mz, Int.mul_zero, subZero]; rfl
theorem rem_orth_preserves_true_energy (h : dot u v=0) :
    dot v (remApply W u p q v) = q*dot v (W v) :=
  (dot_congr _ (rem_orth_preserves_true_field W p q h)).trans (dot_scale ..)
theorem rem_projection (u x : Vec n) :
    dot x (remApply W u p q x) = q*dot x (W x)-p*(dot u x*dot u x) := by
  rw [remApply, dot_sub, dot_scale, dot_scale, hebbianApply, dot_scale, dot_comm x u]
theorem rem_orth_spurious_energy_gain_identity (u : Vec n) :
    q*dot u (W u)-dot u (remApply W u p q u)=p*(normSq u*normSq u) := by
  rw [rem_projection, subCancel]; rfl
theorem rem_orth_strictly_raises_spurious_energy (hp : 0 < p) (hu : 0 < normSq u) :
    dot u (remApply W u p q u) < q*dot u (W u) := by
  apply ltSub.mpr
  rw [rem_orth_spurious_energy_gain_identity]
  exact posMul hp (posMul hu hu)

private theorem gapAlg (x y z : Int) : x-(y-z)-(x-y)=z := by
  rw [Int.sub_eq_add_neg (a := x), Int.sub_eq_add_neg (a := x), subBoth, negSub,
    Int.sub_eq_add_neg (b := -y), Int.neg_neg, Int.sub_eq_add_neg, aa, ac (-y), an, Int.add_zero]

theorem rem_orth_strictly_widens_energy_gap (h : dot u v=0) (hp : 0 < p)
    (hu : 0 < normSq u) :
    let gain := (dot v (remApply W u p q v)-dot u (remApply W u p q u)) -
      q*(dot v (W v)-dot u (W u))
    gain=p*(normSq u*normSq u) ∧ 0 < gain := by
  dsimp only
  rw [rem_orth_preserves_true_energy W p q h, rem_projection, ds, gapAlg]
  exact ⟨rfl,posMul hp (posMul hu hu)⟩

def mix3 (a b c : Vec n) : Vec n := fun i => if 0 < a i+b i+c i then 1 else -1
structure Triple (a b c : Vec n) : Prop where
  ha : IsBipolar a
  hb : IsBipolar b
  hc : IsBipolar c
  ab : dot a b=0
  ac : dot a c=0
  bc : dot b c=0

variable {a b c : Vec n}

theorem bipolar_square (h : IsBipolar a) (i : Fin n) : a i*a i=1 := by
  rcases h i with e|e <;> rw [e] <;> rfl

theorem bipolar_normSq (h : IsBipolar a) : normSq a=↑n :=
  (vsum_congr (bipolar_square h)).trans ((vsum_const _).trans (mo _))

theorem mix3_is_bipolar (a b c : Vec n) : IsBipolar (mix3 a b c) := by
  intro i
  unfold mix3
  by_cases h : 0 < a i+b i+c i
  · exact Or.inl (ite_eq_left h)
  · exact Or.inr (ite_eq_right h)

theorem mix3_algebraic_identity {x y z : Int} (hx : x=1 ∨ x= -1)
    (hy : y=1 ∨ y= -1) (hz : z=1 ∨ z= -1) :
    2*(if 0 < x+y+z then (1 : Int) else -1)=x+y+z-x*y*z := by
  rcases hx with rfl|rfl <;> rcases hy with rfl|rfl <;> rcases hz with rfl|rfl <;> decide

private theorem overlap (h : Triple a b c) :
    2*dot (mix3 a b c) a = ↑n := by
  have e (i : Fin n) : 2*(mix3 a b c i*a i)=1+a i*b i+a i*c i+(-1)*(b i*c i) := by
    unfold mix3
    rcases h.ha i with x|x <;> rcases h.hb i with y|y <;>
      rcases h.hc i with z|z <;> rw [x,y,z] <;> decide
  unfold dot
  rw [← vsum_scale, vsum_congr e, vsum_add, vsum_add, vsum_add, vsum_scale, vsum_const]
  change ↑n*1+dot a b+dot a c+(-1)*dot b c=_
  rw [h.ab,h.ac,h.bc,Int.mul_zero,Int.add_zero,Int.add_zero,Int.add_zero,mo]

private theorem flipDot {x y : Vec n} (h : dot x y=0) : dot y x=0 :=
  (dot_comm ..).trans h

theorem mix3_overlap_exact (h : Triple a b c) :
    2*dot (mix3 a b c) a=↑n ∧ 2*dot (mix3 a b c) b=↑n ∧ 2*dot (mix3 a b c) c=↑n := by
  refine ⟨overlap h, ?_, ?_⟩
  · have g : Triple b a c := ⟨h.hb,h.ha,h.hc,flipDot h.ab,h.bc,h.ac⟩
    refine Eq.trans (congrArg (2 * ·) (Eq.trans (dot_comm ..)
      (Eq.trans (dot_congr b ?_) (dot_comm ..)))) (overlap g)
    intro i
    unfold mix3
    rw [ac (a i)]
  · have g : Triple c a b := ⟨h.hc,h.ha,h.hb,flipDot h.ac,flipDot h.bc,h.ab⟩
    refine Eq.trans (congrArg (2 * ·) (Eq.trans (dot_comm ..)
      (Eq.trans (dot_congr c ?_) (dot_comm ..)))) (overlap g)
    intro i
    unfold mix3
    rw [ac _ (c i), aa]

def Stored (F : Field n) (s x : Vec n) :=
  IsBipolar x ∧ 2*dot s x=↑n ∧ ∀ i, F x i=↑n*x i

theorem mix3_stored (h : Triple a b c) :
    let F := hebbian3 a b c
    let s := mix3 a b c
    Stored F s a ∧ Stored F s b ∧ Stored F s c := by
  obtain ⟨ha,hb,hc⟩ := mix3_overlap_exact h
  refine ⟨⟨h.ha,ha,?_⟩,⟨h.hb,hb,?_⟩,⟨h.hc,hc,?_⟩⟩
  all_goals
    intro i
    unfold hebbian3 vecAdd hebbianApply vecScale
    have ea : dot a a=↑n := bipolar_normSq h.ha
    have eb : dot b b=↑n := bipolar_normSq h.hb
    have ec : dot c c=↑n := bipolar_normSq h.hc
    simp only [-eq_self, ea, eb, ec, h.ab,h.ac,h.bc,flipDot h.ab,flipDot h.ac,
      flipDot h.bc,mz,za,Int.add_zero] <;> rfl

theorem mix3_field (h : Triple a b c) (i : Fin n) :
    2*hebbian3 a b c (mix3 a b c) i = ↑n*(a i+b i+c i) := by
  obtain ⟨ha,hb,hc⟩ := mix3_overlap_exact h
  unfold hebbian3 vecAdd hebbianApply vecScale
  rw [dist, dist, ← ma, ← ma 2 (dot b _), ← ma 2 (dot c _), dot_comm a, dot_comm b,
    dot_comm c, ha,hb,hc, dist, dist]

private theorem votes (h : Triple a b c) (i : Fin n) :
    mix3 a b c i*(a i+b i+c i)=1 ∨ mix3 a b c i*(a i+b i+c i)=3 := by
  unfold mix3
  rcases h.ha i with x|x <;> rcases h.hb i with y|y <;>
    rcases h.hc i with z|z <;> rw [x,y,z] <;> decide

private theorem twoPos : (0 : Int) < 2 := by decide

theorem mix3_is_fixed_point_W0 (h : Triple a b c) (hn : 0 < n) (i : Fin n) :
    let s := mix3 a b c
    2*(s i*hebbian3 a b c s i)=↑n*(s i*(a i+b i+c i)) ∧
    (↑n : Int) ≤ 2*(s i*hebbian3 a b c s i) ∧ 0 < s i*hebbian3 a b c s i := by
  dsimp only
  have e : 2*(mix3 a b c i*hebbian3 a b c (mix3 a b c) i) =
      ↑n*(mix3 a b c i*(a i+b i+c i)) := by rw [ml, mix3_field h, ml]
  refine ⟨e,?_,reflectPos twoPos ?_⟩
  · change Int.NonNeg (_ - (↑n : Int))
    rw [e]
    rcases votes h i with g|g
    · rw [g, mo, Int.sub_eq_add_neg, an]; exact .mk 0
    · rw [g, show (3 : Int)=2+1 from rfl, dist, mo, addSub]; exact .mk _
  · rw [e]
    apply posMul (posN hn)
    rcases votes h i with g|g <;> rw [g] <;> decide

private theorem fourProd (x y : Int) : 4*(x*y)=(2*x)*(2*y) := by
  rw [show (4 : Int)=2*2 from rfl]
  (simp only [-eq_self, ma, ml, mc, Int.mul_zero, mz, Int.one_mul, mo, aa, al, ac, Int.add_zero, za, Int.neg_neg, Int.neg_zero] <;> rfl)

theorem mix3_energy_exact (h : Triple a b c) :
    let F := hebbian3 a b c
    let s := mix3 a b c
    4*dot s (F s)=3*(↑n : Int)*↑n ∧ dot a (F a)=(↑n : Int)*↑n := by
  dsimp only
  obtain ⟨ha,hb,hc⟩ := mix3_overlap_exact h
  constructor
  · unfold hebbian3 hebbianApply
    rw [dot_add, dot_add, dot_scale, dot_scale, dot_scale, dist, dist, fourProd, fourProd,
      fourProd, dot_comm a, dot_comm b, dot_comm c, ha,hb,hc,
      show (3 : Int)=1+1+1 from rfl, disr, disr, Int.one_mul, disr, disr, Int.one_mul]
  · rw [dot_congr a (x := hebbian3 a b c a) (y := vecScale ↑n a) (mix3_stored h).1.2.2,
      dot_scale, show dot a a=↑n from bipolar_normSq h.ha]


private theorem crossSub (x y z w : Int) : x-y-(z-w)=x+w-(z+y) := by
  rw [Int.sub_eq_add_neg (a := x-y), negSub, Int.sub_eq_add_neg, Int.sub_eq_add_neg,
    Int.sub_eq_add_neg, negSum]
  (simp only [-eq_self, ma, ml, mc, Int.mul_zero, mz, Int.one_mul, mo, aa, al, ac, Int.add_zero, za, Int.neg_neg, Int.neg_zero] <;> rfl)

theorem mix3_rem_gap_gain_exact (h : Triple a b c) :
    let F := hebbian3 a b c
    let s := mix3 a b c
    4*(dot a (remApply F s p q a)-dot s (remApply F s p q s)) =
      (q+3*p)*(↑n : Int)*↑n := by
  dsimp only
  have en := mix3_energy_exact h
  have es : dot (mix3 a b c) (mix3 a b c)=↑n := bipolar_normSq (mix3_is_bipolar a b c)
  rw [rem_projection, rem_projection, en.2, es, ds, ds, ds,
    ml 4 p, fourProd (dot _ _) (dot _ _), overlap h, ml 4 q (dot _ _), en.1, crossSub]
  let N : Int := n
  have alg (x y : Int) : 4*x+4*y-(3*x+y)=x+3*y := by
    have e : 4*x+4*y=(3*x+y)+(x+3*y) := by
      rw [show (4 : Int)=3+1 from rfl,disr,disr,Int.one_mul,Int.one_mul]
      (simp only [-eq_self, ma, ml, mc, Int.mul_zero, mz, Int.one_mul, mo, aa, al, ac, Int.add_zero, za, Int.neg_neg, Int.neg_zero] <;> rfl)
    rw [e, ac (3*x+y), addSub]
  have e := alg (q*(N*N)) (p*(N*N))
  rw [ma 3 (↑n : Int), ml q 3, e, disr, disr]
  unfold N
  (simp only [-eq_self, ma, ml, mc, Int.mul_zero, mz, Int.one_mul, mo, aa, al, ac, Int.add_zero, za, Int.neg_neg, Int.neg_zero] <;> rfl)

theorem mix3_gap_strict (h : Triple a b c) (hn : 0 < n) (hp : 0 < p) :
    let s := mix3 a b c
    let F := hebbian3 a b c
    q*(↑n : Int)*↑n < 4*(dot a (remApply F s p q a)-dot s (remApply F s p q s)) := by
  dsimp only
  rw [mix3_rem_gap_gain_exact p q h]
  apply ltMul _ (posN hn)
  apply ltMul _ (posN hn)
  apply ltSub.mpr
  rw [ac q, addSub]
  exact posMul (by decide) hp

theorem mix3_spurious_local_field_exact (h : Triple a b c) (i : Fin n) :
    let s := mix3 a b c
    2*(s i*remApply (hebbian3 a b c) s p q s i)=
      ↑n*(q*(s i*(a i+b i+c i))-2*p) := by
  dsimp only
  have hs := mix3_is_bipolar a b c
  have es : dot (mix3 a b c) (mix3 a b c)=↑n := bipolar_normSq hs
  unfold remApply vecSub vecScale hebbianApply
  unfold vecScale
  rw [es, ds, ds, ml 2, ml 2 q, mix3_field h, ml _ p, ml _ (↑n : Int) (mix3 a b c i),
    bipolar_square hs, mo, ds]
  congr 1 <;> (simp only [-eq_self, ma, ml, mc, Int.mul_zero, mz, Int.one_mul, mo, aa, al, ac, Int.add_zero, za, Int.neg_neg, Int.neg_zero] <;> rfl)

theorem mix3_spurious_destabilized_above_half (h : Triple a b c)
    (hn : 0 < n) (hw : q < 2*p) (i : Fin n) (e : mix3 a b c i*(a i+b i+c i)=1) :
    let s := mix3 a b c
    s i*remApply (hebbian3 a b c) s p q s i < 0 := by
  apply reflectNeg twoPos
  rw [mix3_spurious_local_field_exact p q h, e, mo]
  have g := ltMul hw (posN hn)
  apply ltSub.mpr
  rw [zeroSub, ← nm, negSub, mc, sd]
  exact ltSub.mp g

private theorem ltNe {x y : Int} (h : x < y) (e : x=y) : False := by
  rw [e] at h
  have f := ltSub.mp h
  rw [Int.sub_eq_add_neg, an] at f
  exact notPos (Int.zero_le_ofNat 0) f

private theorem finiteSearch (P : Fin n → Prop) [∀ i, Decidable (P i)] :
    (∃ i, P i) ∨ (∀ i, ¬P i) := by
  induction n with
  | zero => exact Or.inr fun i => False.elim (Nat.not_lt_zero _ i.isLt)
  | succ m ih =>
    let j : Fin (m+1) := ⟨m,Nat.lt_succ_self m⟩
    by_cases h : P j
    · exact Or.inl ⟨j,h⟩
    cases ih (fun i => P i.castSucc) with
    | inl e =>
      obtain ⟨i,g⟩ := e
      exact Or.inl ⟨i.castSucc,g⟩
    | inr f =>
      right
      rintro ⟨i,hi⟩
      cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with
      | inl lt => exact f ⟨i,lt⟩
      | inr eq => subst i; exact h

private theorem findCoord {P : Fin n → Prop} [∀ i, Decidable (P i)]
    (h : (¬∃ i, P i) → False) : ∃ i, P i := by
  cases finiteSearch P with
  | inl e => exact e
  | inr f => exact False.elim (h fun ⟨i,g⟩ => f i g)

theorem mix3_majority_coord_exists (h : Triple a b c) (hn : 0 < n) :
    ∃ i, mix3 a b c i*(a i+b i+c i)=1 := by
  apply findCoord
  intro bad
  have e (i : Fin n) : (a i+b i+c i)*(a i+b i+c i)=9 := by
    have g := (votes h i).resolve_left (fun w => bad ⟨i,w⟩)
    have f := bipolar_square (mix3_is_bipolar a b c) i
    calc
      _ = (mix3 a b c i*(a i+b i+c i))*(mix3 a b c i*(a i+b i+c i)) := by
        conv => lhs; rw [← Int.one_mul ((a i+b i+c i)*_), ← f]
        (simp only [-eq_self, ma, ml, mc, Int.mul_zero, mz, Int.one_mul, mo, aa, al, ac, Int.add_zero, za, Int.neg_neg, Int.neg_zero] <;> rfl)
      _ = 9 := by rw [g]; rfl
  have ort : dot (vecAdd a b) c=0 := by
    rw [dot_comm, dot_add, flipDot h.ac, flipDot h.bc]; rfl
  have eq : normSq (vecAdd (vecAdd a b) c) = (↑n : Int)*9 :=
    (vsum_congr e).trans (vsum_const _)
  rw [norm_add_orth ort, norm_add_orth h.ab, bipolar_normSq h.ha, bipolar_normSq h.hb,
    bipolar_normSq h.hc] at eq
  apply ltNe (ltMul (show (3 : Int)<9 by decide) (posN hn))
  rw [show (3 : Int)=1+1+1 from rfl, disr, disr, Int.one_mul, eq, mc]

theorem rem_margin (h : IsBipolar v) (eig : ∀ i, W v i=↑n*v i)
    (u : Vec n) (i : Fin n) :
    v i*remApply W u p q v i=q*↑n-p*(dot u v*(v i*u i)) := by
  change v i*(q*W v i-p*(dot u v*u i))=_
  rw [eig, ds, ml, ml _ (↑n : Int), bipolar_square h, mo, ml _ p, ml _ (dot u v)]

theorem general_overlap_overdose_boundary (h : IsBipolar v) (_hu : IsBipolar u)
    (_hc : 0 < dot u v) (eig : ∀ i, W v i=↑n*v i) (i : Fin n) (e : u i=v i) :
    let m := v i*remApply W u p q v i
    m=q*↑n-p*dot u v ∧ (0 < m ↔ p*dot u v < q*↑n) ∧
    (p*dot u v=q*↑n → m=0) ∧ (m < 0 ↔ q*↑n < p*dot u v) := by
  dsimp only
  rw [rem_margin W p q h eig, e, bipolar_square h, mo]
  refine ⟨rfl,ltSub.symm,?_,?_⟩
  · intro f
    rw [f,Int.sub_eq_add_neg,an]
  · exact ltSub.trans (by rw [zeroSub,negSub]; exact ltSub.symm)

private theorem storedMargin (h : Stored W u v) (i : Fin n) :
    2*(v i*remApply W u p q v i)=↑n*(2*q-p*(v i*u i)) := by
  rw [rem_margin W p q h.1 h.2.2, ds, ml 2 p, ← ma 2 (dot u v), h.2.1, ds]
  congr 1 <;> (simp only [-eq_self, ma, ml, mc, Int.mul_zero, mz, Int.one_mul, mo, aa, al, ac, Int.add_zero, za, Int.neg_neg, Int.neg_zero] <;> rfl)

theorem mix3_true_local_field_exact (h : Triple a b c) (i : Fin n) :
    let F := remApply (hebbian3 a b c) (mix3 a b c) p q
    let margin := fun x : Vec n =>
      2*(x i*F x i)=↑n*(2*q-p*(x i*mix3 a b c i))
    margin a ∧ margin b ∧ margin c := by
  obtain ⟨x,y,z⟩ := mix3_stored h
  exact ⟨storedMargin _ p q x i, storedMargin _ p q y i, storedMargin _ p q z i⟩

private theorem signs (h : IsBipolar v) (g : IsBipolar u) (i : Fin n) :
    v i*u i=1 ∨ v i*u i= -1 := by
  rcases h i with e|e <;> rcases g i with f|f <;> rw [e,f] <;> decide

private theorem storedStable (h : Stored W u v) (g : IsBipolar u) (hn : 0 < n)
    (hp : 0 < p) (hw : p < 2*q) : Stable (remApply W u p q) v := by
  intro i
  apply reflectPos twoPos
  rw [storedMargin W p q h]
  apply posMul (posN hn)
  rcases signs h.1 g i with e|e
  · rw [e, mo]; exact ltSub.mp hw
  · rw [e, nm, mo, Int.sub_eq_add_neg, Int.neg_neg]
    exact posAdd (ltChain hp hw) hp

theorem mix3_therapeutic_window_true_preserved (h : Triple a b c)
    (hn : 0 < n) (hp : 0 < p) (hw : p < 2*q) :
    let F := remApply (hebbian3 a b c) (mix3 a b c) p q
    Stable F a ∧ Stable F b ∧ Stable F c := by
  obtain ⟨x,y,z⟩ := mix3_stored h
  have g := mix3_is_bipolar a b c
  exact ⟨storedStable _ p q x g hn hp hw, storedStable _ p q y g hn hp hw,
    storedStable _ p q z g hn hp hw⟩

private theorem aligned (h : Stored W u v) (g : IsBipolar u) (hn : 0 < n) :
    ∃ i, v i*u i=1 := by
  apply findCoord
  intro bad
  have e (i : Fin n) := (signs h.1 g i).resolve_left (fun w => bad ⟨i,w⟩)
  have f := h.2.1
  rw [dot_comm, dot, vsum_congr e, vsum_const, nm, mo, nm] at f

  apply notPos _ (posN hn)
  change Int.NonNeg (0-(↑n : Int))
  rw [zeroSub, ← f, Int.neg_neg]
  exact .mk _

theorem mix3_aligned_coord_exists (h : Triple a b c) (hn : 0 < n) :
    ∃ i, a i*mix3 a b c i=1 := aligned _ (mix3_stored h).1 (mix3_is_bipolar a b c) hn

private theorem twiceZero {x : Int} (h : 2*x=0) : x=0 := by
  have g : 2*(x.natAbs : Int)=0 := by
    rcases Int.natAbs_eq x with e|e
    · rw [← e]; exact h
    · rw [e, nm] at h
      exact Int.neg_eq_zero.mp h
  have k := (Nat.mul_eq_zero.mp (Int.ofNat.inj g)).resolve_left (by decide)
  rcases Int.natAbs_eq x with e|e <;> rw [e,k] <;> rfl

theorem mix3_overdose_critical_boundary (h : Triple a b c) (hp : p=2*q)
    (i : Fin n) (e : a i*mix3 a b c i=1) :
    a i*remApply (hebbian3 a b c) (mix3 a b c) p q a i=0 := by
  have f := (mix3_true_local_field_exact p q h i).1
  dsimp only at f
  rw [e,mo,hp,Int.sub_eq_add_neg,an,Int.mul_zero] at f
  rw [hp]
  exact twiceZero f

private theorem overdose (h : Stored W u v) (g : IsBipolar u) (hn : 0 < n)
    (hw : 2*q < p) : Unstable (remApply W u p q) v := by
  obtain ⟨i,e⟩ := aligned W h g hn
  refine ⟨i,reflectNeg twoPos ?_⟩
  rw [storedMargin W p q h, e, mo]
  apply ltSub.mpr
  rw [zeroSub, ← nm, negSub]
  exact posMul (posN hn) (ltSub.mp hw)

theorem mix3_overdose_destroys_true_memory (h : Triple a b c) (hn : 0 < n)
    (hw : 2*q < p) :
    let F := remApply (hebbian3 a b c) (mix3 a b c) p q
    Unstable F a ∧ Unstable F b ∧ Unstable F c := by
  obtain ⟨x,y,z⟩ := mix3_stored h
  have g := mix3_is_bipolar a b c
  exact ⟨overdose _ p q x g hn hw, overdose _ p q y g hn hw, overdose _ p q z g hn hw⟩

theorem mix3_therapeutic_window_dichotomy (h : Triple a b c) (hn : 0 < n)
    (hp : 0 < p) (_hq : 0 < q) (lo : q < 2*p) (hi : p < 2*q) :
    let F := remApply (hebbian3 a b c) (mix3 a b c) p q
    Unstable F (mix3 a b c) ∧ Stable F a ∧ Stable F b ∧ Stable F c := by
  obtain ⟨i,e⟩ := mix3_majority_coord_exists h hn
  exact ⟨⟨i,mix3_spurious_destabilized_above_half p q h hn lo i e⟩,
    mix3_therapeutic_window_true_preserved p q h hn hp hi⟩


def hadA (n : Nat) : Vec n := fun _ => 1
def hadB (n : Nat) : Vec n := fun i => if i.val % 2=0 then 1 else -1
def hadC (n : Nat) : Vec n := fun i => if i.val % 4 < 2 then 1 else -1

def HadamardTest (a b c : Vec n) :=
  let s := mix3 a b c
  let F := hebbian3 a b c
  let R := remApply F s
  Triple a b c ∧
  (Unstable (R 1 1) s ∧ Stable (R 1 1) a ∧ Stable (R 1 1) b ∧ Stable (R 1 1) c) ∧
  (∃ i, a i * R 2 1 a i=0) ∧
  Unstable (R 5 2) a ∧ Unstable (R 5 2) b ∧ Unstable (R 5 2) c

private theorem hadTest (h : Triple a b c) (hn : 0 < n) : HadamardTest a b c := by
  obtain ⟨i,e⟩ := mix3_aligned_coord_exists h hn
  exact ⟨h,mix3_therapeutic_window_dichotomy 1 1 h hn (by decide) (by decide)
    (by decide) (by decide),⟨i,mix3_overdose_critical_boundary 2 1 h rfl i e⟩,
    mix3_overdose_destroys_true_memory 5 2 h hn (by decide)⟩

theorem hadamard4_witness : HadamardTest (hadA 4) (hadB 4) (hadC 4) := by
  apply hadTest _ (by decide)
  constructor <;> first | (unfold IsBipolar; decide) | decide

theorem hadamard8_witness : HadamardTest (hadA 8) (hadB 8) (hadC 8) := by
  apply hadTest _ (by decide)
  constructor <;> first | (unfold IsBipolar; decide) | decide

/- Pulsatile recurrence. The power in the denominator is external. -/
def glyNum (p q d x : Int) : Nat → Int
  | 0 => x
  | k+1 => p*(glyNum p q d x k+d*q^k)

def awakeLoad (x d : Int) (k : Nat) := x+↑k*d

variable (d x : Int) (k : Nat)

theorem glymphatic_closed_form (hp : 0 < p) (hq : p < q) :
    (q-p)*glyNum p q d x k=p^k*((q-p)*x-p*d)+p*d*q^k := by
  have g := ltChain hp hq
  induction k with
  | zero =>
    obtain ⟨m,rfl⟩ := posCast.mp hp
    obtain ⟨n,rfl⟩ := posCast.mp g
    change _ = 1*(_-_)+_*1
    rw [Int.one_mul, mo, subAdd]; rfl
  | succ k ih =>
    rw [glyNum, ml, dist (q-p), ih, aa]
    have e : p*d*q^k+(q-p)*(d*q^k)=q*(d*q^k) := by
      rw [ma, sd, ac, subAdd]
    rw [e, dist, powNext p hp, powNext q g]
    congr 1 <;> (simp only [-eq_self, ma, ml, mc, Int.mul_zero, mz, Int.one_mul, mo, aa, al, ac, Int.add_zero, za, Int.neg_neg, Int.neg_zero] <;> rfl)

theorem glymphatic_fixed_point_invariant (hp : 0 < p) (hq : p < q)
    (h : (q-p)*x=p*d) : (q-p)*glyNum p q d x k=p*d*q^k := by
  rw [glymphatic_closed_form p q d x k hp hq,h,Int.sub_eq_add_neg,an,Int.mul_zero,za]

theorem glymphatic_zero_init_closed_form (hp : 0 < p) (hq : p < q) :
    (q-p)*glyNum p q d 0 k=p*d*(q^k - p^k) := by
  rw [glymphatic_closed_form p q d 0 k hp hq,Int.mul_zero,zeroSub,nm,ac,mc (p^k),ds]
  rfl

theorem glymphatic_strict_ceiling_bound (hp : 0 < p) (hq : p < q) (hd : 0 < d) :
    0 ≤ glyNum p q d 0 k ∧ (q-p)*glyNum p q d 0 k < p*d*q^k := by
  constructor
  · induction k with
    | zero => exact Int.zero_le_ofNat 0
    | succ k ih =>
      obtain ⟨m,e⟩ := nnCast.mp ih
      obtain ⟨j,f⟩ := posCast.mp (posMul hd (powPos (ltChain hp hq) k))
      rw [glyNum,e,f]
      exact nonneg (posMul hp (posCast.mpr ⟨m+j,rfl⟩))
  · rw [glymphatic_zero_init_closed_form p q d k hp hq,ds]
    apply ltSub.mpr
    rw [subCancel]
    exact posMul (posMul hp hd) (powPos hp k)

theorem glymphatic_strict_monotone_from_zero (hp : 0 < p) (hq : p < q) (hd : 0 < d) :
    q*glyNum p q d 0 k < glyNum p q d 0 (k+1) := by
  have h := ltSub.mp (glymphatic_strict_ceiling_bound p q d k hp hq hd).2
  apply ltSub.mpr
  rw [glyNum,dist,ac,Int.sub_eq_add_neg,aa,← Int.sub_eq_add_neg,← sd,← negSub q p,mn,
    ← ma]
  exact h

theorem glymphatic_presleep_peak_bound (hp : 0 < p) (hq : p < q) (hd : 0 < d) :
    (q-p)*(glyNum p q d 0 k+d*q^k)<q*d*q^k := by
  have h := ltSub.mp (glymphatic_strict_ceiling_bound p q d k hp hq hd).2
  apply ltSub.mpr
  rw [dist, ac ((q-p)*_), Int.sub_eq_add_neg,negSum,← aa,← Int.sub_eq_add_neg,
    sd,← ma q,← ma p,← Int.sub_eq_add_neg,subCancel]
  exact h

theorem zero_sleep_linear_orbit : awakeLoad x d (k+1)=awakeLoad x d k+d := by
  rw [awakeLoad,awakeLoad,Int.natCast_succ,disr,Int.one_mul,aa]

theorem zero_sleep_exceeds_any_bound (M : Int) (hd : 0 < d) (hx : 0 ≤ x) :
    ∃ k, M < awakeLoad x d k := by
  obtain ⟨j,rfl⟩ := nnCast.mp hx
  obtain ⟨m,rfl⟩ := posCast.mp hd
  refine ⟨M.natAbs+1,?_⟩
  let t := j+(M.natAbs+1)*(m+1)
  have g : M.natAbs < t := Nat.le_trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos m))
    (Nat.le_add_left ..)
  change M < (t : Int)
  rcases Int.natAbs_eq M with e|e
  · obtain ⟨k,f⟩ := Nat.le.dest g
    change M.natAbs+1+k=t at f
    conv => lhs; rw [e]
    apply ltSub.mpr
    rw [← f,Nat.add_assoc,Nat.one_add,Int.natCast_add,ac,addSub]
    exact posN (Nat.succ_pos _)
  · conv => lhs; rw [e]
    apply ltSub.mpr
    rw [Int.sub_eq_add_neg, Int.neg_neg]
    exact posN (Nat.add_pos_left (Nat.zero_lt_of_lt g) _)

theorem zero_sleep_exceeds_glymphatic_ceiling (hp : 0 < p) (hq : p < q) (hd : 0 < d) :
    p*d < (q-p)*awakeLoad 0 d (p.toNat+1) := by
  obtain ⟨m,rfl⟩ := posCast.mp hp
  obtain ⟨j,e⟩ := posCast.mp (ltSub.mp hq)
  rw [e,awakeLoad,za,← ma]
  apply ltMul _ hd
  change (↑(m+1) : Int) < ↑((j+1)*(m+1+1))
  rw [Nat.succ_mul,Nat.add_comm (j*_),Nat.add_assoc]
  apply ltSub.mpr
  rw [Int.natCast_add,ac,addSub]
  exact posN (Nat.add_pos_left (by decide) _)


/- Integer clocks. Division on complete blocks follows directly by induction
   on the quotient, for every sufficient recursion fuel. -/
private theorem divBlock {r i : Nat} (hi : i < r) (j : Nat) :
    (j*r+i)/r=j ∧ (j*r+i)%r=i := by
  have hr := Nat.zero_lt_of_lt hi
  have go (l f : Nat) (hf : l*r+i < f) :
      Nat.div.go r hr f (l*r+i) hf=l ∧ Nat.modCore.go r hr f (l*r+i) hf=i := by
    induction l generalizing f with
    | zero =>
      cases f with
      | zero => exact False.elim (Nat.not_lt_zero _ hf)
      | succ f =>
        have h : ¬r ≤ 0*r+i := by rw [Nat.zero_mul,Nat.zero_add]; exact Nat.not_le_of_lt hi
        rw [Nat.div.go.eq_1,Nat.modCore.go.eq_1,dite_eq_right h,dite_eq_right h,Nat.zero_mul,Nat.zero_add]
        exact ⟨rfl,rfl⟩
    | succ l ih =>
      cases f with
      | zero => exact False.elim (Nat.not_lt_zero _ hf)
      | succ f =>
        have eq : l.succ*r+i=l*r+i+r := by rw [Nat.succ_mul,Nat.add_right_comm]
        have h : r ≤ l.succ*r+i := by rw [eq]; exact Nat.le_add_left ..
        have g : l*r+i < f := by
          rw [eq] at hf
          exact Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right hr) (Nat.le_of_lt_succ hf)
        have step (t : Nat) (ht : t < f) (e : t=l*r+i) :
            Nat.div.go r hr f t ht=l ∧ Nat.modCore.go r hr f t ht=i := by
          subst t; exact ih f g
        rw [Nat.div.go.eq_1,Nat.modCore.go.eq_1,dite_eq_left h,dite_eq_left h]
        have cut : l.succ*r+i-r=l*r+i := by rw [eq,ncut]
        exact ⟨congrArg Nat.succ (step _ _ cut).1,(step _ _ cut).2⟩
  have g := go j _ (Nat.lt_succ_self _)
  constructor
  · change Nat.div _ _=_
    rw [Nat.div.eq_def,dite_eq_left hr]; exact g.1
  · have core (t : Nat) (ht : r ≤ t) : t%r=Nat.modCore t r := by
      cases t with
      | zero => exact False.elim (Nat.not_le_of_lt hr ht)
      | succ t => change Nat.mod _ _=_; rw [Nat.mod.eq_2,ite_eq_left ht]
    cases j with
    | zero =>
      rw [Nat.zero_mul,Nat.zero_add]
      cases i with
      | zero => rfl
      | succ i =>
        change Nat.mod _ _=_
        rw [Nat.mod.eq_2,ite_eq_right (Nat.not_le_of_lt hi)]
    | succ j =>
      have h : r ≤ j.succ*r+i := Nat.le_trans (Nat.le_mul_of_pos_left r (Nat.succ_pos j))
        (Nat.le_add_right ..)
      rw [core _ h,Nat.modCore.eq_def,dite_eq_left hr]
      exact g.2

private theorem smallMod {t r : Nat} (h : t < r) : t%r=t := by
  have e := (divBlock h 0).2
  rw [Nat.zero_mul,Nat.zero_add] at e
  exact e

def soUp (r t : Nat) := t % (2*r*r) < r*r
instance (r t : Nat) : Decidable (soUp r t) := inferInstanceAs (Decidable (_ < _))
def spindleSlot (r t : Nat) := t % (r*r) / r
def wSO (r t : Nat) : Int := if soUp r t then 1 else -1
def wSpindle (r t : Nat) : Int := if (t/r)%2=0 then 1 else -1
def wRipple (t : Nat) : Int := if t%2=0 then 1 else -1
def slotGate (r b t : Nat) : Int := if soUp r t ∧ spindleSlot r t=b then 1 else 0
def pacCarrier (r b t : Nat) := slotGate r b t*wRipple t
def gatedSignal (r b : Nat) (sig : Nat → Int) (t : Nat) := slotGate r b t*sig t
def samples (T : Nat) (f : Nat → Int) : Vec T := fun i => f i.val

theorem pac_period_ratios (r : Nat) : 2*r*r=r*(2*r) ∧ 2*r=r*2 :=
  ⟨Nat.mul_comm ..,Nat.mul_comm ..⟩

theorem pac_disjoint_pointwise_zero (r : Nat) {b₁ b₂ : Nat} (h : b₁ ≠ b₂)
    (f g : Nat → Int) (t : Nat) :
    gatedSignal r b₁ f t*gatedSignal r b₂ g t=0 := by
  unfold gatedSignal slotGate
  by_cases e : soUp r t ∧ spindleSlot r t=b₁
  · have z : ¬(soUp r t ∧ spindleSlot r t=b₂) := fun k => h (e.2.symm.trans k.2)
    rw [ite_eq_right z,mz,Int.mul_zero]
  · rw [ite_eq_right e,mz,mz]

theorem pac_disjoint_zero_crosstalk (r T : Nat) {b₁ b₂ : Nat} (h : b₁ ≠ b₂)
    (f g : Nat → Int) :
    dot (samples T (gatedSignal r b₁ f)) (samples T (gatedSignal r b₂ g))=0 := by
  refine Eq.trans (vsum_congr (g := fun _ => 0) ?_) ((vsum_const _).trans (Int.mul_zero _))
  exact fun i => pac_disjoint_pointwise_zero r h f g i.val

theorem pac_so_down_silence (r b t : Nat) (h : r*r ≤ t%(2*r*r)) :
    slotGate r b t=0 ∧ pacCarrier r b t=0 := by
  have e : ¬(soUp r t ∧ spindleSlot r t=b) := fun g => Nat.not_lt_of_le h g.1
  unfold pacCarrier slotGate
  rw [ite_eq_right e,mz]
  exact ⟨rfl,rfl⟩

private def total (l : Nat) (f : Nat → Int) := vsum (samples l f)
private theorem totalStep (l : Nat) (f : Nat → Int) : total (l+1) f=total l f+f l := by
  unfold total; rw [vsum]; rfl
private theorem totalEq {l : Nat} {f g : Nat → Int} (h : ∀ i, i < l → f i=g i) :
    total l f=total l g := vsum_congr fun i => h i.val i.isLt
private theorem totalConst {l : Nat} {f : Nat → Int} {z : Int} (h : ∀ i, i < l → f i=z) :
    total l f=↑l*z := (totalEq (g := fun _ => z) h).trans (vsum_const z)
private theorem totalZero {l : Nat} {f : Nat → Int} (h : ∀ i, i < l → f i=0) :
    total l f=0 := (totalConst h).trans (Int.mul_zero _)
private theorem splitAtN (l m : Nat) (f : Nat → Int) :
    total (l+m) f=total l f+total m (fun i => f (l+i)) := by
  induction m with
  | zero => exact (Int.add_zero _).symm
  | succ m ih => rw [Nat.add_succ,totalStep,ih,totalStep m,aa]
private theorem blocks (r l : Nat) (f : Nat → Int) :
    total (l*r) f=total l (fun j => total r (fun i => f (j*r+i))) := by
  induction l with
  | zero => rw [Nat.zero_mul]; rfl
  | succ l ih => rw [Nat.succ_mul,splitAtN,ih,totalStep l]

private def tick (r k d j i : Nat) := k*(2*r*r)+(d*(r*r)+(j*r+i))
private def grid (r k d : Nat) (f : Nat → Int) :=
  total r (fun j => total r (fun i => f (tick r k d j i)))
private theorem gridSum (r k : Nat) (f : Nat → Int) :
    total (2*r*r) (fun t => f (k*(2*r*r)+t)) = grid r k 0 f+grid r k 1 f := by
  unfold grid tick
  have e : 2*r*r=r*r+r*r := by rw [nass,Nat.two_mul]
  conv => lhs; arg 1; rw [e]
  rw [splitAtN,blocks r r,blocks r r]
  congr 1 <;> apply totalEq <;> intro j _ <;> apply totalEq <;> intro i _
  · rw [Nat.zero_mul,Nat.zero_add]
  · rw [Nat.one_mul]

private theorem inside {r j i : Nat} (hj : j < r) (hi : i < r) : j*r+i < r*r := by
  apply Nat.lt_of_lt_of_le (Nat.add_lt_add_left hi (j*r))
  rw [← Nat.succ_mul]
  exact Nat.mul_le_mul_right r hj

private theorem clockFacts {r j i : Nat} (k d : Nat) (hd : d < 2) (hj : j < r) (hi : i < r) :
    (tick r k d j i)%(2*r*r)=d*(r*r)+(j*r+i) ∧ spindleSlot r (tick r k d j i)=j := by
  have e := inside hj hi
  have l := Nat.add_lt_add_left e (d*(r*r))
  rw [← Nat.succ_mul] at l
  have t := Nat.lt_of_lt_of_le l (Nat.mul_le_mul_right (r*r) hd)
  rw [← nass 2] at t
  refine ⟨(divBlock t k).2,?_⟩
  unfold spindleSlot tick
  rw [nass 2,← nass k,← Nat.add_assoc,← ndis,(divBlock e _).2,(divBlock hi _).1]

private theorem upClock {r j i : Nat} (k : Nat) (hj : j < r) (hi : i < r) :
    soUp r (tick r k 0 j i) := by
  unfold soUp
  rw [(clockFacts k 0 (by decide) hj hi).1,Nat.zero_mul,Nat.zero_add]
  exact inside hj hi
private theorem downClock {r j i : Nat} (k : Nat) (hj : j < r) (hi : i < r) :
    r*r ≤ tick r k 1 j i%(2*r*r) := by
  rw [(clockFacts k 1 (by decide) hj hi).1,Nat.one_mul]
  exact Nat.le_add_right ..


private theorem cycleTotal {r : Nat} (K : Nat) (f : Nat → Int) (z : Int)
    (e : ∀ k, grid r k 0 f+grid r k 1 f=z) :
    total (2*K*r*r) f=↑K*z := by
  rw [Nat.mul_comm 2,nass K,nass K,blocks]
  apply totalConst
  intro k _
  rw [gridSum,e]

private theorem gridZero {r k d : Nat} {f : Nat → Int}
    (e : ∀ j i, j < r → i < r → f (tick r k d j i)=0) : grid r k d f=0 :=
  totalZero fun j hj => totalZero fun i hi => e j i hj hi

private theorem gridProduct {r k d : Nat} {f : Nat → Int} (g h : Nat → Int)
    (e : ∀ j i, j < r → i < r → f (tick r k d j i)=g j*h i) :
    grid r k d f=total r g*total r h := by
  rw [mc]
  unfold grid
  refine Eq.trans (totalEq (g := fun j => total r h*g j) ?_) (vsum_scale _ (samples r g))
  intro j hj
  rw [mc]
  exact (totalEq (g := fun i => g j*h i) (fun i hi => e j i hj hi)).trans
    (vsum_scale _ (samples r h))

private def pulse (b j : Nat) : Int := if j=b then 1 else 0
private theorem pulseSum {b r : Nat} (hb : b < r) : total r (pulse b)=1 := by
  induction r with
  | zero => exact False.elim (Nat.not_lt_zero _ hb)
  | succ r ih =>
    rw [totalStep]
    cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hb) with
    | inl lt => rw [ih lt,pulse,ite_eq_right (Nat.ne_of_gt lt),Int.add_zero]
    | inr eq =>
      subst b
      rw [totalZero (f := pulse r) (fun i hi => ite_eq_right (Nat.ne_of_lt hi)),
        za,pulse,ite_eq_left rfl]

private theorem gateUp {r i j : Nat} (k b : Nat) (hj : j < r) (hi : i < r) :
    slotGate r b (tick r k 0 j i)=pulse b j := by
  have h := upClock k hj hi
  have e := (clockFacts k 0 (by decide) hj hi).2
  unfold slotGate pulse
  by_cases g : j=b
  · rw [ite_eq_left (And.intro h (e.trans g)),ite_eq_left g]
  · rw [ite_eq_right (fun w => g (e.symm.trans w.2)),ite_eq_right g]

theorem pac_slot_energy_cycles {r b : Nat} (hb : b < r) (K : Nat) :
    normSq (samples (2*K*r*r) (pacCarrier r b))=(↑K : Int)*↑r := by
  apply cycleTotal (r := r) K (fun t => pacCarrier r b t*pacCarrier r b t)
  intro k
  rw [gridZero (d := 1) (by
    intro j i hj hi
    rw [(pac_so_down_silence _ b _ (downClock k hj hi)).2, mz]),Int.add_zero]
  rw [gridProduct (pulse b) (fun _ => 1) (by
    intro j i hj hi
    unfold pacCarrier
    rw [gateUp k b hj hi]
    unfold pulse wRipple
    split <;> split <;> decide),pulseSum hb,Int.one_mul]
  exact (vsum_const 1).trans (mo _)

theorem pac_slot_energy_exact {r b : Nat} (hb : b < r) :
    normSq (samples (2*r*r) (pacCarrier r b))=↑r :=
  (pac_slot_energy_cycles hb 1).trans (Int.one_mul _)

theorem pac_collision_crosstalk_nonzero {r b c : Nat} (hb : b < r) (e : b=c) :
    let T := 2*r*r
    let score := dot (samples T (pacCarrier r b)) (samples T (pacCarrier r c))
    score=↑r ∧ 0 < score := by
  subst c
  refine ⟨pac_slot_energy_exact hb,?_⟩
  change 0 < normSq (samples (2*r*r) (pacCarrier r b))
  rw [pac_slot_energy_exact hb]
  exact posN (Nat.zero_lt_of_lt hb)

private theorem parityShift (l t : Nat) : wRipple (l*2+t)=wRipple t := by
  have parts (j : Nat) : ∃ a b, b < 2 ∧ j=a*2+b := by
    induction j with
    | zero => exact ⟨0,0,by decide,rfl⟩
    | succ j ih =>
      obtain ⟨a,b,h,rfl⟩ := ih
      cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ h) with
      | inl e => exact ⟨a,b+1,Nat.succ_lt_succ e,rfl⟩
      | inr e => subst b; exact ⟨a+1,0,by decide,(Nat.succ_mul a 2).symm⟩
  obtain ⟨a,b,h,rfl⟩ := parts t
  unfold wRipple
  rw [← Nat.add_assoc,← ndis,(divBlock h _).2,(divBlock h _).2]

private theorem altSum (m : Nat) : total (2*m) wRipple=0 := by
  rw [Nat.mul_comm,blocks]
  apply totalZero
  intro j _
  rw [totalStep 1,totalStep 0,parityShift,parityShift]
  rfl

private theorem rippleClock {m : Nat} (k d j i : Nat) :
    wRipple (tick (2*m) k d j i)=wRipple i := by
  have shiftR (l t : Nat) : wRipple (l*(2*m)+t)=wRipple t := by
    rw [Nat.mul_comm 2,← nass,parityShift]
  unfold tick
  rw [← nass k, shiftR,← nass d,shiftR,shiftR]

private theorem spindleClock {m i : Nat} (k d j : Nat) (hi : i < 2*m) :
    wSpindle (2*m) (tick (2*m) k d j i)=wRipple j := by
  let r := 2*m
  have e : tick r k d j i=((k*2+d)*r+j)*r+i := by
    unfold tick
    rw [ndis,ndis,ndis,nass d,nass (k*2),nass k,nass 2,Nat.add_assoc,Nat.add_assoc]
  change wRipple (tick r k d j i/r)=_
  rw [e,(divBlock hi _).1]
  unfold r
  rw [Nat.mul_comm 2 m,← nass,parityShift]

private theorem slowClock {r i j : Nat} (k d : Nat) (hd : d < 2) (hj : j < r) (hi : i < r) :
    wSO r (tick r k d j i)=wRipple d := by
  cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hd) with
  | inl h =>
    have z := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ h)
    subst d
    exact ite_eq_left (upClock k hj hi)
  | inr h =>
    subst d
    exact ite_eq_right (Nat.not_lt_of_le (downClock k hj hi))

private theorem perZero {r : Nat} (K : Nat) (f : Nat → Int)
    (e : ∀ k d, d < 2 → grid r k d f=0) : total (2*K*r*r) f=0 := by
  apply Eq.trans (cycleTotal K f 0 (r := r) ?_) (Int.mul_zero _)
  intro k
  rw [e k 0 (by decide),e k 1 (by decide),za]

private theorem fastZero (K m : Nat) (f : Nat → Int) (g : Nat → Nat → Int)
    (e : ∀ k d j i, d < 2 → j < 2*m → i < 2*m →
      f (tick (2*m) k d j i)=g d j*wRipple i) : total (2*K*(2*m)*(2*m)) f=0 := by
  apply perZero (r := 2*m)
  intro k d hd
  rw [gridProduct (g d) wRipple (fun j i => e k d j i hd),altSum,Int.mul_zero]

private theorem midZero (K m : Nat) (f : Nat → Int) (g : Nat → Int)
    (e : ∀ k d j i, d < 2 → j < 2*m → i < 2*m →
      f (tick (2*m) k d j i)=wRipple j*g d) : total (2*K*(2*m)*(2*m)) f=0 := by
  apply perZero (r := 2*m)
  intro k d hd
  rw [gridProduct wRipple (fun _ => g d) (fun j i => e k d j i hd),altSum,mz]

def Balanced (r T : Nat) :=
  let slow := samples T (wSO r)
  let mid := samples T (wSpindle r)
  let fast := samples T wRipple
  vsum slow=0 ∧ vsum mid=0 ∧ vsum fast=0 ∧ dot slow mid=0 ∧ dot slow fast=0 ∧
  dot mid fast=0 ∧ ∀ b, b < r → vsum (samples T (pacCarrier r b))=0

theorem pac_walsh_cycles (m K : Nat) : Balanced (2*m) (2*K*(2*m)*(2*m)) := by
  let r := 2*m
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · apply Eq.trans (cycleTotal (r := r) K (wSO r) 0 ?_) (Int.mul_zero _)
    intro k
    have e (d : Nat) (hd : d < 2) : grid r k d (wSO r)=↑r*(↑r*wRipple d) :=
      totalConst fun j hj => totalConst fun i hi => slowClock k d hd hj hi
    rw [e 0 (by decide),e 1 (by decide),← dist,← dist,show wRipple 0+wRipple 1=0 from rfl,
      Int.mul_zero,Int.mul_zero]
  · apply midZero K m (wSpindle r) (fun _ => 1)
    intro k d j i _ _ hi
    rw [spindleClock k d j hi,mo]
  · apply fastZero K m wRipple (fun _ _ => 1)
    intro k d j i _ _ _
    rw [rippleClock,Int.one_mul]
  · apply midZero K m (fun t => wSO r t*wSpindle r t) wRipple
    intro k d j i hd hj hi
    rw [slowClock k d hd hj hi,spindleClock k d j hi,mc]
  · apply fastZero K m (fun t => wSO r t*wRipple t) (fun d _ => wRipple d)
    intro k d j i hd hj hi
    rw [slowClock k d hd hj hi,rippleClock]
  · apply fastZero K m (fun t => wSpindle r t*wRipple t) (fun _ j => wRipple j)
    intro k d j i _ _ hi
    rw [spindleClock k d j hi,rippleClock]
  · intro b _
    apply perZero (r := r) K (pacCarrier r b)
    intro k d hd
    cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hd) with
    | inl h =>
      have z := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ h)
      subst d
      rw [gridProduct (pulse b) wRipple (by
        intro j i hj hi
        rw [pacCarrier,gateUp k b hj hi,rippleClock]),altSum,Int.mul_zero]
    | inr h =>
      subst d
      exact gridZero fun _ _ hj hi => (pac_so_down_silence _ _ _ (downClock k hj hi)).2

theorem pac_walsh_zero_dc_and_orthogonality (m : Nat) (_hm : 1 ≤ m) :
    Balanced (2*m) (2*(2*m)*(2*m)) := pac_walsh_cycles m 1


/- Connections between the identities and sign-based update rules. -/
theorem rem_orth_preserves_stability (h : dot u v=0) (hq : 0 < q) (g : Stable W v) :
    Stable (remApply W u p q) v := by
  intro i
  rw [rem_orth_preserves_true_field W p q h, vecScale, ml]
  exact posMul hq (g i)

theorem mix3_half_critical_boundary (h : Triple a b c) (hn : 0 < n) (e : q=2*p) :
    let s := mix3 a b c
    ∃ i, s i*remApply (hebbian3 a b c) s p q s i=0 := by
  obtain ⟨i,f⟩ := mix3_majority_coord_exists h hn
  refine ⟨i,twiceZero ?_⟩
  rw [mix3_spurious_local_field_exact p q h, f, mo, e, Int.sub_eq_add_neg, an, Int.mul_zero]

theorem mix3_below_half_stable (h : Triple a b c) (hn : 0 < n)
    (hp : 0 < p) (lo : 2*p < q) :
    Stable (remApply (hebbian3 a b c) (mix3 a b c) p q) (mix3 a b c) := by
  intro i
  apply reflectPos twoPos
  rw [mix3_spurious_local_field_exact p q h]
  apply posMul (posN hn)
  apply ltSub.mp
  rcases votes h i with e|e
  · rw [e,mo]; exact lo
  · rw [e,mc q]
    have g := ltMul (show (1 : Int)<3 by decide) (ltChain (posMul twoPos hp) lo)
    rw [Int.one_mul] at g
    exact ltChain lo g

theorem zero_sleep_unit_ratio : glyNum 1 1 d x k=awakeLoad x d k := by
  induction k with
  | zero => rw [glyNum,awakeLoad,Int.natCast_zero,mz,Int.add_zero]
  | succ k ih =>
    have one : (1 : Int)^k=1 := congrArg Int.ofNat (Nat.one_pow k)
    rw [glyNum,ih,one,mo,Int.one_mul,zero_sleep_linear_orbit]


theorem mix3_negQuad_gap_increase (h : Triple a b c) :
    let F := hebbian3 a b c
    let s := mix3 a b c
    let gap := fun R : Field n => negQuad R s-negQuad R a
    4*(gap (remApply F s p q)-q*gap F)=3*p*(↑n : Int)*↑n := by
  have reverse (x y : Int) : -x - -y=y-x := by
    rw [Int.sub_eq_add_neg,Int.neg_neg,ac]; rfl
  dsimp only [negQuad]
  have en := mix3_energy_exact h
  rw [reverse, reverse, ds, mix3_rem_gap_gain_exact p q h, ml 4 q, ds, en.1, en.2]
  have e (z : Int) : 4*(z*z)-3*z*z=z*z := by
    rw [show (4 : Int)=3+1 from rfl, disr, Int.one_mul, ← ma, ac, addSub]
  rw [e,disr,disr,ma q,ac,addSub]

theorem curvature_symmetric : Symmetric curvature := by
  unfold Symmetric
  decide

theorem curvature_quadratic (v : Vec 4) :
    let x := v ⟨0,by decide⟩
    let y := v ⟨1,by decide⟩
    quadForm curvature v=2*(x*x)+3*(y*y) := by
  let i : Fin 4 := ⟨0,by decide⟩
  let j : Fin 4 := ⟨1,by decide⟩
  let l : Fin 4 := ⟨2,by decide⟩
  let m : Fin 4 := ⟨3,by decide⟩
  let x := v i
  let y := v j
  let z := v l
  let t := v m
  let empty := 0+0*x+0*y+0*z+0*t
  change 0+x*(0+2*x+0*y+0*z+0*t)+y*(0+0*x+3*y+0*z+0*t)+z*empty+t*empty =
    2*(x*x)+3*(y*y)
  unfold empty
  (simp only [-eq_self, ma, ml, mc, Int.mul_zero, mz, Int.one_mul, mo, aa, al, ac, Int.add_zero, za, Int.neg_neg, Int.neg_zero] <;> rfl)

theorem curvature_psd (v : Vec 4) : 0 ≤ quadForm curvature v := by
  rw [curvature_quadratic, ← Int.natAbs_mul_self, ← Int.natAbs_mul_self]
  exact Int.zero_le_ofNat _

/- Family 4: Woodbury-Tikhonov dreaming-SHY spectral unification.
   Clears denominators for G(t) = (1 + t) Gbar^T (I + (t / n) Gbar Gbar^T)^{-1} Gbar
   with rational depth t = tn / td and ridge scale a = n / t = (n * td) / tn. -/
abbrev Rect (m n : Nat) := Fin m → Fin n → Int

def transpose {m n : Nat} (A : Rect m n) : Rect n m := fun j i => A i j
def rectVec {m n : Nat} (A : Rect m n) (x : Vec n) : Vec m := fun i => dot (A i) x
def rectMul {m k n : Nat} (A : Rect m k) (B : Rect k n) : Rect m n :=
  fun i j => vsum (fun r => A i r * B r j)
def gramN {m n : Nat} (Gbar : Rect m n) : Mat n := rectMul (transpose Gbar) Gbar
def gramM {m n : Nat} (Gbar : Rect m n) : Mat m := rectMul Gbar (transpose Gbar)
def resolventOp {k : Nat} (tn td nVal : Int) (M : Mat k) (x : Vec k) : Vec k :=
  vecAdd (vecScale (nVal * td) x) (vecScale tn (matVec M x))

def dreamNum (nVal tn td lam : Int) : Int := nVal * (td + tn) * lam
def dreamDen (nVal tn td lam : Int) : Int := nVal * td + tn * lam

private theorem leAdd {x y : Int} (hx : 0 ≤ x) (hy : 0 ≤ y) : 0 ≤ x + y := by
  obtain ⟨a, rfl⟩ := nnCast.mp hx
  obtain ⟨b, rfl⟩ := nnCast.mp hy
  exact nnCast.mpr ⟨a + b, rfl⟩

private theorem leMul {x y : Int} (hx : 0 ≤ x) (hy : 0 ≤ y) : 0 ≤ x * y := by
  obtain ⟨a, rfl⟩ := nnCast.mp hx
  obtain ⟨b, rfl⟩ := nnCast.mp hy
  exact nnCast.mpr ⟨a * b, rfl⟩

private theorem posAddNonneg {x y : Int} (hx : 0 < x) (hy : 0 ≤ y) : 0 < x + y := by
  obtain ⟨a, rfl⟩ := posCast.mp hx
  obtain ⟨b, rfl⟩ := nnCast.mp hy
  exact posCast.mpr ⟨a + b, by
    change (↑(a + 1) : Int) + ↑b = ↑(a + b + 1)
    rw [← Int.natCast_add, Nat.add_right_comm]⟩

private theorem leSub {x y : Int} : x ≤ y ↔ 0 ≤ y - x := by
  change Int.NonNeg (y - x) ↔ Int.NonNeg (y - x - 0)
  rw [subZero]

theorem rectVec_add {m n : Nat} (A : Rect m n) (x y : Vec n) (i : Fin m) :
    rectVec A (vecAdd x y) i = rectVec A x i + rectVec A y i :=
  dot_add (A i) x y

theorem rectVec_scale {m n : Nat} (A : Rect m n) (c : Int) (x : Vec n) (i : Fin m) :
    rectVec A (vecScale c x) i = c * rectVec A x i :=
  dot_scale (A i) x c

theorem rectVec_mul {m k n : Nat} (A : Rect m k) (B : Rect k n) (x : Vec n) (i : Fin m) :
    rectVec (rectMul A B) x i = rectVec A (rectVec B x) i := by
  unfold rectVec rectMul dot
  calc
    vsum (fun j => vsum (fun r => A i r * B r j) * x j)
      = vsum (fun j => vsum (fun r => (A i r * B r j) * x j)) :=
        vsum_congr fun j => by
          rw [mc, ← vsum_scale]
          exact vsum_congr fun r => mc _ _
    _ = vsum (fun r => vsum (fun j => (A i r * B r j) * x j)) := vsum_exchange _
    _ = vsum (fun r => A i r * vsum (fun j => B r j * x j)) :=
        vsum_congr fun r => by
          rw [← vsum_scale]
          exact vsum_congr fun j => ma _ _ _

theorem woodbury_pushthrough_commute {m n : Nat} (Gbar : Rect m n) (tn td nVal : Int)
    (y : Vec m) (i : Fin n) :
    rectVec (transpose Gbar) (resolventOp tn td nVal (gramM Gbar) y) i =
      resolventOp tn td nVal (gramN Gbar) (rectVec (transpose Gbar) y) i := by
  unfold resolventOp
  rw [rectVec_add, rectVec_scale, rectVec_scale]
  unfold vecAdd vecScale matVec gramM gramN
  have h1 : ∀ j, dot (rectMul Gbar (transpose Gbar) j) y =
      rectVec Gbar (rectVec (transpose Gbar) y) j :=
    fun j => rectVec_mul Gbar (transpose Gbar) y j
  have e : rectVec (transpose Gbar) (fun j => dot (rectMul Gbar (transpose Gbar) j) y) i =
      dot (rectMul (transpose Gbar) Gbar i) (rectVec (transpose Gbar) y) := by
    calc
      rectVec (transpose Gbar) (fun j => dot (rectMul Gbar (transpose Gbar) j) y) i
        = rectVec (transpose Gbar) (rectVec Gbar (rectVec (transpose Gbar) y)) i :=
          dot_congr (transpose Gbar i) h1
      _ = rectVec (rectMul (transpose Gbar) Gbar) (rectVec (transpose Gbar) y) i :=
          (rectVec_mul (transpose Gbar) Gbar (rectVec (transpose Gbar) y) i).symm
      _ = dot (rectMul (transpose Gbar) Gbar i) (rectVec (transpose Gbar) y) := rfl
  rw [e]

theorem woodbury_dreaming_resolvent_equiv {m n : Nat} (Gbar : Rect m n) (tn td nVal : Int)
    (x : Vec n) (y : Vec m)
    (hy : ∀ j, resolventOp tn td nVal (gramM Gbar) y j = rectVec Gbar x j) (i : Fin n) :
    resolventOp tn td nVal (gramN Gbar) (rectVec (transpose Gbar) y) i =
      matVec (gramN Gbar) x i := by
  rw [← woodbury_pushthrough_commute Gbar tn td nVal y i]
  have h1 : rectVec (transpose Gbar) (resolventOp tn td nVal (gramM Gbar) y) i =
      rectVec (transpose Gbar) (rectVec Gbar x) i :=
    dot_congr (transpose Gbar i) hy
  rw [h1, ← rectVec_mul (transpose Gbar) Gbar x i]
  rfl

theorem woodbury_dreaming_eigen_action {k : Nat} (G : Mat k) (v : Vec k)
    (tn td nVal lam : Int) (heig : ∀ i, matVec G v i = lam * v i) (i : Fin k) :
    resolventOp tn td nVal G v i = dreamDen nVal tn td lam * v i := by
  unfold resolventOp vecAdd vecScale dreamDen
  rw [heig i, ← ma, disr]

theorem dream_den_pos {nVal tn td lam : Int}
    (hn : 0 < nVal) (htd : 0 < td) (htn : 0 ≤ tn) (hlam : 0 ≤ lam) :
    0 < dreamDen nVal tn td lam :=
  posAddNonneg (posMul hn htd) (leMul htn hlam)

theorem dream_zero_nullspace (nVal tn td : Int) :
    dreamNum nVal tn td 0 = 0 := by
  unfold dreamNum
  exact Int.mul_zero _

theorem dream_orth_fixed_point (nVal tn td : Int) :
    dreamNum nVal tn td nVal = nVal * dreamDen nVal tn td nVal := by
  unfold dreamNum dreamDen
  rw [dist, disr, dist]
  (simp only [-eq_self, ma, ml, mc, Int.mul_zero, mz, Int.one_mul, mo, aa, al, ac, Int.add_zero, za, Int.neg_neg, Int.neg_zero] <;> rfl)

theorem dream_tikhonov_schur_identity (nVal tn td lam : Int) :
    tn * dreamNum nVal tn td lam =
      nVal * (td + tn) * (dreamDen nVal tn td lam - nVal * td) := by
  unfold dreamNum dreamDen
  rw [ac (nVal * td), addSub]
  (simp only [-eq_self, ma, ml, mc, Int.mul_zero, mz, Int.one_mul, mo, aa, al, ac, Int.add_zero, za, Int.neg_neg, Int.neg_zero] <;> rfl)

theorem dream_exact_distance_contraction (nVal tn td lam : Int) :
    dreamNum nVal tn td lam - nVal * dreamDen nVal tn td lam =
      nVal * td * (lam - nVal) := by
  unfold dreamNum dreamDen
  rw [dist, disr, dist, ds]
  have e : nVal * td * lam + nVal * tn * lam - (nVal * (nVal * td) + nVal * (tn * lam)) =
      nVal * td * lam - nVal * (nVal * td) := by
    rw [ma nVal tn lam, ac (nVal * td * lam), ac (nVal * (nVal * td)), subBoth]
  rw [e]
  have f : nVal * (nVal * td) = nVal * td * nVal := by (simp only [-eq_self, ma, ml, mc, Int.mul_zero, mz, Int.one_mul, mo, aa, al, ac, Int.add_zero, za, Int.neg_neg, Int.neg_zero] <;> rfl)
  rw [f]

theorem dream_super_mode_contracts_down {nVal tn td lam : Int}
    (hn : 0 < nVal) (htn : 0 < tn) (htd : 0 < td) (hgt : nVal < lam) :
    nVal * dreamDen nVal tn td lam < dreamNum nVal tn td lam ∧
      dreamNum nVal tn td lam < lam * dreamDen nVal tn td lam := by
  constructor
  · apply ltSub.mpr
    rw [dream_exact_distance_contraction]
    exact posMul (posMul hn htd) (ltSub.mp hgt)
  · apply ltSub.mpr
    have hdiff : lam * dreamDen nVal tn td lam - dreamNum nVal tn td lam =
        tn * lam * (lam - nVal) := by
      unfold dreamNum dreamDen
      rw [dist, dist, disr, ds]
      have h1 : lam * (nVal * td) = nVal * td * lam := by (simp only [-eq_self, ma, ml, mc, Int.mul_zero, mz, Int.one_mul, mo, aa, al, ac, Int.add_zero, za, Int.neg_neg, Int.neg_zero] <;> rfl)
      have h2 : lam * (tn * lam) = tn * lam * lam := by (simp only [-eq_self, ma, ml, mc, Int.mul_zero, mz, Int.one_mul, mo, aa, al, ac, Int.add_zero, za, Int.neg_neg, Int.neg_zero] <;> rfl)
      have h3 : nVal * tn * lam = tn * lam * nVal := by (simp only [-eq_self, ma, ml, mc, Int.mul_zero, mz, Int.one_mul, mo, aa, al, ac, Int.add_zero, za, Int.neg_neg, Int.neg_zero] <;> rfl)
      rw [h1, h2, h3, subBoth]
    rw [hdiff]
    exact posMul (posMul htn (ltChain hn hgt)) (ltSub.mp hgt)

theorem dream_sub_mode_lifts_up {nVal tn td lam : Int}
    (hn : 0 < nVal) (htn : 0 < tn) (htd : 0 < td) (hlam : 0 < lam) (hlt : lam < nVal) :
    lam * dreamDen nVal tn td lam < dreamNum nVal tn td lam ∧
      dreamNum nVal tn td lam < nVal * dreamDen nVal tn td lam := by
  constructor
  · apply ltSub.mpr
    have hdiff : dreamNum nVal tn td lam - lam * dreamDen nVal tn td lam =
        tn * lam * (nVal - lam) := by
      unfold dreamNum dreamDen
      rw [dist, dist, disr, ds]
      have h1 : lam * (nVal * td) = nVal * td * lam := by (simp only [-eq_self, ma, ml, mc, Int.mul_zero, mz, Int.one_mul, mo, aa, al, ac, Int.add_zero, za, Int.neg_neg, Int.neg_zero] <;> rfl)
      have h2 : lam * (tn * lam) = tn * lam * lam := by (simp only [-eq_self, ma, ml, mc, Int.mul_zero, mz, Int.one_mul, mo, aa, al, ac, Int.add_zero, za, Int.neg_neg, Int.neg_zero] <;> rfl)
      have h3 : nVal * tn * lam = tn * lam * nVal := by (simp only [-eq_self, ma, ml, mc, Int.mul_zero, mz, Int.one_mul, mo, aa, al, ac, Int.add_zero, za, Int.neg_neg, Int.neg_zero] <;> rfl)
      rw [h1, h2, h3, subBoth]
    rw [hdiff]
    exact posMul (posMul htn hlam) (ltSub.mp hlt)
  · apply ltSub.mpr
    have hdiff : nVal * dreamDen nVal tn td lam - dreamNum nVal tn td lam =
        nVal * td * (nVal - lam) := by
      rw [← negSub, dream_exact_distance_contraction, ← nm, negSub]
    rw [hdiff]
    exact posMul (posMul hn htd) (ltSub.mp hlt)

theorem dream_monotone_in_lambda {nVal tn td lam1 lam2 : Int}
    (hn : 0 < nVal) (htd : 0 < td) (htn : 0 ≤ tn) (hlt : lam1 < lam2) :
    dreamNum nVal tn td lam1 * dreamDen nVal tn td lam2 <
      dreamNum nVal tn td lam2 * dreamDen nVal tn td lam1 := by
  have hdiff : dreamNum nVal tn td lam2 * dreamDen nVal tn td lam1 -
      dreamNum nVal tn td lam1 * dreamDen nVal tn td lam2 =
      nVal * (td + tn) * (nVal * td) * (lam2 - lam1) := by
    let c := nVal * (td + tn)
    change c * lam2 * (nVal * td + tn * lam1) - c * lam1 * (nVal * td + tn * lam2) =
      c * (nVal * td) * (lam2 - lam1)
    rw [dist (c * lam2), dist (c * lam1), ds]
    have h1 : c * lam2 * (tn * lam1) = c * lam1 * (tn * lam2) := by (simp only [-eq_self, ma, ml, mc, Int.mul_zero, mz, Int.one_mul, mo, aa, al, ac, Int.add_zero, za, Int.neg_neg, Int.neg_zero] <;> rfl)
    rw [ac (c * lam2 * (nVal * td)), ac (c * lam1 * (nVal * td)), h1, subBoth]
    have h2 : c * lam2 * (nVal * td) = c * (nVal * td) * lam2 := by (simp only [-eq_self, ma, ml, mc, Int.mul_zero, mz, Int.one_mul, mo, aa, al, ac, Int.add_zero, za, Int.neg_neg, Int.neg_zero] <;> rfl)
    have h3 : c * lam1 * (nVal * td) = c * (nVal * td) * lam1 := by (simp only [-eq_self, ma, ml, mc, Int.mul_zero, mz, Int.one_mul, mo, aa, al, ac, Int.add_zero, za, Int.neg_neg, Int.neg_zero] <;> rfl)
    rw [h2, h3]
  apply ltSub.mpr
  rw [hdiff]
  exact posMul (posMul (posMul hn (posAddNonneg htd htn)) (posMul hn htd)) (ltSub.mp hlt)

theorem dream_spectral_whitening_ratio {nVal tn td lam1 lam2 : Int}
    (hn : 0 < nVal) (htn : 0 < tn) (htd : 0 < td) (hl1 : 0 < lam1) (hlt : lam1 < lam2) :
    dreamNum nVal tn td lam2 * dreamDen nVal tn td lam1 * lam1 <
      dreamNum nVal tn td lam1 * dreamDen nVal tn td lam2 * lam2 := by
  have hdiff : dreamNum nVal tn td lam1 * dreamDen nVal tn td lam2 * lam2 -
      dreamNum nVal tn td lam2 * dreamDen nVal tn td lam1 * lam1 =
      nVal * (td + tn) * lam1 * lam2 * tn * (lam2 - lam1) := by
    let c := nVal * (td + tn)
    change c * lam1 * (nVal * td + tn * lam2) * lam2 -
        c * lam2 * (nVal * td + tn * lam1) * lam1 =
      c * lam1 * lam2 * tn * (lam2 - lam1)
    rw [dist (c * lam1), dist (c * lam2), disr, disr, ds]
    have h1 : c * lam1 * (nVal * td) * lam2 = c * lam2 * (nVal * td) * lam1 := by (simp only [-eq_self, ma, ml, mc, Int.mul_zero, mz, Int.one_mul, mo, aa, al, ac, Int.add_zero, za, Int.neg_neg, Int.neg_zero] <;> rfl)
    rw [h1, subBoth]
    have h2 : c * lam1 * (tn * lam2) * lam2 = c * lam1 * lam2 * tn * lam2 := by (simp only [-eq_self, ma, ml, mc, Int.mul_zero, mz, Int.one_mul, mo, aa, al, ac, Int.add_zero, za, Int.neg_neg, Int.neg_zero] <;> rfl)
    have h3 : c * lam2 * (tn * lam1) * lam1 = c * lam1 * lam2 * tn * lam1 := by (simp only [-eq_self, ma, ml, mc, Int.mul_zero, mz, Int.one_mul, mo, aa, al, ac, Int.add_zero, za, Int.neg_neg, Int.neg_zero] <;> rfl)
    rw [h2, h3]
  apply ltSub.mpr
  rw [hdiff]
  have hpos := posMul (posMul (posMul (posMul hn (posAdd htd htn)) hl1) (ltChain hl1 hlt)) htn
  exact posMul hpos (ltSub.mp hlt)

theorem dream_depth_difference_identity (nVal tn1 td1 tn2 td2 lam : Int) :
    dreamNum nVal tn2 td2 lam * dreamDen nVal tn1 td1 lam -
      dreamNum nVal tn1 td1 lam * dreamDen nVal tn2 td2 lam =
      nVal * lam * (tn2 * td1 - tn1 * td2) * (nVal - lam) := by
  unfold dreamNum dreamDen
  have expand (a b c d : Int) :
      nVal * (a + b) * lam * (nVal * c + d * lam) =
        (nVal * nVal * lam) * (a * c + b * c) + (nVal * lam * lam) * (a * d + b * d) := by
    rw [dist nVal a b, disr (nVal * a) (nVal * b) lam, disr _ _ (nVal * c + d * lam),
        dist (nVal * a * lam), dist (nVal * b * lam),
        dist (nVal * nVal * lam), dist (nVal * lam * lam)]
    (simp only [-eq_self, ma, ml, mc, Int.mul_zero, mz, Int.one_mul, mo, aa, al, ac, Int.add_zero, za, Int.neg_neg, Int.neg_zero] <;> rfl)
  rw [expand td2 tn2 td1 tn1, expand td1 tn1 td2 tn2]
  have e : ∀ p q r s : Int, (p + q) - (r + s) = (p - r) + (q - s) := by
    intro p q r s
    rw [Int.sub_eq_add_neg, negSum, Int.sub_eq_add_neg, Int.sub_eq_add_neg]
    (simp only [-eq_self, ma, ml, mc, Int.mul_zero, mz, Int.one_mul, mo, aa, al, ac, Int.add_zero, za, Int.neg_neg, Int.neg_zero] <;> rfl)
  rw [e, ← ds, ← ds]
  have h1 : td2 * td1 + tn2 * td1 - (td1 * td2 + tn1 * td2) = tn2 * td1 - tn1 * td2 := by
    rw [mc td2 td1, subBoth]
  have h2 : td2 * tn1 + tn2 * tn1 - (td1 * tn2 + tn1 * tn2) = -(tn2 * td1 - tn1 * td2) := by
    rw [mc tn2 tn1, ac (td2 * tn1), ac (td1 * tn2), subBoth, mc td2 tn1, mc td1 tn2, negSub]
  rw [h1, h2, nm]
  have h3 : nVal * nVal * lam * (tn2 * td1 - tn1 * td2) =
      nVal * lam * (tn2 * td1 - tn1 * td2) * nVal := by (simp only [-eq_self, ma, ml, mc, Int.mul_zero, mz, Int.one_mul, mo, aa, al, ac, Int.add_zero, za, Int.neg_neg, Int.neg_zero] <;> rfl)
  have h4 : nVal * lam * lam * (tn2 * td1 - tn1 * td2) =
      nVal * lam * (tn2 * td1 - tn1 * td2) * lam := by (simp only [-eq_self, ma, ml, mc, Int.mul_zero, mz, Int.one_mul, mo, aa, al, ac, Int.add_zero, za, Int.neg_neg, Int.neg_zero] <;> rfl)
  rw [h3, h4, ← Int.sub_eq_add_neg, ← ds]

theorem dream_monotone_decreasing_in_t_super {nVal tn1 td1 tn2 td2 lam : Int}
    (hn : 0 < nVal) (hgt : nVal < lam) (ht : tn1 * td2 < tn2 * td1) :
    dreamNum nVal tn2 td2 lam * dreamDen nVal tn1 td1 lam <
      dreamNum nVal tn1 td1 lam * dreamDen nVal tn2 td2 lam := by
  apply ltSub.mpr
  have hneg : dreamNum nVal tn1 td1 lam * dreamDen nVal tn2 td2 lam -
      dreamNum nVal tn2 td2 lam * dreamDen nVal tn1 td1 lam =
      nVal * lam * (tn2 * td1 - tn1 * td2) * (lam - nVal) := by
    rw [← negSub, dream_depth_difference_identity, ← nm, negSub]
  rw [hneg]
  exact posMul (posMul (posMul hn (ltChain hn hgt)) (ltSub.mp ht)) (ltSub.mp hgt)

theorem dream_monotone_increasing_in_t_sub {nVal tn1 td1 tn2 td2 lam : Int}
    (hn : 0 < nVal) (hlam : 0 < lam) (hlt : lam < nVal) (ht : tn1 * td2 < tn2 * td1) :
    dreamNum nVal tn1 td1 lam * dreamDen nVal tn2 td2 lam <
      dreamNum nVal tn2 td2 lam * dreamDen nVal tn1 td1 lam := by
  apply ltSub.mpr
  rw [dream_depth_difference_identity]
  exact posMul (posMul (posMul hn hlam) (ltSub.mp ht)) (ltSub.mp hlt)

theorem dream_regime_whitening_vs_shy {nVal tn td lam k : Int} :
    (k * (nVal * td) ≤ tn * lam →
      k * dreamDen nVal tn td lam ≤ (k + 1) * (tn * lam)) ∧
    (k * (tn * lam) ≤ nVal * td →
      (k + 1) * (tn * lam) ≤ dreamDen nVal tn td lam) ∧
    (tn * lam = nVal * td →
      2 * (tn * lam) = dreamDen nVal tn td lam) := by
  refine ⟨?_, ?_, ?_⟩
  · intro h
    apply leSub.mpr
    unfold dreamDen
    rw [disr, Int.one_mul, dist, ac (k * (nVal * td)), subBoth]
    exact leSub.mp h
  · intro h
    apply leSub.mpr
    unfold dreamDen
    rw [disr, Int.one_mul, ac (nVal * td), ac (k * (tn * lam)), subBoth]
    exact leSub.mp h
  · intro h
    unfold dreamDen
    rw [← h, show (2 : Int) = 1 + 1 from rfl, disr, Int.one_mul]

def corrGbar : Rect 2 4 :=
  fun r i => if r.val = 1 && i.val = 3 then -1 else 1

def corrSupVec : Vec 4 :=
  fun i => if i.val = 3 then 0 else 2

def corrSubVec : Vec 4 :=
  fun i => if i.val = 3 then 2 else 0

def corrNullVec : Vec 4 :=
  fun i => if i.val = 0 then 1 else if i.val = 1 then -1 else 0

theorem dream_concrete_2x4_witness :
    (∀ i, matVec (gramN corrGbar) corrSupVec i = 6 * corrSupVec i) ∧
    (∀ i, matVec (gramN corrGbar) corrSubVec i = 2 * corrSubVec i) ∧
    (∀ i, matVec (gramN corrGbar) corrNullVec i = 0) ∧
    dreamNum 4 2 1 6 = 72 ∧ dreamDen 4 2 1 6 = 16 ∧
    dreamNum 4 2 1 2 = 24 ∧ dreamDen 4 2 1 2 = 8 ∧
    dreamNum 4 2 1 0 = 0 ∧
    dreamNum 4 2 1 4 = 4 * dreamDen 4 2 1 4 ∧
    (dreamNum 4 2 1 6 * dreamDen 4 2 1 2) * 2 < (dreamNum 4 2 1 2 * dreamDen 4 2 1 6) * 6 := by
  decide

end SleepConsolidation
