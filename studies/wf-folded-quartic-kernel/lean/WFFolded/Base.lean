import Init

namespace WFFolded

/-- The identities work in any commutative ring. Only the indicated
    divisions need units. Keeping the laws explicit avoids quotients. -/
class Ring (R : Type) extends Add R, Mul R, Sub R, Zero R, One R where
  aa (a b c : R) : a+b+c = a+(b+c)
  ac (a b : R) : a+b = b+a
  az (a : R) : a+0 = a
  ma (a b c : R) : a*b*c = a*(b*c)
  mc (a b : R) : a*b = b*a
  mo (a : R) : a*1 = a
  dist (a b c : R) : a*(b+c) = a*b+a*c
  undo (a b : R) : a-b+b = a

open Ring
variable {R : Type} [Ring R]

theorem cancel (a b c : R) (h : a+c = b+c) : a = b := by
  have k := congrArg (· + (0-c)) h
  rw [aa, aa, ac c, undo, az, az] at k
  exact k

theorem subIntro {a b c : R} (h : a+c = b) : a = b-c :=
  cancel _ _ c (h.trans (undo b c).symm)

theorem sz (a : R) : a-0 = a := by rw [← undo a 0, az, ← az (a-0-0), undo]

theorem za (a : R) : 0+a = a := by rw [ac, az]
theorem om (a : R) : 1*a = a := by rw [mc, mo]
theorem mz (a : R) : a*0 = 0 := by
  apply cancel _ _ (a*0)
  rw [← dist, az, za]
theorem zm (a : R) : 0*a = 0 := by rw [mc, mz]
theorem al (a b c : R) : a+(b+c) = b+(a+c) := by rw [← aa, ac a b, aa]
theorem ml (a b c : R) : a*(b*c) = b*(a*c) := by rw [← ma, mc a b, ma]
theorem rd (a b c : R) : (a+b)*c = a*c+b*c := by rw [mc, dist, mc c, mc c]
theorem ms (a b c : R) : a*(b-c) = a*b-a*c := by
  apply subIntro
  rw [← dist, undo]
theorem sm (a b c : R) : (a-b)*c = a*c-b*c := by rw [mc, ms, mc c, mc c]
theorem ads (a b c : R) : a+(b-c) = a+b-c := by
  apply subIntro
  rw [aa, undo]
theorem sad (a b c : R) : a-b+c = a+c-b := by rw [ac, ads, ac c]
theorem ss (a b c : R) : a-b-c = a-(b+c) := by
  apply subIntro
  rw [ac b, ← aa, undo, undo]
theorem sds (a b c : R) : a-(b-c) = a+c-b := by
  apply subIntro
  rw [← undo b c, ← aa, show b-c+c-c = b-c from (subIntro rfl).symm, undo]

theorem cross {a b c d : R} (h : a+d = c+b) : a-b = c-d := by
  apply subIntro
  apply cancel _ _ b
  rw [aa, ac d, ← aa, undo, h]

/-- Small coefficient notation, expanded only during polynomial proofs. -/
def two : R := 1+1
def three : R := two+1
def four : R := two+two
def six : R := three+three
def twelve : R := six+six

theorem trail {a b : R} (h : a+0 = b+0) : a = b := cancel _ _ 0 h

macro "poly" : tactic => `(tactic| (
  all_goals conv => lhs; simp only [two, three, four, six, twelve, dist, rd, ms, sm, ads, sad, ss, sds, mz, zm, mo, om, az, za, sz]
  all_goals conv => rhs; simp only [two, three, four, six, twelve, dist, rd, ms, sm, ads, sad, ss, sds, mz, zm, mo, om, az, za, sz]
  all_goals first | apply cross | apply subIntro | symm; apply subIntro | skip
  all_goals apply trail
  all_goals conv => lhs; simp only [ma, mc, ml, aa, al, za]
  all_goals conv => rhs; simp only [ma, mc, ml, aa, al, za]
  ))

theorem divCancel {d t a b : R} (unit : d*t = 1) (h : d*a = d*b) : a = b := by
  have e := congrArg (t*·) h
  rw [← ma, ← ma, mc t d, unit, om, om] at e
  exact e

def v (x : R) := x*(1-x)
def skew (x : R) := v x*(1-two*x)

theorem flipV (x : R) : v (1-x) = v x := by unfold v; poly
theorem flipSkew (x : R) : skew (1-x) = 0-skew x := by unfold skew; rw [flipV]; poly
theorem expandSkew (x : R) : skew x = x-three*x*x+two*x*x*x := by unfold skew v; poly
end WFFolded
