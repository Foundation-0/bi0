import WFFolded.Binomial
import WFFolded.Poly

namespace WFFolded
open Ring
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
variable {R : Type} [Ring R] (x t : R) (n : Nat)

/-- t = 1/n, expressed without field division. -/
theorem normalized (unit : span t n = 1) (j : Nat) :
    avg x t n (fall t j) = fall t j 1*power x j := by rw [factorialMoment, unit]

def mu (x t : R) (n j : Nat) := avg x t n (fun z => power (z-x) j)

def fourth (x t : R) := three*v x*v x*t*t+v x*(1-six*v x)*t*t*t

theorem mu1 (unit : span t n = 1) : mu x t n 1 = 0 := by
  unfold mu
  rw [avgEq x t n _ (fun z => fall t 1 z-x) (by intro z; dsimp only [power, fall]; poly),
    avgSub, normalized x t n unit, avgConst]
  dsimp only [power, fall]
  poly

theorem mu2 (unit : span t n = 1) : mu x t n 2 = v x*t := by
  unfold mu
  rw [avgEq x t n _ (fun z => fall t 2 z+(t-two*x)*fall t 1 z+x*x)
      (by intro z; dsimp only [power, fall]; poly),
    avgAdd, avgAdd, avgScale, normalized x t n unit, normalized x t n unit, avgConst]
  dsimp only [power, fall]
  unfold v
  poly

theorem mu3 (unit : span t n = 1) : mu x t n 3 = skew x*t*t := by
  unfold mu
  rw [avgEq x t n _ (fun z => fall t 3 z+three*(t-x)*fall t 2 z+
      (t*t-three*t*x+three*x*x)*fall t 1 z-x*x*x)
      (by intro z; dsimp only [power, fall]; poly),
    avgSub, avgAdd, avgAdd, avgScale, avgScale, normalized x t n unit,
    normalized x t n unit, normalized x t n unit, avgConst]
  dsimp only [power, fall]
  unfold skew v
  poly

theorem pull {a b c d : R} (h : b = a+c) : d+b = a+(d+c) := by
  rw [h, al d a]

theorem matchHead {a b c d : R} (h : c = a+d) (k : b = d) :
    a+b = c := by rw [h, k]

macro "quarticPoly" : tactic => `(tactic| (
  all_goals conv => lhs; simp only [two, three, four, six, twelve, dist, rd, ms, sm, ads, sad, ss, sds, mz, zm, mo, om, az, za, sz]
  all_goals conv => rhs; simp only [two, three, four, six, twelve, dist, rd, ms, sm, ads, sad, ss, sds, mz, zm, mo, om, az, za, sz]
  all_goals first | apply cross | apply subIntro | symm; apply subIntro | skip
  all_goals conv => lhs; simp only [ma, mc, ml]
  all_goals conv => rhs; simp only [ma, mc, ml]
  all_goals apply trail
  all_goals conv => lhs; simp only [aa, za]
  all_goals conv => rhs; simp only [aa, za]
  all_goals repeat (first | rfl | (apply matchHead; focus repeat (first | rfl | apply pull)))
  ))


theorem mu4 (unit : span t n = 1) : mu x t n 4 = fourth x t := by
  unfold mu
  rw [avgEq x t n _ (fun z => fall t 4 z+(six*t-four*x)*fall t 3 z+
      ((six+1)*t*t-twelve*x*t+six*x*x)*fall t 2 z+
      (t*t*t-four*x*t*t+six*x*x*t-four*x*x*x)*fall t 1 z+x*x*x*x)
      (by intro z; dsimp only [power, fall]; quarticPoly),
    avgAdd, avgAdd, avgAdd, avgAdd, avgScale, avgScale, avgScale,
    normalized x t n unit, normalized x t n unit, normalized x t n unit,
    normalized x t n unit, avgConst]
  dsimp only [power, fall]
  unfold fourth v
  quarticPoly

theorem taylor (f : P4 R) (z : R) :
    eval f z-eval f x =
      eval (D f) x*power (z-x) 1+eval (halfD2 f) x*power (z-x) 2+
      (f.d+four*f.e*x)*power (z-x) 3+f.e*power (z-x) 4 := by
  generalize hd : z-x = d
  have k := congrArg (· + x) hd
  rw [undo] at k
  rw [k]
  dsimp only [power]
  unfold eval D halfD2
  quarticPoly

theorem taylorGenerator (unit : span t n = 1) (f : P4 R) :
    avg x t n (fun z => eval f z-eval f x) =
      t*eval (L f) x + (f.d+four*f.e*x)*(skew x*t*t)+f.e*fourth x t := by
  rw [avgEq x t n _ _ (taylor x f), avgAdd, avgAdd, avgAdd,
    avgScale, avgScale, avgScale, avgScale]
  change eval (D f) x*mu x t n 1+eval (halfD2 f) x*mu x t n 2+
    (f.d+four*f.e*x)*mu x t n 3+f.e*mu x t n 4 = _
  rw [mu1 x t n unit, mu2 x t n unit, mu3 x t n unit, mu4 x t n unit,
    mz, za, generator, mc t, mc (v x) (eval (halfD2 f) x), ma _ (v x)]
end WFFolded
