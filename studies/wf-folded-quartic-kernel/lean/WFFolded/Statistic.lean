import WFFolded.Kernel

namespace WFFolded
open Ring
variable {R : Type} [Ring R]

/-- Inverse denominators 1/(n)_j through the requested order. -/
structure Weights (R : Type) [Ring R] (n k : Nat) where
  inv : Nat → R
  unit : ∀ j, j ≤ k → inv j*fall 1 j (span 1 n) = 1

variable {n m k : Nat} (x y : R)

def ratio (w : Weights R n k) (j : Nat) (z : R) := w.inv j*fall 1 j z

theorem unbiasedPower (w : Weights R n k) (j : Nat) (hj : j ≤ k) :
    avg x 1 n (ratio w j) = power x j := by
  unfold ratio
  rw [avgScale, factorialMoment, ← ma, w.unit j hj, om]

def estimate (a b c : R) := a-three*b+two*c

def column (w : Weights R n 4) (j : Nat) (z : R) :=
  estimate (ratio w j z) (ratio w (j+1) z) (ratio w (j+2) z)

theorem avgColumn (w : Weights R n 4) (j : Nat) (h : j+2 ≤ 4) :
    avg x 1 n (column w j) = estimate (power x j) (power x (j+1)) (power x (j+2)) := by
  unfold column estimate
  rw [avgAdd, avgSub, avgScale, avgScale, unbiasedPower x w j (Nat.le_of_succ_le (Nat.le_of_succ_le h)),
    unbiasedPower x w (j+1) (Nat.le_of_succ_le h), unbiasedPower x w (j+2) h]

theorem slope (w : Weights R n 4) : avg x 1 n (column w 1) = skew x := by
  rw [avgColumn x w 1 (by decide), expandSkew]
  dsimp only [power,estimate]
  poly

theorem intercept (w : Weights R n 4) : avg x 1 n (column w 2) = skew x*x := by
  rw [avgColumn x w 2 (by decide), expandSkew]
  dsimp only [power,estimate]
  poly

def statistic (w : Weights R n 4) (r : Weights R m 1) (i j : R) :=
  twelve*(column w 2 i-column w 1 i*ratio r 1 j)

theorem avgRight (a : R) (f : R → R) :
    avg x 1 n (fun z => f z*a) = avg x 1 n f*a := by
  rw [avgEq x 1 n _ _ (fun z => mc (f z) a), avgScale, mc a]

theorem unbiasedStatistic (_hn : 4 ≤ n) (_hm : 1 ≤ m)
    (w : Weights R n 4) (r : Weights R m 1) :
    avg x 1 n (fun i => avg y 1 m (statistic w r i)) = K4 x y := by
  have inner (i : R) : avg y 1 m (statistic w r i) =
      twelve*(column w 2 i-column w 1 i*y) := by
    unfold statistic
    rw [avgScale, avgSub, avgConst, avgScale, unbiasedPower y r 1 (Nat.le_refl 1)]
    change twelve*(_-_* (y*1)) = _
    rw [mo]
  rw [avgEq x 1 n _ _ inner, avgScale, avgSub, avgRight, slope, intercept]
  unfold K4
  rw [ma, ms (skew x)]
end WFFolded
