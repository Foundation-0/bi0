import WFFolded.Base

namespace WFFolded
open Ring
variable {R : Type} [Ring R]

/-- Expectation at the sum of n independent steps of size t, success rate x. -/
def avg (x t : R) : Nat → (R → R) → R
  | 0, f => f 0
  | n+1, f => (1-x)*avg x t n f + x*avg x t n (fun z => f (z+t))

variable (x t : R) (n : Nat)

theorem avgEq (f g : R → R) (h : ∀ z, f z = g z) : avg x t n f = avg x t n g := by
  induction n generalizing f g with
  | zero => exact h 0
  | succ n ih =>
    rw [avg, avg, ih f g h, ih _ (fun z => g (z+t)) (fun z => h (z+t))]

theorem avgConst (a : R) : avg x t n (fun _ => a) = a := by
  induction n with
  | zero => rfl
  | succ n ih => rw [avg, ih]; poly

theorem avgAdd (f g : R → R) :
    avg x t n (fun z => f z+g z) = avg x t n f + avg x t n g := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih =>
    rw [avg, ih, ih (fun z => f (z+t)) (fun z => g (z+t)), avg.eq_2 x t f n, avg.eq_2 x t g n]
    generalize avg x t n (fun z => f (z+t)) = u
    generalize avg x t n (fun z => g (z+t)) = w
    poly

theorem avgSub (f g : R → R) :
    avg x t n (fun z => f z-g z) = avg x t n f - avg x t n g := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih =>
    rw [avg, ih, ih (fun z => f (z+t)) (fun z => g (z+t)), avg.eq_2 x t f n, avg.eq_2 x t g n]
    generalize avg x t n (fun z => f (z+t)) = u
    generalize avg x t n (fun z => g (z+t)) = w
    poly

theorem avgScale (a : R) (f : R → R) :
    avg x t n (fun z => a*f z) = a*avg x t n f := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    rw [avg, ih, ih (fun z => f (z+t)), avg.eq_2 x t f n]
    generalize avg x t n (fun z => f (z+t)) = u
    poly

def span (t : R) : Nat → R
  | 0 => 0
  | n+1 => span t n+t

def fall (t : R) : Nat → R → R
  | 0, _ => 1
  | j+1, z => z*fall t j (z-t)

def power (x : R) : Nat → R
  | 0 => 1
  | j+1 => x*power x j

theorem fallStep (j : Nat) (z : R) :
    fall t (j+1) (z+t) = fall t (j+1) z + span t (j+1)*fall t j z := by
  induction j generalizing z with
  | zero => rw [fall, fall, fall, fall, fall, span, span]; poly
  | succ j ih =>
    have e := ih (z-t)
    rw [undo] at e
    rw [fall, show z+t-t = z from (subIntro rfl).symm, fall.eq_2 t z (j+1), span.eq_2 t (j+1)]
    have k := congrArg (z*·) e
    rw [dist, ml z, show z*fall t j (z-t) = fall t (j+1) z from rfl] at k
    rw [rd, k]
    poly

theorem factorialMoment (j : Nat) :
    avg x t n (fall t j) = fall t j (span t n)*power x j := by
  induction n generalizing j with
  | zero =>
    cases j with
    | zero => exact (mo _).symm
    | succ j => change (0:R)*_ = (0:R)*_*_; rw [zm, zm, zm]
  | succ n ih =>
    cases j with
    | zero => change avg x t (n+1) (fun _ => 1) = 1*1; rw [avgConst, mo]
    | succ j =>
      rw [avg, avgEq x t n _ _ (fallStep t j), avgAdd, avgScale, ih, ih, span.eq_2 t n, fallStep,
        power.eq_2 x j]
      poly
end WFFolded
