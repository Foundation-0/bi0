import Init

namespace Driven
-- Clear a common rate and mass denominator. J is represented by F 0 minus B 0.
theorem constantCurrent (F B : Nat → Nat) (N : Nat)
    (node : ∀ i, i < N → F i + B (i+1) = F (i+1) + B i)
    (n : Nat) (hn : n ≤ N) : F n + B 0 = F 0 + B n := by
  induction n with
  | zero => rfl
  | succ i ih =>
    have prev := ih (Nat.le_of_succ_le hn)
    have e : B i + (F (i+1) + B 0) = B i + (F 0 + B (i+1)) := by
      rw [← Nat.add_assoc, Nat.add_comm (B i), ← node i hn,
          Nat.add_right_comm, prev, Nat.add_right_comm, Nat.add_comm (B i),
          Nat.add_assoc]
    exact Nat.le_antisymm
      (Nat.le_of_not_gt fun h => Nat.not_lt_of_ge (Nat.le_of_eq e) (Nat.add_lt_add_left h _))
      (Nat.le_of_not_gt fun h => Nat.not_lt_of_ge (Nat.le_of_eq e.symm) (Nat.add_lt_add_left h _))

theorem forward {f b u v : Nat} (e : f + v = u + b) (j : v < u) : b < f := by
  have h := Nat.add_lt_add_left j b
  rw [Nat.add_comm b u, ← e, Nat.add_comm b v, Nat.add_comm f v] at h
  exact Nat.lt_of_add_lt_add_left h

theorem reverse {f b u v : Nat} (e : f + v = u + b) (j : u < v) : f < b :=
  forward (u := v) (v := u) ((Nat.add_comm b u).trans (e.symm.trans (Nat.add_comm f v))) j

theorem assoc (x y z : Nat) : x*y*z = x*(y*z) := by
  induction z with
  | zero => rfl
  | succ z ih => rw [Nat.mul_succ, ih, Nat.mul_succ y, Nat.mul_add]

theorem swap (x y z : Nat) : x*(y*z) = y*(x*z) := by
  rw [← assoc, Nat.mul_comm x y, assoc]

theorem cancel {a b c : Nat} (h : a*b < a*c) : b < c :=
  Nat.lt_of_not_ge fun bad => Nat.not_lt_of_ge (Nat.mul_le_mul_left a bad) h

-- Compare p'/p to w'/w using d*w' = b*w (or a majorant).
theorem localRatio {p q w z b d : Nat} (hp : 0 < w)
    (flux : d*q < b*p) (env : b*w ≤ d*z) : q*w < z*p := by
  apply cancel (a := d)
  rw [Nat.mul_comm q w, swap]
  have h := Nat.mul_lt_mul_of_pos_left flux hp
  rw [← assoc w b, Nat.mul_comm w b] at h
  rw [← assoc d]
  exact Nat.lt_of_lt_of_le h (Nat.mul_le_mul_right p env)

def block (p : Nat → Nat) (i : Nat) : Nat → Nat
  | 0 => p i
  | n+1 => block p i n + p (i+n+1)

theorem sumStrict (p w : Nat → Nat) (a b i n : Nat)
    (h : ∀ j, i ≤ j → j ≤ i+n → a*p j < b*w j) :
    a*block p i n < b*block w i n := by
  induction n with
  | zero => exact h i (Nat.le_refl _) (Nat.le_refl _)
  | succ n ih =>
    change a*(block p i n + p (i+n+1)) < b*(block w i n + w (i+n+1))
    rw [Nat.mul_add, Nat.mul_add]
    exact Nat.add_lt_add (ih fun j l r => h j l (Nat.le_succ_of_le r))
      (h _ (Nat.le_add_right i (n+1)) (Nat.le_refl _))

theorem extendRatio {a b c x y z : Nat} (hz : 0 < z) (hx : 0 < x)
    (h : b*x < y*a) (g : c*y < z*b) : c*x < z*a := by
  apply cancel (a := y)
  have s := Nat.mul_lt_mul_of_pos_left g hx
  rw [swap x c, Nat.mul_comm x y, ← swap y c, swap x z, Nat.mul_comm x b] at s
  have t := Nat.mul_lt_mul_of_pos_left h hz
  rw [swap z y] at t
  exact Nat.lt_trans s t

theorem separated (p w : Nat → Nat) (pos : ∀ i, 0 < w i)
    (i j : Nat) (lt : i < j)
    (step : ∀ n, n < j → p (n+1)*w n < w (n+1)*p n) :
    p j*w i < w j*p i := by
  induction j with
  | zero => exact False.elim (Nat.not_lt_zero i lt)
  | succ j ih =>
    cases Nat.lt_or_ge i j with
    | inl l => exact extendRatio (pos _) (pos _) (ih l fun n hn =>
        step n (Nat.le_succ_of_le hn)) (step j (Nat.lt_succ_self _))
    | inr r =>
      have e := Nat.le_antisymm (Nat.le_of_succ_le_succ lt) r
      subst i
      exact step j (Nat.lt_succ_self _)

-- k+1 is the first tail state. Odds comparison equals normalized tail comparison.
theorem tailDominance (p w b d : Nat → Nat) (k t : Nat) (pos : ∀ i, 0 < w i)
    (flux : ∀ i, i < k+1+t → d i*p (i+1) < b i*p i)
    (env : ∀ i, i < k+1+t → b i*w i ≤ d i*w (i+1)) :
    block p (k+1) t * block w 0 k < block w (k+1) t * block p 0 k := by
  apply sumStrict w p
  intro i _ hi
  rw [Nat.mul_comm, Nat.mul_comm (block w (k+1) t)]
  apply sumStrict p w
  intro j hj endj
  rw [Nat.mul_comm, Nat.mul_comm (p i)]
  rw [Nat.zero_add] at hi
  exact separated p w pos i j (Nat.le_trans (Nat.succ_le_succ hi) hj)
    fun n hn => localRatio (pos _) (flux n (Nat.lt_of_lt_of_le hn endj))
      (env n (Nat.lt_of_lt_of_le hn endj))

-- For each root, omit each edge in cyclic order and orient the path inward.
-- Arguments are clockwise rates starting at root, then corresponding reverses.
def tree3 (_a b c x y _z : Nat) := b*c + x*c + x*y
def tree4 (_a b c d x y z _u : Nat) := b*c*d + x*c*d + x*y*d + x*y*z

theorem ring3 :
    let a := tree3 1 1 1 1 2 0
    let b := tree3 1 1 1 2 0 1
    let c := tree3 1 1 1 0 1 2
    a = 4 ∧ b = 3 ∧ c = 1 ∧ a = b+c ∧ 2*b = a+2*c ∧ 3*c = b := by
  decide

theorem ring4 :
    let a := tree4 1 1 1 1 1 2 3 0
    let b := tree4 1 1 1 1 2 3 0 1
    let c := tree4 1 1 1 1 3 0 1 2
    let d := tree4 1 1 1 1 0 1 2 3
    a = 10 ∧ b = 9 ∧ c = 4 ∧ d = 1 ∧
    a = b+d ∧ 2*b = a+2*c ∧ 3*c = b+3*d ∧ 4*d = c := by
  decide

theorem pumpBreak :
    let a := tree3 1 1 0 1 2 1
    let b := tree3 1 0 1 2 1 1
    let c := tree3 0 1 1 1 1 2
    2*a = b ∧ 2*b = a+2*c ∧ 2*c = a+b ∧ a < b ∧ b < 2*c ∧
    c*5 > (a+b+c)*1 := by
  decide

-- Unit reversible path, extra arcs 2→0 at 2 and 1→3 at 1.
theorem competingCycles :
    let a := 7
    let b := 3
    let c := 2
    let d := 5
    a = b+2*c ∧ 3*b = a+c ∧ 4*c = b+d ∧ d = c+b ∧ a > b ∧ b > c ∧ c < d := by
  decide

-- w may be equilibrium, geometric, or factorial-scaled Poisson weights.
theorem positiveCurrentTail (p w b d : Nat → Nat) (k t : Nat)
    (pos : ∀ i, 0 < w i)
    (node : ∀ i, i < k+t →
      b i*p i + d (i+1)*p (i+2) = b (i+1)*p (i+1) + d i*p (i+1))
    (j : d 0*p 1 < b 0*p 0)
    (env : ∀ i, i < k+1+t → b i*w i ≤ d i*w (i+1)) :
    block p (k+1) t * block w 0 k < block w (k+1) t * block p 0 k := by
  apply tailDominance p w b d k t pos _ env
  intro i hi
  rw [Nat.succ_add] at hi
  exact forward (constantCurrent (fun n => b n*p n) (fun n => d n*p (n+1))
    (k+t) node i (Nat.le_of_succ_le_succ hi)) j

end Driven
#print axioms Driven.constantCurrent
#print axioms Driven.forward
#print axioms Driven.reverse
#print axioms Driven.assoc
#print axioms Driven.swap
#print axioms Driven.cancel
#print axioms Driven.localRatio
#print axioms Driven.sumStrict
#print axioms Driven.extendRatio
#print axioms Driven.separated
#print axioms Driven.tailDominance
#print axioms Driven.ring3
#print axioms Driven.ring4
#print axioms Driven.pumpBreak
#print axioms Driven.competingCycles
#print axioms Driven.positiveCurrentTail
