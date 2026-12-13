/-
Exact identities used in population biology, stated over the integers with
every division cleared, and proved from Lean's core library only (no Mathlib).

Reading guide for each theorem: the comment above it says which textbook
statement it is, and which quantities were multiplied through to avoid
fractions. Nothing here is new mathematics. The point is that the algebra
these fields rely on is checked by the Lean kernel rather than by eye.

Written by an AI agent. Not reviewed by a person.
-/

namespace Bi0

set_option linter.unusedSimpArgs false

theorem sq_nonneg (y : Int) : 0 ≤ y * y := by
  rw [← Int.natAbs_mul_self]; exact Int.natCast_nonneg _

/-! ## 1. The Price equation -/

/-- One parent: number of offspring `w`, the parent's trait value `z`, and the
sum of its offspring's trait values divided by `w`, written `z'`.
(`w * z'` is then the total trait value of that parent's offspring.) -/
structure Parent where
  w : Int
  z : Int
  z' : Int

/-- Number of parents, as an integer. -/
def count : List Parent → Int
  | [] => 0
  | _ :: t => 1 + count t

/-- Total number of offspring. -/
def sumW : List Parent → Int
  | [] => 0
  | p :: t => p.w + sumW t

/-- Sum of parent trait values. -/
def sumZ : List Parent → Int
  | [] => 0
  | p :: t => p.z + sumZ t

/-- Sum of `w * z` over parents. -/
def sumWZ : List Parent → Int
  | [] => 0
  | p :: t => p.w * p.z + sumWZ t

/-- Sum of offspring trait values, `w * z'` over parents. -/
def sumWZ' : List Parent → Int
  | [] => 0
  | p :: t => p.w * p.z' + sumWZ' t

/-- Transmission term: sum of `w * (z' - z)` over parents. -/
def sumWD : List Parent → Int
  | [] => 0
  | p :: t => p.w * (p.z' - p.z) + sumWD t

theorem sumWD_eq (l : List Parent) : sumWD l = sumWZ' l - sumWZ l := by
  induction l with
  | nil => simp [sumWD, sumWZ', sumWZ]
  | cons p t ih =>
    simp only [sumWD, sumWZ', sumWZ, ih, Int.mul_sub]
    omega

/-- **Price equation**, for any finite list of parents.

Textbook form: `wbar * (zbar' - zbar) = Cov(w, z) + E[w * (z' - z)]`, where
`zbar = sumZ / n`, `zbar' = sumWZ' / sumW`, `wbar = sumW / n`.
Multiply through by `n * n`:

  `n * sumWZ' - sumW * sumZ`  is  `n^2 * wbar * (zbar' - zbar)`,
  `n * sumWZ  - sumW * sumZ`  is  `n^2 * Cov(w, z)`   (selection),
  `n * sumWD`                 is  `n^2 * E[w * (z' - z)]` (transmission). -/
theorem price (l : List Parent) :
    count l * sumWZ' l - sumW l * sumZ l
      = (count l * sumWZ l - sumW l * sumZ l) + count l * sumWD l := by
  rw [sumWD_eq, Int.mul_sub]
  omega

/-! ## 2. Mean fitness cannot fall when the trait is fitness itself -/

def lenZ : List Int → Int
  | [] => 0
  | _ :: t => 1 + lenZ t

def sum1 : List Int → Int
  | [] => 0
  | x :: t => x + sum1 t

def sum2 : List Int → Int
  | [] => 0
  | x :: t => x * x + sum2 t

/-- Sum of squared distances from a fixed value `a`. -/
def sumDev (a : Int) : List Int → Int
  | [] => 0
  | x :: t => (x - a) * (x - a) + sumDev a t

theorem sumDev_nonneg (a : Int) (l : List Int) : 0 ≤ sumDev a l := by
  induction l with
  | nil => exact Int.le_refl 0
  | cons x t ih =>
    have h : 0 ≤ (x - a) * (x - a) := sq_nonneg (x - a)
    simp only [sumDev]
    omega

theorem sumDev_eq (a : Int) (l : List Int) :
    sumDev a l = sum2 l - 2 * (a * sum1 l) + lenZ l * (a * a) := by
  induction l with
  | nil => simp [sumDev, sum2, sum1, lenZ]
  | cons x t ih =>
    simp only [sumDev, sum2, sum1, lenZ, ih, Int.mul_add, Int.add_mul, Int.mul_sub,
      Int.sub_mul, Int.one_mul, Int.mul_comm x a]
    omega

/-- `n * (sum of squares) - (sum)^2` is `n^2` times the variance; it is never
negative. This is the Cauchy-Schwarz inequality for a list against all-ones. -/
theorem variance_nonneg (l : List Int) : 0 ≤ lenZ l * sum2 l - sum1 l * sum1 l := by
  induction l with
  | nil => simp only [lenZ, sum2, sum1]; omega
  | cons x t ih =>
    have h1 := sumDev_nonneg x t
    have h2 := sumDev_eq x t
    simp only [lenZ, sum2, sum1, Int.mul_add, Int.add_mul, Int.one_mul, Int.mul_comm (sum1 t) x]
    simp only [Int.mul_comm (lenZ t) (x * x)] at *
    omega

/-- Simplest form of Fisher's "fundamental theorem": if the trait *is* the
number of offspring and offspring copy their parent exactly, the mean trait
after selection (`sum2 / sum1`) is at least the mean before (`sum1 / n`).
Cross-multiplied: `n * sum2 >= sum1 * sum1`. The size of the gain is the
variance, by `price` with `z = z' = w`. -/
theorem mean_fitness_does_not_fall (l : List Int) : sum1 l * sum1 l ≤ lenZ l * sum2 l := by
  have h := variance_nonneg l
  omega

/-! ## 3. Peeling one layer: within groups and between groups -/

/-- An individual inside a group: offspring count `w`, trait `z`. -/
structure Ind where
  w : Int
  z : Int

def gN : List Ind → Int
  | [] => 0
  | _ :: t => 1 + gN t

def gW : List Ind → Int
  | [] => 0
  | i :: t => i.w + gW t

def gZ : List Ind → Int
  | [] => 0
  | i :: t => i.z + gZ t

def gWZ : List Ind → Int
  | [] => 0
  | i :: t => i.w * i.z + gWZ t

/-- All groups laid end to end: the whole population. -/
def flat : List (List Ind) → List Ind
  | [] => []
  | g :: t => g ++ flat t

/-- Number of groups. -/
def groups : List (List Ind) → Int
  | [] => 0
  | _ :: t => 1 + groups t

/-- Every group has exactly `m` members. -/
def allSize (m : Int) : List (List Ind) → Prop
  | [] => True
  | g :: t => gN g = m ∧ allSize m t

/-- Sum over groups of `m * gWZ g - gW g * gZ g`, i.e. `m^2` times the
covariance of `w` and `z` inside each group. -/
def within (m : Int) : List (List Ind) → Int
  | [] => 0
  | g :: t => (m * gWZ g - gW g * gZ g) + within m t

/-- Sum over groups of (group total of `w`) times (group total of `z`). -/
def totalsProduct : List (List Ind) → Int
  | [] => 0
  | g :: t => gW g * gZ g + totalsProduct t

theorem gN_append (a b : List Ind) : gN (a ++ b) = gN a + gN b := by
  induction a with
  | nil => simp [gN]
  | cons i t ih => simp only [List.cons_append, gN, ih]; omega

theorem gW_append (a b : List Ind) : gW (a ++ b) = gW a + gW b := by
  induction a with
  | nil => simp [gW]
  | cons i t ih => simp only [List.cons_append, gW, ih]; omega

theorem gZ_append (a b : List Ind) : gZ (a ++ b) = gZ a + gZ b := by
  induction a with
  | nil => simp [gZ]
  | cons i t ih => simp only [List.cons_append, gZ, ih]; omega

theorem gWZ_append (a b : List Ind) : gWZ (a ++ b) = gWZ a + gWZ b := by
  induction a with
  | nil => simp [gWZ]
  | cons i t ih => simp only [List.cons_append, gWZ, ih]; omega

theorem gN_flat (m : Int) (gs : List (List Ind)) (h : allSize m gs) :
    gN (flat gs) = groups gs * m := by
  induction gs with
  | nil => simp [flat, gN, groups]
  | cons g t ih =>
    have hg : gN g = m := h.1
    have ht := ih h.2
    simp only [flat, groups, gN_append, hg, ht, Int.add_mul, Int.one_mul]

theorem within_eq (m : Int) (gs : List (List Ind)) :
    within m gs = m * gWZ (flat gs) - totalsProduct gs := by
  induction gs with
  | nil => simp [within, flat, gWZ, totalsProduct]
  | cons g t ih =>
    simp only [within, flat, totalsProduct, gWZ_append, ih, Int.mul_add]
    omega

/-- **Two-level split of selection** (law of total covariance), for `k`
groups of equal size `m`, population size `n = k * m`.

  left side:  `n * sum(w z) - sum(w) * sum(z)`, which is `n^2 * Cov(w, z)`
              over the whole population;
  `k * within`: selection among individuals inside groups;
  `k * totalsProduct - sum(w) * sum(z)`: `k^2` times the covariance of the
              group totals, i.e. selection among groups.

Each term inside `within` has the same shape as the left side, so the same
theorem can be applied again to sub-groups: one layer is peeled per use. -/
theorem two_level_selection (m : Int) (gs : List (List Ind)) (h : allSize m gs) :
    gN (flat gs) * gWZ (flat gs) - gW (flat gs) * gZ (flat gs)
      = groups gs * within m gs
        + (groups gs * totalsProduct gs - gW (flat gs) * gZ (flat gs)) := by
  rw [gN_flat m gs h, within_eq, Int.mul_sub, Int.mul_assoc]
  omega

/-! ## 4. Saturating responses are Moebius maps -/

/-- The 2-by-2 minor of a Moebius map `x ↦ (a x + b) / (c x + d)`.
Michaelis-Menten (`a = Vmax, b = 0, c = 1, d = Km`), Holling's type II
response and the Beverton-Holt recruitment map are all of this form. -/
theorem moebius_minor (a b c d i j : Int) :
    (a * i + b) * (c * j + d) - (a * j + b) * (c * i + d) = (a * d - b * c) * (i - j) := by
  simp only [Int.mul_add, Int.add_mul, Int.mul_sub, Int.sub_mul, Int.sub_eq_add_neg,
    Int.neg_add, Int.neg_mul, Int.mul_neg, Int.neg_neg, Int.mul_assoc, Int.mul_comm,
    Int.mul_left_comm] <;> omega

/-- **Cross-ratio invariance.** For four inputs `x1..x4` and the four outputs
`y_i = (a x_i + b) / (c x_i + d)`, the cross-ratio
`(y1 - y3)(y2 - y4) / ((y1 - y4)(y2 - y3))` equals the cross-ratio of the
inputs. Stated with all denominators cleared: the differences of outputs are
written as the 2-by-2 minors above. No parameter (`Vmax`, `Km`, ...) appears
in the conclusion, and no unit does either. -/
theorem cross_ratio_invariant (a b c d x1 x2 x3 x4 : Int) :
    ((a * x1 + b) * (c * x3 + d) - (a * x3 + b) * (c * x1 + d))
        * ((a * x2 + b) * (c * x4 + d) - (a * x4 + b) * (c * x2 + d))
        * ((x1 - x4) * (x2 - x3))
      = ((a * x1 + b) * (c * x4 + d) - (a * x4 + b) * (c * x1 + d))
        * ((a * x2 + b) * (c * x3 + d) - (a * x3 + b) * (c * x2 + d))
        * ((x1 - x3) * (x2 - x4)) := by
  rw [moebius_minor a b c d x1 x3, moebius_minor a b c d x2 x4,
    moebius_minor a b c d x1 x4, moebius_minor a b c d x2 x3]
  simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]

/-- Composing two Moebius maps multiplies their matrices. So a Beverton-Holt
population iterated for `t` generations is again one Beverton-Holt step with
other parameters, and a chain of saturating steps saturates as one step. -/
theorem moebius_compose (a1 b1 c1 d1 a2 b2 c2 d2 x : Int) :
    a2 * (a1 * x + b1) + b2 * (c1 * x + d1) = (a2 * a1 + b2 * c1) * x + (a2 * b1 + b2 * d1)
    ∧ c2 * (a1 * x + b1) + d2 * (c1 * x + d1) = (c2 * a1 + d2 * c1) * x + (c2 * b1 + d2 * d1) := by
  constructor <;>
  (simp only [Int.mul_add, Int.add_mul, Int.mul_assoc, Int.mul_comm, Int.mul_left_comm] <;> omega)

/-- A control that must fail: the Hill response with exponent 2,
`s ↦ s^2 / (1 + s^2)`, is not a Moebius map. At inputs 0, 1, 2, 3 the outputs
are 0, 1/2, 4/5, 9/10; multiplied by 10 they are 0, 5, 8, 9 (the cross-ratio
does not change when all four values are scaled). Input cross-ratio is 4/3,
output cross-ratio is 32/27. -/
theorem hill2_breaks_cross_ratio :
    ((0 - 8) * (5 - 9) : Int) * ((0 - 3) * (1 - 2)) ≠ ((0 - 9) * (5 - 8)) * ((0 - 2) * (1 - 3)) := by
  decide

/-! ## 5. Hardy-Weinberg -/

/-- Genotype counts `a` (AA), `b` (Aa), `c` (aa) give allele counts
`P = 2a + b` and `Q = b + 2c`. After one round of random mating the genotype
proportions are `P*P : 2*P*Q : Q*Q`, and the allele ratio is unchanged. -/
theorem hardy_weinberg_alleles_kept (P Q : Int) :
    (2 * (P * P) + 2 * (P * Q)) * Q = (2 * (P * Q) + 2 * (Q * Q)) * P := by
  have e2 : ∀ x : Int, 2 * x = x + x := by intro x; omega
  simp only [e2, Int.mul_add, Int.add_mul, Int.mul_assoc, Int.mul_comm, Int.mul_left_comm] <;> omega

/-- After one round the proportions satisfy `het^2 = 4 * hom1 * hom2`. -/
theorem hardy_weinberg_after_one_round (P Q : Int) :
    (2 * (P * Q)) * (2 * (P * Q)) = 4 * ((P * P) * (Q * Q)) := by
  have e2 : ∀ x : Int, 2 * x = x + x := by intro x; omega
  have e4 : ∀ x : Int, 4 * x = x + x + x + x := by intro x; omega
  simp only [e2, e4, Int.mul_add, Int.add_mul, Int.mul_assoc, Int.mul_comm, Int.mul_left_comm] <;> omega

/-- And a population that already satisfies `b^2 = 4ac` does not move:
the next generation's proportions are the old counts times `4 * (a + b + c)`. -/
theorem hardy_weinberg_fixed (a b c : Int) (h : b * b = 4 * (a * c)) :
    (2 * a + b) * (2 * a + b) = 4 * (a * (a + b + c))
    ∧ 2 * ((2 * a + b) * (b + 2 * c)) = 4 * (b * (a + b + c))
    ∧ (b + 2 * c) * (b + 2 * c) = 4 * (c * (a + b + c)) := by
  have e2 : ∀ x : Int, 2 * x = x + x := by intro x; omega
  have e4 : ∀ x : Int, 4 * x = x + x + x + x := by intro x; omega
  simp only [e4] at h
  refine ⟨?_, ?_, ?_⟩ <;>
  (simp only [e2, e4, Int.mul_add, Int.add_mul, Int.mul_comm, Int.mul_left_comm] <;> omega)

/-! ## 6. The scaling comparison used in PREREG-001 does not depend on units -/

/-- The trait-table study compares two species `i`, `j` at a trial exponent
`p / q` by asking whether `B_i^q * M_j^p < B_j^q * M_i^p` (metabolic rate `B`,
body mass `M`, whole numbers in some unit). Changing the unit of `B` by a
factor `c` and the unit of `M` by a factor `k` never changes the answer.
So every count built from these comparisons is unit-free by construction. -/
theorem scaling_comparison_unit_free (c k p q Bi Bj Mi Mj : Nat) (hc : 0 < c) (hk : 0 < k) :
    (c * Bi) ^ q * (k * Mj) ^ p < (c * Bj) ^ q * (k * Mi) ^ p
      ↔ Bi ^ q * Mj ^ p < Bj ^ q * Mi ^ p := by
  have hpos : 0 < c ^ q * k ^ p := Nat.mul_pos (Nat.pow_pos hc) (Nat.pow_pos hk)
  rw [Nat.mul_pow, Nat.mul_pow, Nat.mul_pow, Nat.mul_pow,
    Nat.mul_mul_mul_comm (c ^ q) (Bi ^ q) (k ^ p) (Mj ^ p),
    Nat.mul_mul_mul_comm (c ^ q) (Bj ^ q) (k ^ p) (Mi ^ p)]
  constructor
  · intro h
    cases Nat.lt_or_ge (Bi ^ q * Mj ^ p) (Bj ^ q * Mi ^ p) with
    | inl hlt => exact hlt
    | inr hge => exact absurd h (Nat.not_lt.mpr (Nat.mul_le_mul_left _ hge))
  · intro h
    exact Nat.mul_lt_mul_of_pos_left h hpos

end Bi0
