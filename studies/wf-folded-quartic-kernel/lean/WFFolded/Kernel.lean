import WFFolded.Binomial

namespace WFFolded
open Ring
variable {R : Type} [Ring R] (x y s m q ε : R)

def K4 (x y : R) := twelve*skew x*(x-y)
def unfolded (x y : R) := v x*(x-y)

theorem folded : K4 (1-x) (1-y) = K4 x y := by
  unfold K4
  rw [flipSkew, ma, ma]
  apply congrArg (twelve * ·)
  poly

theorem oddUnfolded : unfolded (1-x) (1-y) = 0-unfolded x y := by
  unfold unfolded
  rw [flipV]
  poly

theorem leftCorner : K4 0 y = 0 := by unfold K4 skew v; rw [zm, zm, mz, zm]
theorem rightCorner : K4 1 y = 0 := by
  unfold K4 skew v
  rw [show (1:R)-1 = 0 by poly, mz, zm, mz, zm]

/-- First-moment reduction for an arbitrary normalized linear expectation. -/
theorem conditional (E : (R → R) → R)
    (constant : ∀ a, E (fun _ => a) = a)
    (scale : ∀ a f, E (fun z => a*f z) = a*E f)
    (sub : ∀ f g, E (fun z => f z-g z) = E f-E g) :
    E (K4 x) = K4 x (E (fun z => z)) := by
  unfold K4
  rw [scale, sub, constant]

theorem neutral : K4 x x = 0 := by unfold K4; rw [show x-x = 0 by poly, mz]

theorem selection : K4 x (x+s*v x) = twelve*(s*v x*v x*(two*x-1)) := by
  unfold K4 skew
  rw [ma]
  apply congrArg (twelve * ·)
  poly

theorem unfoldedSelection : unfolded x (x+s*v x) = 0-s*v x*v x := by
  unfold unfolded
  poly

theorem migration : K4 x ((1-m)*x+m*q) = twelve*(m*skew x*(x-q)) := by
  unfold K4
  rw [ma]
  apply congrArg (twelve * ·)
  poly

def mixture (ε a b : R) := (1-ε)*a+ε*b

theorem flipMixture : mixture ε (K4 x y) (K4 (1-x) (1-y)) = K4 x y := by
  rw [folded]; unfold mixture; poly

theorem flipBias : mixture ε (K4 x y) (K4 (1-x) (1-y))-K4 x y = 0 := by
  rw [flipMixture]; poly

theorem oddMixture : mixture ε (unfolded x y) (unfolded (1-x) (1-y)) =
    (1-two*ε)*unfolded x y := by
  rw [oddUnfolded]; unfold mixture; poly

theorem oddBias : mixture ε (unfolded x y) (unfolded (1-x) (1-y))-unfolded x y =
    0-two*ε*unfolded x y := by rw [oddMixture]; poly

variable (p F : R)
def AA (p F : R) := p*p+F*v p
def Aa (p F : R) := two*(1-F)*v p
def aaProb (p F : R) := (1-p)*(1-p)+F*v p
def dosage (p F : R) := two*AA p F+Aa p F

theorem totalProb : AA p F+Aa p F+aaProb p F = 1 := by unfold AA Aa aaProb v; poly
theorem dosageMean : dosage p F = two*p := by unfold dosage AA Aa v; poly
theorem dosageVariance : four*AA p F+Aa p F-dosage p F*dosage p F =
    two*(1+F)*v p := by rw [dosageMean]; unfold AA Aa v; poly
theorem homoExcess : AA p F-p*p = F*v p := by unfold AA; poly
theorem bothExcess : AA p F+aaProb p F-(p*p+(1-p)*(1-p)) = two*F*v p := by
  unfold AA aaProb; poly
theorem alleleMean (half : R) (unit : two*half = 1) : half*dosage p F = p := by
  rw [dosageMean, ← ma, mc half, unit, om]
theorem timeTwo (half : R) (unit : two*half = 1) :
    K4 x (half*dosage p F) = K4 x p := by rw [alleleMean p F half unit]
end WFFolded
