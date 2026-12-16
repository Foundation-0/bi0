import WFFolded.Base

namespace WFFolded

/-- Coefficients in ascending order, padded through degree four. -/
structure P4 (R : Type) where
  a : R
  b : R
  c : R
  d : R
  e : R

variable {R : Type} [Ring R]

def eval (f : P4 R) (x : R) := f.a+x*(f.b+x*(f.c+x*(f.d+x*f.e)))

def D (f : P4 R) : P4 R := ⟨f.b,two*f.c,three*f.d,four*f.e,0⟩

/-- Half the second derivative, with the integer factors cancelled. -/
def halfD2 (f : P4 R) : P4 R := ⟨f.c,three*f.d,six*f.e,0,0⟩

def L (f : P4 R) : P4 R :=
  let g := halfD2 f
  ⟨0,g.a,g.b-g.a,g.c-g.b,0-g.c⟩

theorem secondDerivative (f : P4 R) (x : R) :
    two*eval (halfD2 f) x = eval (D (D f)) x := by
  unfold eval halfD2 D
  poly

theorem generator (f : P4 R) (x : R) :
    eval (L f) x = v x*eval (halfD2 f) x := by
  unfold eval L halfD2 v
  poly

theorem diffusion (f : P4 R) (x : R) :
    two*eval (L f) x = v x*eval (D (D f)) x := by
  rw [generator, ← secondDerivative, ml]

/-- Unreduced exact fractions with strictly positive denominators. -/
structure Q where
  num : Int
  den : Nat
  pos : den > 0

instance : OfNat Q n := ⟨⟨Int.ofNat n,1,Nat.zero_lt_succ _⟩⟩
instance : Neg Q := ⟨fun x => ⟨-x.num,x.den,x.pos⟩⟩
instance : Mul Q := ⟨fun x y => ⟨x.num*y.num,x.den*y.den,Nat.mul_pos x.pos y.pos⟩⟩
instance : Sub Q := ⟨fun x y =>
  ⟨x.num*y.den-y.num*x.den,x.den*y.den,Nat.mul_pos x.pos y.pos⟩⟩

def same (x y : Q) := x.num*y.den = y.num*x.den
def samePoly (x y : P4 Q) :=
  same x.a y.a ∧ same x.b y.b ∧ same x.c y.c ∧ same x.d y.d ∧ same x.e y.e

def derivQ (f : P4 Q) : P4 Q := ⟨f.b,2*f.c,3*f.d,4*f.e,0⟩
def scaleQ (k : Q) (f : P4 Q) : P4 Q :=
  ⟨k*f.a,k*f.b,k*f.c,k*f.d,k*f.e⟩
def diffusionQ (f : P4 Q) : P4 Q :=
  let g := scaleQ (⟨1,2,Nat.zero_lt_succ _⟩) (derivQ (derivQ f))
  ⟨0,g.a,g.b-g.a,g.c-g.b,-g.c⟩

def g1 : P4 Q := ⟨0,1,0,0,0⟩
def g2 : P4 Q := ⟨0,-1,1,0,0⟩
def g3 : P4 Q := ⟨0,⟨1,2,Nat.zero_lt_succ _⟩,-⟨3,2,Nat.zero_lt_succ _⟩,1,0⟩
def g4 : P4 Q := ⟨0,-⟨1,5,Nat.zero_lt_succ _⟩,⟨6,5,Nat.zero_lt_succ _⟩,-2,1⟩

theorem monic : g1.b = 1 ∧ g2.c = 1 ∧ g3.d = 1 ∧ g4.e = 1 :=
  ⟨rfl,rfl,rfl,rfl⟩
theorem eigen1 : samePoly (diffusionQ g1) (scaleQ 0 g1) :=
  ⟨rfl,rfl,rfl,rfl,rfl⟩
theorem eigen2 : samePoly (diffusionQ g2) (scaleQ (-1) g2) :=
  ⟨rfl,rfl,rfl,rfl,rfl⟩
theorem eigen3 : samePoly (diffusionQ g3) (scaleQ (-3) g3) :=
  ⟨rfl,rfl,rfl,rfl,rfl⟩
theorem eigen4 : samePoly (diffusionQ g4) (scaleQ (-6) g4) :=
  ⟨rfl,rfl,rfl,rfl,rfl⟩

end WFFolded
