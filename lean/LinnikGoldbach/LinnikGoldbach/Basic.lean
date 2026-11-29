import Std

namespace LinnikGoldbach

/-- Coefficient with the supplied values of the two analytic constants. -/
def coefficient (C₁ C₂R₀ θ logTwo : Rat) :=
  ((C₁ - 2) * C₂R₀ + (1 - θ) * logTwo) / 2

def variance (k : Nat) (A B b : Rat) := A + B * b ^ (2*k - 2)

def upperB (C₁ θ : Rat) := coefficient C₁ 1.279 θ 0.694
def oldUnconditional (k : Nat) (A : Rat) := variance k A (upperB 7.8342 (4/9)) 0.7894009
def oldGRH (k : Nat) (A : Rat) := variance k A (upperB 7.8342 (1/2)) 0.7163436

def sixVariance := variance 3 0.013598 (upperB 6.7814 (1/2)) 0.7163436

end LinnikGoldbach
