import AquilaAdditiveEnergyLiLiu1Plus1.Trace

namespace Aquila.Spectrum
open Std Lean.Grind Finite

/-- All entries are in billionths of S. mu uses upper endpoints, arithmetic
diagonals use lower endpoints and off-diagonals use absolute upper endpoints. -/
structure Gram3 where
  mu1 : Rat
  mu2 : Rat
  mu3 : Rat
  tau : Rat
  b : Rat
  m1 : Rat
  m2 : Rat
  m3 : Rat
  c12 : Rat
  c13 : Rat
  c23 : Rat
  z : Rat

def Gram3.penalty (g : Gram3) := (g.z-g.tau)/(g.z-g.tau+g.b)

def gramBox : Target → Gram3
  | .first => ⟨64081352, 7532823, 2724352, 1391747, 5447000, 59752237, 7442306, 2485836, 201560, 1041029, 534754, 19248172⟩
  | .composite => ⟨62106418, 7299145, 2639793, 1348543, 5654035, 62170252, 7477357, 2585761, 438902, 749255, 308267, 17175661⟩
  | .dyadic => ⟨61577044, 7236507, 2617127, 1336962, 5883776, 71376021, 7698750, 2287590, 916985, 773513, 152214, 13999481⟩
  | .doublePrime => ⟨61418860, 7217790, 2610354, 1333502, 5543665, 57584636, 7489864, 2540026, 496190, 1262026, 254676, 18953443⟩

theorem gershgorin_cuts (t : Target) :
    let g := gramBox t
    let s := g.penalty
    0<g.z-g.tau ∧ 0≤s ∧
    s*(g.c12+g.c13) ≤ g.z-g.mu1+s*g.m1 ∧
    s*(g.c12+g.c23) ≤ g.z-g.mu2+s*g.m2 ∧
    s*(g.c13+g.c23) ≤ g.z-g.mu3+s*g.m3 := by
  cases t <;> decide +kernel

theorem verified_head (t : Target) (x y z u v w a b c : Rat)
    (d1 : (gramBox t).z-(gramBox t).mu1+(gramBox t).penalty*(gramBox t).m1 ≤ a)
    (d2 : (gramBox t).z-(gramBox t).mu2+(gramBox t).penalty*(gramBox t).m2 ≤ b)
    (d3 : (gramBox t).z-(gramBox t).mu3+(gramBox t).penalty*(gramBox t).m3 ≤ c)
    (h12 : -(gramBox t).c12≤u ∧ u≤(gramBox t).c12)
    (h13 : -(gramBox t).c13≤v ∧ v≤(gramBox t).c13)
    (h23 : -(gramBox t).c23≤w ∧ w≤(gramBox t).c23) :
    0 ≤ a*x^2+b*y^2+c*z^2+2*(gramBox t).penalty*(u*x*y+v*x*z+w*y*z) := by
  obtain ⟨_,s,h1,h2,h3⟩ := gershgorin_cuts t
  exact Matrix.dominance3 _ _ _ _ _ _ _ _ _ _
    (Rat.le_trans h1 d1) (Rat.le_trans h2 d2) (Rat.le_trans h3 d3) s h12 h13 h23
end Aquila.Spectrum
