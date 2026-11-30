import Std

namespace SubThird.Budgets
open Std Lean.Grind

def gap (θ : Rat) := θ-1/3
def small (θ : Rat) := 4*gap θ/3
def rounds (θ : Rat) := (4*(θ+small θ)/gap θ).ceil.toNat
def lifts (θ : Rat) := 2+((1-θ)/small θ).ceil.toNat
def finalLoss (θ : Rat) : Nat := 2*(4*rounds θ+2)*6^(lifts θ-1)
def general (θ : Rat) : Rat := small θ/(10*(finalLoss θ:Rat))
def near (θ : Rat) : Rat := (θ-243/500)/((1/2-243/500)*8100)
def saving (θ : Rat) : Rat := if 1/2≤θ then 1/8100 else max (general θ) (near θ)

theorem positive {θ : Rat} (lower : 1/3<θ) : 0<saving θ := by
  have a : 0<small θ := by unfold small gap; grind only
  have v : 0<finalLoss θ := by
    unfold finalLoss
    exact Nat.mul_pos (Nat.mul_pos (by decide) (by omega)) (Nat.pow_pos (by decide))
  have d : 0<10*(finalLoss θ:Rat) := Rat.mul_pos (by decide) (Rat.natCast_pos.mpr v)
  have pos := Rat.mul_pos a (Rat.inv_pos.mpr d)
  have good : 0<general θ := by simpa only [general,Rat.div_def] using pos
  unfold saving
  split
  · decide +kernel
  · have hm : general θ≤max (general θ) (near θ) := by
      change general θ ≤ (if general θ ≤ near θ then near θ else general θ)
      split <;> grind only
    grind only

structure Loss where
  density : Nat
  common : Nat
  products : Nat
  deriving DecidableEq, Repr

def step (s : Loss) (r : Nat) : Loss :=
  ⟨(4*r+2)*s.density, s.common+2*s.density, s.products+4*r*s.density⟩

def initial : Loss := ⟨2,0,0⟩

/-- The extra two powers are paid per lift, independently of its number of refinements. -/
theorem marginal (s : Loss) (r : Nat) :
    (step s (r+1)).density=(step s r).density+4*s.density ∧
    (step s (r+1)).common=(step s r).common := by simp [step,Nat.mul_add,Nat.add_mul,Nat.add_comm,Nat.add_left_comm]

def localOK (strict : Bool) (θ u η : Rat) (i : Nat) (s : Loss) (r : Nat) : Bool := Id.run do
  let L := θ+((i:Rat)-1)*u
  let v : Rat := s.density
  let k : Rat := r
  let slack := k*L-u-(4*k^2+17*k-12)*v*η
  return decide (8*k*v*η<u ∧ (8*k+5)*v*η<L) &&
    (if strict then decide (0<slack) else decide (0≤slack))

def dispatch (strict : Bool) (θ lo hi η : Rat) (i : Nat) (s : Loss) : List Nat → Bool
  | [] =>
    let C : Rat := s.products
    let G : Rat := s.common
    let ρ : Rat := 107/1000
    decide ((i:Rat)*lo-(1-θ)>C*η ∧ (G+C)*η<ρ ∧ ρ+(3*G+4*C+1)*η<θ)
  | r::rs => localOK strict θ lo η i s r && localOK strict θ hi η i s r &&
      dispatch strict θ lo hi η (i+1) (step s r) rs

def nearChecks (strict : Bool) (θ : Rat) : Bool :=
  let η := near θ
  let a : Rat := 19/100
  let b : Rat := 81/200
  let ρ : Rat := 107/1000
  decide (200*η<b-(1+θ)/4 ∧ 200*η<(3*θ-1-2*a)/4 ∧
    max a ρ+44*η<θ ∧ 60*η<ρ ∧ ρ+242*η<θ ∧ 4*ρ+η<θ) &&
  dispatch strict θ a (24/100) η 0 initial [1,1,1] &&
  dispatch strict θ (24/100) (28/100) η 0 initial [2,1,1] &&
  dispatch strict θ (28/100) b η 0 initial [5,1]

theorem endpoint_checks : nearChecks true (1/2) ∧ nearChecks false (243/500) := by decide +kernel

theorem endpoint_losses :
    [1,1,1].foldl step initial=⟨432,172,344⟩ ∧
    [2,1,1].foldl step initial=⟨720,284,576⟩ ∧
    [5,1].foldl step initial=⟨264,92,216⟩ := by decide +kernel

theorem affine_slack {x y t : Rat} (hx : 0≤x) (hy : 0<y) (ht : 0<t) (ht' : t≤1) :
    0<(1-t)*x+t*y := by
  have left := Rat.mul_nonneg (show 0≤1-t by grind only) hx
  have right := Rat.mul_pos ht hy
  grind only

theorem general_geometry {θ : Rat} (l : 1/3<θ) (h : θ≤1/2) :
    let g := gap θ
    let a := small θ
    let b := θ-g/4
    0<a ∧ 2*a<b ∧ 3*b>1 ∧ b-(1+θ)/4=g/2 ∧
      (3*θ-1-2*a)/4=g/12 ∧ a≤4*θ/9 := by
  unfold small gap; grind only

theorem benchmarks :
    rounds (7/20)=90 ∧ lifts (7/20)=32 ∧
    saving (7/20)=1/(325800*(6:Rat)^31) ∧
    saving (3/8)=1/799314473779200 ∧ saving (2/5)=1/46105459200 ∧
    saving (9/20)=7/601862400 ∧ saving (49/100)=1/28350 ∧
    saving (1/2)=1/8100 := by decide +kernel

theorem comparisons :
    (480*(10:Rat)^152)*saving (7/20)>1 ∧
    51516000000000000096*saving (1/2)>10^14 := by decide +kernel

theorem sub_bessel {θ : Rat} (lo : 1/2≤θ) (hi : θ<1/2+1/8100) :
    0<1/2+saving θ-θ ∧ 1-saving θ=3/2-θ-(1/2+saving θ-θ) := by
  simp only [saving,lo,ite_true]; grind only

/-- Excess of the absolute near-collision test over h^(2p), in powers of X. -/
def fareyExcess (θ μ p : Rat) := 2*p*μ-1-(2*p-2)*θ
def doubleExcess (θ p : Rat) := p-1-(2*p-3/2)*θ

theorem moment_barrier {θ p : Rat} (hp : 2≤p) (ht : θ≤1/3) :
    0<fareyExcess θ (1/2) p ∧ fareyExcess θ (1/2) p<fareyExcess θ (2/3) p ∧
    0<doubleExcess θ p := by
  have mono := Rat.mul_le_mul_of_nonneg_left ht (show 0≤2*p-2 by grind only)
  have mono' := Rat.mul_le_mul_of_nonneg_left ht (show 0≤2*p-3/2 by grind only)
  unfold fareyExcess doubleExcess; grind only

/-- Small power margin in the reciprocal derivative test, for orders 3 to 9. -/
theorem derivative_slack {θ μ n b z k : Rat}
    (lo : 1/4≤θ) (_hi : θ≤1/3) (strip : θ-1/10000000≤μ ∧ μ≤θ+1/10000000)
    (len : μ-θ/2≤n) (scale : b≤μ) (choice : -1/100-b<z)
    (order : 3≤k ∧ k≤9) :
    1/50<z+k*(n-1/100000) := by
  have mult := Rat.mul_le_mul_of_nonneg_right order.1
    (show 0≤n-1/100000 by grind only)
  grind only

end SubThird.Budgets
