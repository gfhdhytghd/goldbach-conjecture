import Std

namespace SubSqrt.Exponents
open Std Lean.Grind

def index (θ : Rat) : Nat := max 16 (max (24/θ).ceil.toNat (8/(θ-1/3)).ceil.toNat)
def small (k : Nat) : Rat := 1/(k:Rat)
def saving (k : Nat) : Rat := small k/(10:Rat)^(19*k+32)

private theorem ceil_bound {x : Rat} {n : Nat} (h : x.ceil.toNat≤n) : x≤(n:Rat) := by
  have hi : x.ceil≤(n:Int) := by omega
  simpa only [Rat.intCast_natCast] using Rat.ceil_le_iff.mp hi

private theorem turn_bound {a t z : Rat} (ht : 0<t) (hz : 0<z) (h : a/t≤z) :
    a*(1/z)≤t := by
  have m := Rat.mul_le_mul_of_nonneg_right h (Rat.le_of_lt ht)
  have h' : a≤z*t := by grind only
  have m' := Rat.mul_le_mul_of_nonneg_right h' (Rat.le_of_lt (Rat.inv_pos.mpr hz))
  grind only

theorem polytope {θ : Rat} (hθ : 1/3<θ) :
    let k := index θ
    let s := small k
    16≤k ∧ 0<s ∧ 24*s≤θ ∧ 1/3+8*s≤θ := by
  dsimp only
  have h1 : 16≤index θ := by unfold index; omega
  have h2 : (24/θ).ceil.toNat≤index θ := by unfold index; omega
  have h3 : (8/(θ-1/3)).ceil.toNat≤index θ := by unfold index; omega
  have hk := Rat.natCast_pos.mpr (show 0<index θ by omega)
  have h4 := turn_bound (show 0<θ by grind only) hk (ceil_bound h2)
  have h5 := turn_bound (show 0<θ-1/3 by grind only) hk (ceil_bound h3)
  have hs := Rat.inv_pos.mpr hk
  unfold small
  exact ⟨h1,by grind only,h4,by grind only⟩

theorem analytic_margins {θ s : Rat} (hs : 0<s) (h1 : 24*s≤θ) (h2 : 1/3+8*s≤θ) :
    2*s<θ-s ∧ 1/4+s<θ-s ∧ 1+s<3*(θ-s) ∧
    3*θ-1-2*s≥22*s ∧ (3*θ-1)/4-s≥5*s ∧
    20*s+s<θ ∧ 10*s<θ := by grind only

theorem iteration_margin {k r m : Nat} (first : r≤2*k+4) (others : m≤k) :
    2+(2*r+7)+15*m≤19*k+17 := by omega

theorem budget {k : Nat} (hk : 0<k) :
    0<saving k ∧ 1000000*(10:Rat)^(19*k+17)*saving k < small k/1000 := by
  have hs : 0<small k := by
    have := Rat.inv_pos.mpr (Rat.natCast_pos.mpr hk)
    unfold small; grind only
  have hpow := Rat.pow_pos (a:=(10:Rat)) (n:=19*k+17) (by decide)
  have id : (10:Rat)^(19*k+32)=(10:Rat)^(19*k+17)*1000000000000000 := by
    rw [show 19*k+32=19*k+17+15 by omega, Semiring.pow_add]
    rfl
  unfold saving
  rw [id]
  have pos := Rat.mul_pos hpow (show (0:Rat)<1000000000000000 by decide)
  have pos' := Rat.mul_pos hs (Rat.inv_pos.mpr pos)
  have cancel : ((10:Rat)^(19*k+17)*1000000000000000)*
      (small k/((10:Rat)^(19*k+17)*1000000000000000))=small k := by grind only
  constructor <;> grind only

theorem benchmarks :
    index (7/20)=480 ∧ index (3/8)=192 ∧ index (2/5)=120 ∧
    index (9/20)=69 ∧ index (1/2)=48 := by decide +kernel

theorem sub_bessel {θ c : Rat} (h : θ<1/2+c) :
    0 < c+1/2-θ ∧ 1-c=3/2-θ-(c+1/2-θ) := by grind only

def smallLiftCost : Nat := 60*(150*100^2)*(150*100)^2
def largeLiftCost : Nat := 60*(150*100^4)*(150*100)
def star : Rat := 1/(48*(53*(smallLiftCost:Rat)+2))

/-- At the last of n+1 refinements the previous parameter has exponent
300·100^n. Its row error, selection cost and denominator fit the next lift. -/
theorem fast_refinement_budget (n : Nat) :
    let active := 300*100^n
    let next := 150*100^(n+1)
    48*active≤next ∧ 52*active<2*next ∧ 41*active<next ∧
    6*active+2≤next ∧ 126<next := by
  have pos : 0 < 100^n := Nat.pow_pos (by decide)
  dsimp only
  rw [Nat.pow_succ]
  omega

def certified (θ : Rat) := if 1/2≤θ ∧ θ≤51/100 then star else saving (index θ)

theorem positive {θ : Rat} (start : 1/3<θ) : 0<certified θ := by
  unfold certified
  split
  · decide +kernel
  · have hk := (polytope start).1
    exact (budget (by omega : 0<index θ)).1

theorem sharp_benchmarks :
    certified (7/20)=1/(480*(10:Rat)^9152) ∧ certified (3/8)=1/(192*(10:Rat)^3680) ∧
    certified (2/5)=1/(120*(10:Rat)^2312) ∧ certified (9/20)=1/(69*(10:Rat)^1343) ∧
    certified (1/2)=star := by decide +kernel

theorem near_half_geometry {θ : Rat} (lo : 1/2≤θ) (hi : θ≤51/100) :
    2*(19/100:Rat)<39/100 ∧ 1<3*(39/100:Rat) ∧
    39/100-(1+θ)/4>1/100 ∧ (3*θ-1-38/100)/4≥3/100 ∧
    3*(19/100)-(1-θ)≥7/100 ∧ 2*(26/100)-(1-θ)≥2/100 := by grind only

theorem lift_rounds {θ b : Rat} (lo : 1/2≤θ) (_ha : 19/100≤b) (hb : b≤39/100) :
    (b≤26/100 → 100*b<198*(θ-b) ∧ 100*b<99*θ ∧ 100*b<99*(θ+b)) ∧
    (26/100<b → 100*b<396*(θ-b) ∧ 100*b<99*θ) := by grind only

theorem short_budget :
    let u := (smallLiftCost:Rat)*star
    let v := (largeLiftCost:Rat)*star
    smallLiftCost=20250000000000000 ∧ largeLiftCost=13500000000000000 ∧
    star=1/51516000000000000096 ∧
    100*u<19/100 ∧ 100*v<11/100 ∧ 12*u<7/100 ∧ 12*v<2/100 ∧
    53*u+2*star=1/48 ∧ 53*v+star<1/48 ∧
    32*u<1/48 ∧ 32*v<1/48 ∧ 5*u<1/480 ∧ 5*v<1/480 := by decide +kernel

theorem supercritical {θ : Rat} (lo : 1/2≤θ) (hi : θ<1/2+star) :
    certified θ=star ∧ 0<star+1/2-θ ∧ 1-certified θ=3/2-θ-(star+1/2-θ) := by
  have h : star<1/100 := by decide +kernel
  have bounds : 1/2≤θ ∧ θ≤51/100 := ⟨lo,by grind only⟩
  have value : certified θ=star := by simp [certified, bounds]
  exact ⟨value,(sub_bessel hi).1,by rw [value]; exact (sub_bessel hi).2⟩

theorem above_half_benchmark :
    certified (1/2+star/2)=star ∧ star+1/2-(1/2+star/2)=star/2 ∧ 0<star/2 := by decide +kernel

end SubSqrt.Exponents
