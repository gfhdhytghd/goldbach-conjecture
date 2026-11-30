import Sub120AlmostAllShort1Plus1.Certificates
import Sub120AlmostAllShort1Plus1.Wheel.Finite

namespace Sub120AlmostAllShort1Plus1.Certificates

/-- One conservative lower bound for the reported count exponent in each
large-value test.  The input m is an upper bound on the grouped length. -/
def blocked (m g target : Rat) : Bool :=
  let x : Rat := 17/18
  let base := x+4*g-2*m
  let slope := 8*g-2*m
  decide (target≤2*g ∨
    (target≤x+2*g-m ∧ target≤x+6*g-2*m ∧
     target≤max (4*g-(2/5)*m) (x+4*g-(8/5)*m) ∧
     target≤max base (x+slope) ∧
     (target≤2*base ∨ (0≤slope ∧ target≤x+slope)) ∧
     (3*m<2*x ∨ target≤max (x/2-m+4*g) (max (x-2*m+4*g) (x-(8/5)*m+4*g)))))

def blockedCell (lo hi s b : Rat) : Bool :=
  let target := 2*(s+b)
  decide (0<s ∧ s≤b ∧ b≤2*s ∧ b≤1-hi ∧ s≤lo) &&
    blocked hi s target && blocked (1-lo) b target &&
    blocked (2*hi) (2*s) target && blocked (2*(1-lo)) (2*b) target

theorem full_binary_cover :
    blockedCell (1/3) (3/8) (1/10) (1/6) = true ∧
    blockedCell (3/8) (5/12) (13/120) (17/120) = true ∧
    blockedCell (5/12) (1/2) (7/60) (7/60) = true := by decide +kernel

theorem degree_at_least_three {i j s b : Rat}
    (deg : 3≤i+j) (nn : 0≤s) (ij : 0≤j) (order : s≤b ∧ b≤2*s) :
    2*(s+b)≤2*(i*s+j*b) := by
  have h := Rat.mul_le_mul_of_nonneg_right deg nn
  have h' := Rat.mul_le_mul_of_nonneg_left order.1 ij
  grind only

theorem parameters_all {k base slope x target : Rat} (h : 2≤k) (p : 0<target)
    (lim : target≤2*base ∨ (0≤slope ∧ target≤x+slope)) :
    target≤max (k*base) (x+k*slope) := by
  rcases lim with b|⟨s,u⟩
  · have a := Rat.mul_le_mul_of_nonneg_right h (show 0≤base by grind)
    grind
  · have a := Rat.mul_le_mul_of_nonneg_right (show 1≤k by grind) s
    grind

open Wheel

/-- Finite parity identity. even=true corresponds to an even number of
prime factors counted with multiplicity; the analytic estimate is needed
only for the signed sum of the divisor part. -/
theorem parity_identity (xs : List Nat) (even : Nat → Bool) (g recov : Nat → Rat) :
    sumOn xs (fun n => g n+recov n) =
      2*sumOn xs (fun n => if even n then g n+recov n else 0) -
      sumOn xs (fun n => if even n then g n else -g n) -
      sumOn xs (fun n => if even n then recov n else 0) +
      sumOn xs (fun n => if even n then 0 else recov n) := by
  induction xs with
  | nil => simp; grind only
  | cons n xs ih => cases e : even n <;> simp only [scons,e,Bool.false_eq_true,ite_false,ite_true] <;> grind only

theorem signed_mass_bound {total evenMass parityError evenRecovery oddRecovery E O err : Rat}
    (decomp : total=2*evenMass-parityError-evenRecovery+oddRecovery)
    (box : evenMass≤ -E) (error : -err≤parityError)
    (nonneg : 0≤evenRecovery) (odd : oddRecovery≤O) :
    total≤O-2*E+err := by grind

end Sub120AlmostAllShort1Plus1.Certificates
