import Std
import Init.Grind.Ordered.Field

namespace SubThreeQuartersEffective1Plus1.LocalFactors

/-- Pintz I (1.22), with m the target and h the conductor of the product. -/
def parameter (a b m h : Nat) : Nat :=
  max (max ((a / a.gcd b)^2) ((b / a.gcd b)^2))
    (max (a / a.gcd m) (max (b / b.gcd m) h))

theorem inverse_pair_parameter {d m : Nat} (hd : 0 < d) (hm : d ∣ m) :
    parameter d d m 1 = 1 := by
  simp [parameter, Nat.gcd_eq_left hm, Nat.div_self hd]

/-- The primitive Gauss multipliers have product of absolute value d.
At d ∣ n the final Ramanujan sum is φ. The ordinary factor is d/φ. -/
theorem normalized_full_factor {d phi : Rat} (hd : 0 < d) (hp : 0 < phi) :
    (d*phi/(phi*phi))/(d/phi) = 1 := by
  have hn : phi ≠ 0 := by grind only
  have dn : d ≠ 0 := by grind only
  have h₁ := Rat.mul_inv_cancel phi hn
  have h₂ := Rat.mul_inv_cancel d dn
  simp only [Rat.div_def, Rat.inv_mul_rev, Rat.inv_inv]
  grind only

theorem cube_survives {p d q : Nat} (cube : p^3 ∣ d) (padded : d ∣ q) : p^3 ∣ q :=
  Nat.dvd_trans cube padded

private def powersOfTwo := (List.range 18).map fun j => 2^j % 27

/-- The exponent model for χ(2^j)=exp(2πij/18) covers every unit of Z/27.
The residues 1 and 10 coincide modulo 9 and receive different phases. -/
theorem primitive_27_witness :
    powersOfTwo.Nodup ∧ powersOfTwo.length = 18 ∧
    ((List.range 27).filter fun x => x.gcd 27 == 1).all (fun x => powersOfTwo.contains x) ∧
    2^6 % 27 = (10 : Nat) ∧ 10 % 9 = (1 : Nat) ∧ 2^9 % 27 = (26 : Nat) ∧
    (List.range 18).all (fun j => (2^j+2^((j+9)%18)) % 27 == 0) ∧
    parameter 27 27 54 1 = 1 ∧ ((27*18/18^2)/(3/2) : Rat) = 1 ∧ (1/18 : Rat) < 1 := by
  decide +kernel

/-- D=225 and the entire prime interval [3,6] illustrate the padding collision. -/
theorem padding_collision :
    3^2 ∣ (225 : Nat) ∧ 5^2 ∣ (225 : Nat) ∧
    3^3 ∣ (225*3 : Nat) ∧ 5^3 ∣ (225*5 : Nat) := by decide +kernel

/-- The marginal sums over both signs vanish on the attenuated target. -/
theorem joint_counts {pp pn np nn : Rat}
    (hx : pp+pn-np-nn=0) (hy : pp-pn+np-nn=0) :
    let mass := pp+pn+np+nn
    let corr := pp-pn-np+nn
    4*pp=mass+corr ∧ 4*pn=mass-corr ∧ 4*np=mass-corr ∧ 4*nn=mass+corr := by
  dsimp; grind only

/-- Conditional weight of a fixed first sign, with zero one-slot means. -/
def signedKernel (s a b k : Rat) :=
  (1-s*a)*((1+s*k)*(1-b)+(1-s*k)*(1+b))/4

theorem completed_kernel (s a b k : Rat) :
    signedKernel s a b k = (1-s*a)*(1-s*k*b)/2 := by
  unfold signedKernel; grind only

theorem exceptional_term_signs (pole zeroAmplitude : Rat) :
    (pole-(-zeroAmplitude))/2 = (pole+zeroAmplitude)/2 ∧
    (pole+(-zeroAmplitude))/2 = (pole-zeroAmplitude)/2 := by grind only

/-- The gap of one real slot bounds the selected density at opposite correlation. -/
theorem sparse_height {a b gap : Rat} (nonneg : 0 ≤ gap) (left : gap ≤ 1-a)
    (right : 0 ≤ b) : gap/2 ≤ signedKernel 1 a b (-1) := by
  have h := Rat.mul_nonneg (a := 1-a) (b := b) (by grind only) right
  rw [completed_kernel]; grind only

/-- A small error in each prime sum preserves the sign and scale of both projections. -/
theorem projected_mass_bounds {principal twist pole amp err : Rat}
    (p₁ : pole-err ≤ principal) (p₂ : principal ≤ pole+err)
    (s₁ : -amp-err ≤ twist) (s₂ : twist ≤ -amp+err) :
    (pole-amp)/2-err ≤ (principal+twist)/2 ∧ (principal+twist)/2 ≤ (pole-amp)/2+err ∧
    (pole+amp)/2-err ≤ (principal-twist)/2 ∧ (principal-twist)/2 ≤ (pole+amp)/2+err := by
  grind only

theorem zero_gap_kernels (k : Rat) :
    signedKernel (-1) 1 1 k = 1+k ∧ signedKernel 1 1 1 k = 0 := by
  simp only [completed_kernel]; grind only

theorem wrong_kernel_witness :
    signedKernel (-1) (3/4) (3/4) (-1) = 7/32 ∧
    ((1-(-1)*(3/4))/2 : Rat) = 7/8 ∧ (7/32 : Rat) ≠ 7/8 ∧
    signedKernel 1 (3/4) (3/4) 1 = 1/32 := by decide +kernel

end SubThreeQuartersEffective1Plus1.LocalFactors
