import SiegelZeroGoldbach1Plus1.SignedSeries
import SiegelZeroGoldbach1Plus1.PrimePowerStripping

namespace SiegelZeroGoldbach1Plus1
open Std Lean.Grind
attribute [local instance] Semiring.natCast

private theorem exp_beats_cube (j : Nat) : 12*(2*(j+64)+2)^3 ≤ 2^(j+64) := by
  induction j with
  | zero => decide
  | succ j ih =>
    have growth : 12*(2*(j+1+64)+2)^3 ≤ 2*(12*(2*(j+64)+2)^3) := by
      have scale : 4*(2*(j+1+64)+2) ≤ 5*(2*(j+64)+2) := by omega
      have cubes := Nat.pow_le_pow_left scale 3
      rw [Nat.mul_pow, Nat.mul_pow] at cubes
      omega
    calc
      _ ≤ _ := growth
      _ ≤ 2 * 2^(j+64) := Nat.mul_le_mul_left 2 ih
      _ = 2^(j+64)*2 := Nat.mul_comm ..
      _ = 2^((j+64)+1) := (Nat.pow_succ ..).symm
      _ = _ := by congr 1

private theorem sqrt_log_budget {n : Nat} (hn : 2^128 ≤ n) :
    12*(n.log2+1)^3 ≤ n.sqrt := by
  have nz : n ≠ 0 := by omega
  have big := (Nat.le_log2 nz).mpr hn
  let j := n.log2 / 2
  have half : 64 ≤ j := by dsimp [j]; omega
  have poly := exp_beats_cube (j-64)
  rw [Nat.sub_add_cancel half] at poly
  have logle : n.log2+1 ≤ 2*j+2 := by dsimp [j]; omega
  have powle : 2^(j+j) ≤ n := (Nat.le_log2 nz).mp (by dsimp [j]; omega)
  have rt : 2^j ≤ n.sqrt := by
    apply Classical.byContradiction
    intro no
    have h := Nat.mul_self_le_mul_self (show n.sqrt+1 ≤ 2^j by omega)
    rw [Nat.pow_add] at powle
    exact (Nat.not_lt_of_ge (Nat.le_trans h powle)) (Nat.lt_succ_sqrt n)
  exact Nat.le_trans (Nat.mul_le_mul_left 12 (Nat.pow_le_pow_left logle 3)) (Nat.le_trans poly rt)

/-- The factor 6 pays for the error from both endpoints, including their possible overlap. -/
theorem stripping_budget {n : Nat} (hn : 2^128 ≤ n) :
    6 * (2*(n.sqrt+n.log2*n.sqrt)) * ((n.log2+1)^2) ≤ n := by
  have h := Nat.mul_le_mul_left n.sqrt (sqrt_log_budget hn)
  have eq : 6*(2*(n.sqrt+n.log2*n.sqrt))*((n.log2+1)^2) =
      n.sqrt*(12*(n.log2+1)^3) := by grind
  exact eq ▸ Nat.le_trans h (Nat.sqrt_le _)

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

theorem mangoldt_power_mass (w : PrimeLogWeight R) {n : Nat} (hn : 2^128 ≤ n) :
    6 * powerMass n (vonMangoldt w.logWeight) ≤ (n:R) := by
  let k : R := ((n.log2+1 : Nat) : R)
  have kp : 0 ≤ k := by dsimp [k]; grind
  have cube : n < (n.sqrt+1)^3 := by
    have h := Nat.lt_succ_sqrt n
    have le := Nat.pow_le_pow_right (by omega : 0 < n.sqrt+1) (by decide : 2 ≤ 3)
    simpa [Nat.pow_succ] using Nat.lt_of_lt_of_le (show n < (n.sqrt+1)^2 by simpa [Nat.pow_succ] using h) le
  have cap (i : Nat) (hi : i ≤ n) : vonMangoldt w.logWeight i * vonMangoldt w.logWeight (n-i) ≤ k^2 := by
    have a := mangoldt_bounds w hi
    have b := mangoldt_bounds w (Nat.sub_le n i)
    have x := OrderedRing.mul_le_mul_of_nonneg_right a.2 b.1
    have y := OrderedRing.mul_le_mul_of_nonneg_left b.2 kp
    grind
  have square : (0:R) ≤ k^2 := by
    have := OrderedRing.mul_nonneg kp kp
    grind only
  have pp := powerMass_le_explicit (by omega : 0 < n) cube square cap
  have cost := OrderedRing.natCast_le_natCast_of_le (R := R) _ _ (stripping_budget hn)
  simp only [Semiring.natCast_mul, Semiring.natCast_pow] at cost
  dsimp [k] at pp
  grind

theorem positive_prime_convolution (n : Nat) (f : Nat → R)
    (positive : 0 < primeConvolution n f) : Goldbach n := by
  classical
  apply Classical.byContradiction
  intro no
  have zero : ∀ i ∈ List.range (n+1), ¬ (Prime i ∧ Prime (n-i)) := by
    intro i hi pair
    have := List.mem_range.mp hi
    exact no ⟨i,n-i,pair.1,pair.2,by omega⟩
  have eq : primeConvolution n f = 0 := by
    unfold primeConvolution total
    rw [List.map_congr_left (f := fun i => if Prime i ∧ Prime (n-i) then f i * f (n-i) else 0)
      (g := fun _ => (0:R)) (fun i hi => ite_eq_right (zero i hi))]
    have zeros (xs : List Nat) : (xs.map (fun _ => (0:R))).sum = 0 := by
      induction xs with
      | nil => rfl
      | cons i xs ih => simp only [List.map_cons, List.sum_cons, ih]; grind
    exact zeros _
  grind

def InWindow (c : Conductor) (a b n : Nat) : Prop :=
  4 ≤ n ∧ n % 2 = 0 ∧ c.modulus^a ≤ n ∧ n ≤ c.modulus^b

/-- The finite consequence of the published analytic estimate. epsilon includes its
    implicit constant and conversion to units of n*S(n). No witness is an input. -/
structure HeathBrownSiegelApproximation (c : Conductor) (parity : Parity) (a b : Nat)
    (w : PrimeLogWeight R) (S epsilon : Nat → R) : Prop where
  singular_floor : ∀ n, InWindow c a b n → 1 ≤ S n
  error : ∀ n, InWindow c a b n →
    let mass := (n:R)*S n
    let difference := convolution n (vonMangoldt w.logWeight) - mass*(1 + signedRatio R c parity n)
    (-(epsilon n * mass) ≤ difference ∧ difference ≤ epsilon n * mass)

/-- At a single target the numerical error and the proper prime powers are both paid
    in the lower bound for the genuine-prime convolution. -/
theorem true_prime_mass_lower {c : Conductor} {parity : Parity} {a b n : Nat}
    {w : PrimeLogWeight R} {S epsilon : Nat → R}
    (approx : HeathBrownSiegelApproximation c parity a b w S epsilon)
    (window : InWindow c a b n) (large : 2^128 ≤ n) (accurate : epsilon n ≤ 1/6)
    (outside : ¬ cancellationLocus c parity n) :
    ((n:R)*S n)/3 ≤ primeConvolution n (vonMangoldt w.logWeight) := by
  have gap := (signed_classification (R := R) c parity n).2.mpr outside
  have main := approx.singular_floor n window
  have low := (approx.error n window).1
  have pos : (0:R) < (n:R) := by
    have := OrderedRing.natCast_lt_natCast_of_lt (R := R) 0 n (by omega)
    grind
  have mass_le := OrderedRing.mul_le_mul_of_nonneg_left main (Std.le_of_lt pos)
  have mass_pos : (0:R) ≤ (n:R)*S n := by grind
  have minMain := OrderedRing.mul_le_mul_of_nonneg_left gap mass_pos
  have maxError := OrderedRing.mul_le_mul_of_nonneg_right accurate mass_pos
  have strip := mangoldt_power_mass w large
  have separate := primePowerStripping n _ (mangoldt_support w.logWeight)
  grind

theorem pointwise_goldbach {c : Conductor} {parity : Parity} {a b n : Nat}
    {w : PrimeLogWeight R} {S epsilon : Nat → R}
    (approx : HeathBrownSiegelApproximation c parity a b w S epsilon)
    (window : InWindow c a b n) (large : 2^128 ≤ n) (accurate : epsilon n ≤ 1/6)
    (outside : ¬ cancellationLocus c parity n) : Goldbach n := by
  have mass := true_prime_mass_lower approx window large accurate outside
  have floor := approx.singular_floor n window
  have pos := OrderedRing.natCast_lt_natCast_of_lt (R := R) 0 n (by omega)
  have product := OrderedRing.mul_pos (show (0:R) < (n:R) by grind) (show (0:R) < S n by grind)
  apply positive_prime_convolution n (vonMangoldt w.logWeight)
  grind

/-- Window [q^200,q^300]. The size condition for stripping follows from q ≥ 2. -/
theorem goldbach_in_siegel_window {c : Conductor} {parity : Parity}
    {w : PrimeLogWeight R} {S epsilon : Nat → R} (hq : 2 ≤ c.modulus)
    (approx : HeathBrownSiegelApproximation c parity 200 300 w S epsilon)
    (accurate : ∀ n, InWindow c 200 300 n → epsilon n ≤ 1/6) :
    ∀ n, InWindow c 200 300 n → ¬ cancellationLocus c parity n → Goldbach n := by
  intro n hn safe
  have base := Nat.pow_le_pow_left hq 200
  have large : 2^128 ≤ n := Nat.le_trans (by decide : 2^128 ≤ 2^200) (Nat.le_trans base hn.2.2.1)
  exact pointwise_goldbach approx hn large (accurate n hn) safe

/-- For an even character unramified at both 2 and 3, the entire window is covered. -/
theorem even_coprime_six_window {c : Conductor} (two : c.two = .one) (three : c.hasThree = false)
    {w : PrimeLogWeight R} {S epsilon : Nat → R} (hq : 2 ≤ c.modulus)
    (approx : HeathBrownSiegelApproximation c .even 200 300 w S epsilon)
    (accurate : ∀ n, InWindow c 200 300 n → epsilon n ≤ 1/6) :
    ∀ n, InWindow c 200 300 n → Goldbach n := by
  intro n hn
  apply goldbach_in_siegel_window hq approx accurate n hn
  simp [cancellationLocus, smallPhase, two, three, twoPhase]

end SiegelZeroGoldbach1Plus1
