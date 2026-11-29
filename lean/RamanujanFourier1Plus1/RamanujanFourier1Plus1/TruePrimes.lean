import RamanujanFourier1Plus1.Average

/-! The positive certificate must exceed the contribution of higher prime powers.
The weights of the prime bases can be chosen independently. -/
namespace TrackY5
open Lean.Grind Dirichlet
attribute [local instance] Semiring.natCast Ring.intCast
variable {R : Type} [CommRing R]

def primeWeight (w : Nat → R) (n : Nat) : R := if Prime n then w n else 0

theorem vonMangoldt_at_prime (w : Nat → R) {p : Nat} (hp : Prime p) :
    vonMangoldt w p = w p := by simpa using vonMangoldt_prime_power w hp 0

/-- A nonzero non-prime summand with a von Mangoldt weight has exponent at least two. -/
theorem strict_power_of_nonprime_weight {w : Nat → R} {n : Nat}
    (hn : ¬Prime n) (hw : vonMangoldt w n ≠ 0) :
    ∃ p j : Nat, Prime p ∧ n = p^(j+2) := by
  have h : IsPrimePower n := Classical.byContradiction fun h => hw (vonMangoldt_off_powers w h)
  obtain ⟨p,k,hp,e⟩ := h
  cases k with
  | zero => simp only [Nat.zero_add, Nat.pow_one] at e; exact (hn (e ▸ hp)).elim
  | succ j => exact ⟨p,j,hp,e⟩

/-- Ordered bad pairs are counted once, including when both entries are higher powers. -/
def powerPollution (N : Nat) (w : Nat → R) : R :=
  interior N fun a => interior N fun b => if a+b = N ∧ ¬(Prime a ∧ Prime b)
    then vonMangoldt w a * vonMangoldt w b else 0

theorem exact_power_stripping (N : Nat) (w : Nat → R) :
    convolution N (vonMangoldt w) (vonMangoldt w) =
    convolution N (primeWeight w) (primeWeight w) + powerPollution N w := by
  unfold convolution powerPollution interior
  rw [← sum_add]
  apply sum_congr
  intro i _
  rw [← sum_add]
  apply sum_congr
  intro j _
  by_cases h : i+1+(j+1) = N <;> by_cases hi : Prime (i+1) <;> by_cases hj : Prime (j+1) <;>
    simp [h,hi,hj,primeWeight,vonMangoldt_at_prime] <;> grind

private theorem prime_coefficient_zero (N : Nat) (w : Nat → R)
    (h : ¬∃ a b, Prime a ∧ Prime b ∧ N = a+b) :
    convolution N (primeWeight w) (primeWeight w) = 0 := by
  unfold convolution interior
  apply Eq.trans _ (sum_zero (N-1))
  apply sum_congr
  intro i _
  apply Eq.trans _ (sum_zero (N-1))
  apply sum_congr
  intro j _
  by_cases he : i+1+(j+1) = N <;> by_cases hi : Prime (i+1) <;> by_cases hj : Prime (j+1)
  all_goals first | exact (h ⟨_,_,hi,hj,he.symm⟩).elim | simp [he,hi,hj,primeWeight] <;> grind

/-- A strictly positive excess of the weighted Fourier numerator over the exact
proper-power contribution certifies two true primes. No analytic lower bound is assumed globally. -/
theorem true_prime_1plus1_of_discrete_circle_positivity [LT R] [Std.Irrefl (α := R) (· < ·)]
    {N : Nat} (hN : 0 < N) (H : Nat) (w : Nat → R)
    (hpos : (mass N H : R) * powerPollution N w < averagedSpectrum N H (vonMangoldt w)) :
    ∃ p₁ p₂ : Nat, Prime p₁ ∧ Prime p₂ ∧ N = p₁+p₂ := by
  apply Classical.byContradiction
  intro h
  rw [← weighted_denominator_average hN, exact_power_stripping, prime_coefficient_zero N w h,
    AddCommMonoid.zero_add] at hpos
  exact Std.lt_irrefl hpos

/-- Direct certificate using the trace at zero of the original cyclotomic Fourier sum.
The trace of a scalar is phi(M) times that scalar. -/
theorem true_prime_1plus1_of_cyclotomic_trace {N M : Nat} (hMp : 0 < M) (hM : N-1 ≤ M)
    (w : Nat → Int)
    (hpos : (M : Int) * powerPollution N w * phi M <
      (divisorSum M (gridBlock (Cyclotomic.phase M hMp) N
        (fun n => ((vonMangoldt w n : Int) : Cyclotomic.Integers M)) (-(N : Int)))).val 0) :
    ∃ p₁ p₂ : Nat, Prime p₁ ∧ Prime p₂ ∧ N = p₁+p₂ := by
  apply Classical.byContradiction
  intro h
  have hc : ((convolution N (vonMangoldt w) (vonMangoldt w) : Int) : Cyclotomic.Integers M) =
      convolution N (fun n => ((vonMangoldt w n : Int) : Cyclotomic.Integers M))
        (fun n => ((vonMangoldt w n : Int) : Cyclotomic.Integers M)) := by
    simp only [convolution, interior, cast_sum]
    apply sum_congr
    intro i _
    apply sum_congr
    intro j _
    split <;> simp [Ring.intCast_mul, Ring.intCast_zero]
  have scale (z : Int) : (M : Cyclotomic.Integers M) * (z : Cyclotomic.Integers M) =
      (((M : Int)*z : Int) : Cyclotomic.Integers M) := by
    rw [Ring.intCast_mul, Ring.intCast_natCast]
  rw [← discrete_circle_goldbach_identity (Cyclotomic.phase M hMp) hM, ← hc,
    scale, Cyclotomic.integer_trace, ← phi_eq_ramInt hMp,
    exact_power_stripping, prime_coefficient_zero N w h, Int.zero_add] at hpos
  exact Int.lt_irrefl _ hpos

end TrackY5
