import LinnikGoldbach.Basic
import LinnikGoldbach.SecondMomentPositivity

namespace LinnikGoldbach

theorem eight_certificate :
    oldUnconditional 4 0.003992 < (954/1000 : Rat) ∧ (954/1000 : Rat) < 1 := by decide +kernel

theorem seven_certificate :
    oldGRH 4 0.003992 * oldGRH 3 0.013598 < (745/1000 : Rat)^2 ∧ (745/1000 : Rat)^2 < 1 := by
  decide +kernel

theorem six_certificate : sixVariance < (865/1000 : Rat) ∧ (865/1000 : Rat) < 1 := by
  decide +kernel

/-- Trial division up to p-1. Its bounded quantifier has a decidable instance. -/
def Prime (p : Nat) := 2 ≤ p ∧ ∀ d : Fin p, d.val ∣ p → d.val = 1

instance (p : Nat) : Decidable (Prime p) := by unfold Prime; infer_instance

theorem prime_iff_divisors (p : Nat) :
    Prime p ↔ 2 ≤ p ∧ ∀ d : Nat, d ∣ p → d = 1 ∨ d = p := by
  constructor
  · rintro ⟨hp, h⟩
    refine ⟨hp, fun d hd => ?_⟩
    have bound := Nat.le_of_dvd (by omega : 0 < p) hd
    by_cases eq : d = p
    · exact Or.inr eq
    · exact Or.inl (h ⟨d, by omega⟩ hd)
  · rintro ⟨hp, h⟩
    exact ⟨hp, fun d hd => (h d.val hd).resolve_right (Nat.ne_of_lt d.isLt)⟩

/-- Rational lower approximation to log p: H_p - 1 for p ≥ 1. -/
def primeWeight (p : Nat) : Rat :=
  total (fun j : Fin (p-1) => Rat.inv ((j.val + 2 : Nat) : Rat))

private theorem primeWeight_nonneg (p : Nat) : 0 ≤ primeWeight p :=
  total_nonneg (fun j => Rat.le_of_lt (Rat.inv_pos.mpr (Rat.natCast_pos.mpr (by omega))))

def oddSite {M} (i : Fin M) := 2*i.val + 1

def cutoff (M : Nat) := (2*M).log2

def center (M : Nat) : Rat := 2 * ((cutoff M : Nat) : Rat)^3

private def primeTerm (m t : Nat) : Rat :=
  if t ≤ m ∧ Prime (m-t) ∧ (m-t)%2 = 1 then primeWeight (m-t) else 0

def threePowers {L} (a b c : Fin L) := 2^(a.val+1) + 2^(b.val+1) + 2^(c.val+1)

def tripleCount (M : Nat) (i : Fin M) : Rat :=
  total (fun a : Fin (cutoff M) => total (fun b => total (fun c => primeTerm (oddSite i) (threePowers a b c))))

theorem tripleCount_nonneg (M) (i : Fin M) : 0 ≤ tripleCount M i := by
  apply total_nonneg; intro a
  apply total_nonneg; intro b
  apply total_nonneg; intro c
  unfold primeTerm
  split
  · exact primeWeight_nonneg _
  · exact Rat.le_refl

theorem tripleCount_support {M} {i : Fin M} (h : 0 < tripleCount M i) :
    ∃ (p : Nat) (a b c : Fin (cutoff M)), Prime p ∧ p%2 = 1 ∧ oddSite i = p + threePowers a b c := by
  obtain ⟨a, ha⟩ := positive_summand h
  obtain ⟨b, hb⟩ := positive_summand ha
  obtain ⟨c, hc⟩ := positive_summand hb
  let t := threePowers a b c
  change 0 < primeTerm (oddSite i) t at hc
  unfold primeTerm at hc
  split at hc
  · rename_i ht
    exact ⟨oddSite i-t, a, b, c, ht.2.1, ht.2.2, by change oddSite i = (oddSite i-t)+t; omega⟩
  · exact False.elim (Rat.lt_irrefl hc)

/-- For N = 2M, the first field is the lower half of the first-moment
asymptotic. The second is the centered second-moment upper bound. -/
structure AsymptoticMomentInputs : Prop where
  firstMoment : ∀ ε : Rat, 0 < ε → ∃ M₀ : Nat, ∀ M ≥ M₀,
    -(ε * ((M : Rat) * center M)) ≤ total (deviation (tripleCount M) (center M))
  secondMoment : ∀ ε : Rat, 0 < ε → ∃ M₀ : Nat, ∀ M ≥ M₀,
    energy (deviation (tripleCount M) (center M)) ≤
      (sixVariance + ε) * ((M : Rat) * (center M)^2)

private theorem symmetric_pair {M : Nat} (r : Fin M → Rat) (μ : Rat)
    (hM : 0 < M) (hμ : 0 < μ) (hr : ∀ i, 0 ≤ r i)
    (first : -((1/32 : Rat) * ((M : Rat)*μ)) ≤ total (deviation r μ))
    (second : energy (deviation r μ) ≤ (sixVariance + 1/32) * ((M : Rat)*μ^2)) :
    ∃ i, 0 < r i ∧ 0 < r i.rev := by
  let T := (M : Rat) * μ^2
  let E := energy (deviation r μ)
  let C := mainTerm r r μ μ
  have hT : 0 < T := Rat.mul_pos (Rat.natCast_pos.mpr hM) (Rat.pow_pos hμ)
  have room : sixVariance + 1/32 < 1 - 2*(1/32 : Rat) := by
    have cert := six_certificate.1
    have slack : (865/1000 : Rat) + 1/32 < 1 - 2*(1/32 : Rat) := by decide +kernel
    grind
  have scaled := Rat.mul_lt_mul_of_pos_right room hT
  have correction : μ * (-((1/32 : Rat) * ((M : Rat)*μ))) ≤ μ * total (deviation r μ) := Rat.mul_le_mul_of_nonneg_left first (Rat.le_of_lt hμ)
  have mainLower : (1 - 2*(1/32 : Rat))*T ≤ C := by
    dsimp [T, C, mainTerm]
    grind
  change E ≤ (sixVariance + 1/32)*T at second
  have eSmall : E < C := Std.lt_of_lt_of_le (Std.lt_of_le_of_lt second scaled) mainLower
  have eNonneg : 0 ≤ E := energy_nonneg _
  have cPos : 0 < C := Std.lt_of_le_of_lt eNonneg eSmall
  clear first second hT room scaled correction mainLower
  have prod := Rat.mul_pos (a := C-E) (b := C+E) (by grind) (by grind)
  have gap : E*E < C^2 := by grind
  exact positive_antipodal_pair Fin.rev Fin.rev_rev r r μ μ hr hr cPos gap

/-- Positive exponents, in the order used by the two prime-plus-three witnesses. -/
def SixPowers (N : Nat) : Prop :=
  ∃ p q a b c d e f : Nat, Prime p ∧ Prime q ∧ p%2 = 1 ∧ q%2 = 1 ∧
    0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ 0 < e ∧ 0 < f ∧
    N = p + q + 2^a + 2^b + 2^c + 2^d + 2^e + 2^f

/-- The analytic inputs have no representation-existence or positivity field. -/
theorem linnik_goldbach_six_powers (inputs : AsymptoticMomentInputs) :
    ∃ N₀ : Nat, ∀ N ≥ N₀, N%2 = 0 → SixPowers N := by
  have eps : (0 : Rat) < 1/32 := by decide +kernel
  obtain ⟨M₁, first⟩ := inputs.firstMoment _ eps
  obtain ⟨M₂, second⟩ := inputs.secondMoment _ eps
  refine ⟨2 * (max M₁ M₂ + 1), ?_⟩
  intro N hN even
  let M := N/2
  have size : N = 2*M := by dsimp [M]; omega
  have hM : 0 < M := by omega
  have lengthPos : 1 ≤ cutoff M := (Nat.le_log2 (by omega)).mpr (by omega)
  have hμ : 0 < center M :=
    Rat.mul_pos (by decide +kernel) (Rat.pow_pos (Rat.natCast_pos.mpr lengthPos))
  obtain ⟨i, hi, hj⟩ := symmetric_pair (tripleCount M) (center M) hM hμ (tripleCount_nonneg M)
    (first M (by omega)) (second M (by omega))
  obtain ⟨p, a, b, c, hp, oddp, left⟩ := tripleCount_support hi
  obtain ⟨q, d, e, f, hq, oddq, right⟩ := tripleCount_support hj
  have reflection : oddSite i + oddSite i.rev = N := by
    simp only [oddSite, Fin.val_rev]
    have := i.isLt
    omega
  refine ⟨p, q, a.val+1, b.val+1, c.val+1, d.val+1, e.val+1, f.val+1,
    hp, hq, oddp, oddq, by omega, by omega, by omega, by omega, by omega, by omega, ?_⟩
  rw [left, right] at reflection
  unfold threePowers at reflection
  omega

end LinnikGoldbach
