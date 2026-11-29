import UnitBoundedRigidity.Interval
import UnitBoundedRigidity.SelbergLambda2

namespace UnitBoundedRigidity

private theorem sub_zero (x : Rat) : x-0 = x := by grind

/-- Ordered representations, counting a midpoint once. -/
def representations (N : Nat) (a : Nat → Rat) : Rat :=
  intervalSum N (fun n => a n * a (N-n))

/-- Reflection makes the mixed term at the second endpoint another first-endpoint term. -/
theorem representation_difference (N) (a b : Nat → Rat) :
    representations N a - representations N b =
      intervalSum N (fun n => (a n - b n) * (a (N-n) + b (N-n))) := by
  let x (n : Nat) := (a n-b n)*a (N-n)
  let y (n : Nat) := (a n-b n)*b (N-n)
  have hfirst : representations N a - representations N b =
      intervalSum N (fun n => x n + y (N-n)) := by
    unfold representations
    rw [← interval_sub]
    apply interval_congr
    intro n hn
    have hrev : N-(N-n) = n := by have := hn.2; omega
    dsimp [x,y]
    rw [hrev]; grind
  rw [hfirst, interval_add, interval_reflect, ← interval_add]
  exact interval_congr (fun n _ => by dsimp [x,y]; grind)

/-- Eq. (3) and (4). Pointwise domination is sufficient, even for general weights. -/
theorem endpoint_l1_rigidity {N : Nat} (F θ : Nat → Rat) {L E : Rat} (hL : 0 ≤ L)
    (bounds : ∀ n, InInterval N n → 0 ≤ F n ∧ F n ≤ θ n ∧ θ n ≤ L)
    (mass : intervalSum N (fun n => θ n - F n) ≤ E) :
    intervalSum N (fun n => (θ n - F n).abs) ≤ E ∧
    0 ≤ representations N θ - representations N F ∧
    representations N θ - representations N F ≤ 2 * L * E := by
  have habs : intervalSum N (fun n => (θ n-F n).abs) =
      intervalSum N (fun n => θ n-F n) := by
    apply interval_congr
    intro n hn
    exact Rat.abs_of_nonneg ((Rat.le_iff_sub_nonneg _ _).mp (bounds n hn).2.1)
  have factor (n) (hn : InInterval N n) :
      0 ≤ (θ n-F n)*(θ (N-n)+F (N-n)) ∧
      (θ n-F n)*(θ (N-n)+F (N-n)) ≤ (2*L)*(θ n-F n) := by
    have hb := bounds n hn
    have hr := bounds (N-n) hn.reflect
    have hd : 0 ≤ θ n-F n := by grind
    constructor
    · exact Rat.mul_nonneg hd (by grind)
    · have := Rat.mul_le_mul_of_nonneg_left (a := θ (N-n)+F (N-n)) (b := 2*L) (by grind) hd
      grind
  rw [habs, representation_difference]
  refine ⟨mass, interval_nonneg (fun n hn => (factor n hn).1), ?_⟩
  have he := interval_mono (fun n hn => (factor n hn).2)
  rw [interval_scale] at he
  exact Rat.le_trans he (Rat.mul_le_mul_of_nonneg_left mass (by grind))

def PrimeSupported (θ : Nat → Rat) : Prop := ∀ n, ¬Prime n → θ n = 0

def primePart (F : Nat → Rat) (n : Nat) : Rat := if Prime n then F n else 0

def principalTest (N ℓ : Nat) (Δ : Nat → Rat) : Rat :=
  intervalSum N (fun n => if ℓ ∣ n then 0 else Δ n)

def otherMultiples (N ℓ : Nat) (F : Nat → Rat) : Rat :=
  intervalSum N (fun n => if ℓ ∣ n ∧ n ≠ ℓ then F n else 0)

private theorem not_prime_multiple {m ℓ : Nat} (hm : 0 < m) (hℓ : Prime ℓ)
    (hd : ℓ ∣ m) (hne : m ≠ ℓ) : ¬Prime m := by
  intro hp
  have hle := Nat.le_of_dvd hm hd
  have hunit := hp.2 ⟨ℓ, by omega⟩ hd
  change ℓ = 1 at hunit
  have := hℓ.1
  omega

/-- Eq. (7). The exceptional term at ℓ appears only if ℓ lies inside the interval. -/
theorem principal_char_composite_divisibility {N ℓ : Nat} (hℓ : Prime ℓ)
    (F θ : Nat → Rat) (supp : PrimeSupported θ) {E L : Rat}
    (atPrime : 0 ≤ F ℓ ∧ F ℓ ≤ θ ℓ ∧ θ ℓ ≤ L)
    (allTest : (intervalSum N (fun n => F n-θ n)).abs ≤ E)
    (unitTest : (principalTest N ℓ (fun n => F n-θ n)).abs ≤ E) :
    otherMultiples N ℓ F ≤ 2*E + L := by
  let Δ (n : Nat) := F n-θ n
  have splitMass : otherMultiples N ℓ F =
      intervalSum N Δ - principalTest N ℓ Δ +
        (if 0 < ℓ ∧ ℓ < N then θ ℓ-F ℓ else 0) := by
    unfold otherMultiples principalTest
    rw [← interval_single N ℓ, ← interval_sub, ← interval_add]
    apply interval_congr
    intro n hn
    by_cases he : n=ℓ
    · subst n; simp [Δ, Nat.dvd_refl]; grind
    · by_cases hd : ℓ ∣ n
      · have hz := supp n (not_prime_multiple hn.1 hℓ hd he)
        simp [Δ, he, hd, hz, sub_zero, Rat.add_zero]
      · simp [he, hd, Rat.sub_self, Rat.zero_add]
  rw [splitMass]
  have ha := ((abs_le_iff _ _).mp allTest).2
  have hu := ((abs_le_iff _ _).mp unitTest).1
  change intervalSum N Δ ≤ E at ha
  change -E ≤ principalTest N ℓ Δ at hu
  split <;> grind

/-- Only the bounds used by the finite argument. The source's F(1) ≤ log(1)
    gives the zero value at one. The composite mass may otherwise be arbitrary. -/
structure UnitBounds (N : Nat) (F θ : Nat → Rat) (L : Rat) : Prop where
  cap_nonneg : 0 ≤ L
  nonneg : ∀ n, InInterval N n → 0 ≤ F n
  one_zero : F 1 = 0
  support : PrimeSupported θ
  on_prime : ∀ n, InInterval N n → Prime n → F n ≤ θ n ∧ θ n ≤ L

def pairedTerm (N : Nat) (F θ : Nat → Rat) (n : Nat) : Rat :=
  if Prime n ∧ Prime (N-n) then θ n-F n else 0

def pairedDeficit (N : Nat) (F θ : Nat → Rat) : Rat := intervalSum N (pairedTerm N F θ)

def Composite (n : Nat) : Prop := 1 < n ∧ ¬Prime n

instance (n : Nat) : Decidable (Composite n) := inferInstanceAs (Decidable (1 < n ∧ ¬Prime n))

def compositeTerm (N : Nat) (F B : Nat → Rat) (n : Nat) : Rat :=
  if Composite n then F n * B (N-n) else 0

def compositeMass (N : Nat) (F B : Nat → Rat) : Rat := intervalSum N (compositeTerm N F B)

def weightedTest (N : Nat) (F θ B : Nat → Rat) : Rat :=
  intervalSum N (fun n => (F n-θ n)*B (N-n))

/-- The w small possible reflected endpoints each cost at most L. -/
def lossBudget (N w : Nat) (F B : Nat → Rat) (L D₂ E : Rat) : Rat :=
  (w : Rat)*L + D₂*E + compositeMass N F B

private theorem endpoint_budget {N w} {F θ B : Nat → Rat} {L : Rat} (hb : UnitBounds N F θ L)
    (hB : ∀ k, 0 ≤ B k) (sifted : ∀ q, Prime q → w < q → B q = 1)
    (n : Nat) (hn : InInterval N n) :
    pairedTerm N F θ n ≤ (if N-n ≤ w then L else 0) -
      (F n-θ n)*B (N-n) + compositeTerm N F B n := by
  have hcap : 0 ≤ (if N-n ≤ w then L else 0) := by split <;> first | exact hb.cap_nonneg | exact Rat.le_refl
  by_cases hp : Prime n
  · have hnc : ¬Composite n := fun h => h.2 hp
    have ⟨hθ, hL⟩ := hb.on_prime n hn hp
    have hn₀ := hb.nonneg n hn
    have hprod := Rat.mul_nonneg (a := θ n-F n) (by grind) (hB (N-n))
    simp only [compositeTerm, ite_eq_right hnc, Rat.add_zero, pairedTerm]
    by_cases hq : Prime (N-n)
    · simp only [ite_eq_left (And.intro hp hq)]
      by_cases hsmall : N-n ≤ w
      · rw [ite_eq_left hsmall]; grind
      · rw [ite_eq_right hsmall, sifted _ hq (by omega)]; grind
    · rw [ite_eq_right (show ¬(Prime n ∧ Prime (N-n)) from fun h => hq h.2)]
      grind
  · have ht := hb.support n hp
    have he : ¬(Prime n ∧ Prime (N-n)) := fun h => hp h.1
    simp only [pairedTerm, ite_eq_right he, ht, sub_zero]
    by_cases hc : Composite n
    · rw [compositeTerm, ite_eq_left hc]; grind
    · have hone : n=1 := by
        have hp₁ := hn.1
        have hh : ¬1 < n := fun h => hc ⟨h,hp⟩
        omega
      rw [compositeTerm, ite_eq_right hc, hone, hb.one_zero]; grind

private theorem paired_budget {N w} {F θ B : Nat → Rat} {L D₂ E : Rat} (hb : UnitBounds N F θ L)
    (hB : ∀ k, 0 ≤ B k) (sifted : ∀ q, Prime q → w < q → B q = 1)
    (test : (weightedTest N F θ B).abs ≤ D₂*E) :
    pairedDeficit N F θ ≤ lossBudget N w F B L D₂ E := by
  have hs := interval_mono (endpoint_budget hb hB sifted)
  rw [interval_add, interval_sub, interval_reflect N (fun k => if k ≤ w then L else 0)] at hs
  change pairedDeficit N F θ ≤ intervalSum N _ - weightedTest N F θ B + compositeMass N F B at hs
  have hc := small_interval_cap N w L hb.cap_nonneg
  have ht := ((abs_le_iff _ _).mp test).1
  unfold lossBudget
  grind

private theorem paired_factor {N} {F θ : Nat → Rat} {L : Rat} (hb : UnitBounds N F θ L)
    (n : Nat) (hn : InInterval N n) :
    let factor := (θ n-primePart F n)*(θ (N-n)+primePart F (N-n))
    0 ≤ factor ∧ factor ≤ (2*L)*pairedTerm N F θ n := by
  by_cases hp : Prime n
  · by_cases hq : Prime (N-n)
    · have hn' := hb.on_prime n hn hp
      have hq' := hb.on_prime (N-n) hn.reflect hq
      have hr := hb.nonneg (N-n) hn.reflect
      have hpos : 0 ≤ θ n-F n := by grind
      have hsum : 0 ≤ θ (N-n)+F (N-n) := by grind
      have hcap : θ (N-n)+F (N-n) ≤ 2*L := by grind
      simp only [primePart, ite_eq_left hp, ite_eq_left hq, pairedTerm, ite_eq_left (And.intro hp hq)]
      exact ⟨Rat.mul_nonneg hpos hsum, by
        have := Rat.mul_le_mul_of_nonneg_left hcap hpos
        grind⟩
    · simp [primePart, hp, hq, hb.support _ hq, pairedTerm, Rat.zero_add]
  · simp [primePart, hp, hb.support _ hp, pairedTerm, sub_zero]

private theorem primePart_mono {N} {F θ : Nat → Rat} {L} (hb : UnitBounds N F θ L) :
    representations N (primePart F) ≤ representations N F := by
  have bounds (n) (hn : InInterval N n) : 0 ≤ primePart F n ∧ primePart F n ≤ F n := by
    have := hb.nonneg n hn
    unfold primePart; split <;> grind
  apply interval_mono
  intro n hn
  have h₁ := Rat.mul_le_mul_of_nonneg_right (bounds n hn).2 (bounds (N-n) hn.reflect).1
  have h₂ := Rat.mul_le_mul_of_nonneg_left (bounds (N-n) hn.reflect).2 (hb.nonneg n hn)
  exact Rat.le_trans h₁ h₂

/-- Eqs. (6) and (11), in their finite quantitative form. The composite
    contribution is displayed explicitly and may be estimated separately. -/
theorem unit_bounded_goldbach_loss_bound {N w} {F θ B : Nat → Rat} {L D₂ E : Rat}
    (hb : UnitBounds N F θ L) (hB : ∀ k, 0 ≤ B k)
    (sifted : ∀ q, Prime q → w < q → B q = 1)
    (test : (weightedTest N F θ B).abs ≤ D₂*E) :
    let budget := lossBudget N w F B L D₂ E
    pairedDeficit N F θ ≤ budget ∧
    0 ≤ representations N θ - representations N (primePart F) ∧
    representations N θ - representations N (primePart F) ≤ 2*L*budget ∧
    representations N (primePart F) ≤ representations N F ∧
    (2*L*budget < representations N θ →
      0 < representations N (primePart F) ∧ 0 < representations N F) := by
  have hp := paired_budget hb hB sifted test
  have hn := interval_nonneg (fun n hn => (paired_factor hb n hn).1)
  have hu := interval_mono (fun n hn => (paired_factor hb n hn).2)
  rw [interval_scale] at hu
  rw [← representation_difference] at hn hu
  have hL := hb.cap_nonneg
  have hloss := Rat.le_trans hu (Rat.mul_le_mul_of_nonneg_left hp (by grind))
  have hmono := primePart_mono hb
  exact ⟨hp, hn, hloss, hmono, by intro h; grind⟩


/-- The composite mass left after removing multiples of a specified prime. -/
def residualCompositeMass (N ℓ : Nat) (F B : Nat → Rat) : Rat :=
  intervalSum N (fun n => if ℓ ∣ n then 0 else compositeTerm N F B n)

/-- Apply the two principal-character tests to the weighted compensation at a small prime.
    M need only bound B on this slice of the composites. -/
theorem principal_weighted_composites {N ℓ} {F θ B : Nat → Rat} {L E M : Rat}
    (hb : UnitBounds N F θ L) (hℓ : Prime ℓ) (hℓN : ℓ < N) (hM : 0 ≤ M)
    (cap : ∀ n, InInterval N n → Composite n → ℓ ∣ n → B (N-n) ≤ M)
    (allTest : (intervalSum N (fun n => F n-θ n)).abs ≤ E)
    (unitTest : (principalTest N ℓ (fun n => F n-θ n)).abs ≤ E) :
    compositeMass N F B ≤ M*(2*E+L) + residualCompositeMass N ℓ F B := by
  have hIn : InInterval N ℓ := ⟨by have := hℓ.1; omega, hℓN⟩
  have hprincipal := principal_char_composite_divisibility hℓ F θ hb.support
    ⟨hb.nonneg ℓ hIn, hb.on_prime ℓ hIn hℓ⟩ allTest unitTest
  have point (n : Nat) (hn : InInterval N n) :
      compositeTerm N F B n ≤ M*(if ℓ ∣ n ∧ n ≠ ℓ then F n else 0) +
        (if ℓ ∣ n then 0 else compositeTerm N F B n) := by
    by_cases hd : ℓ ∣ n
    · by_cases hc : Composite n
      · have hne : n ≠ ℓ := fun he => hc.2 (he ▸ hℓ)
        have hu := Rat.mul_le_mul_of_nonneg_left (cap n hn hc hd) (hb.nonneg n hn)
        simp [compositeTerm, hc, hd, hne, Rat.add_zero]
        grind
      · have hpos := Rat.mul_nonneg hM (hb.nonneg n hn)
        by_cases hne : n = ℓ <;> simp [compositeTerm, hc, hd, hne, Rat.add_zero] <;> grind
    · simp [hd, Rat.zero_add]
  have hsum := interval_mono point
  rw [interval_add, interval_scale] at hsum
  change compositeMass N F B ≤ M * otherMultiples N ℓ F + residualCompositeMass N ℓ F B at hsum
  have hmul := Rat.mul_le_mul_of_nonneg_left hprincipal hM
  grind

/-- Combine Eq. (7) with Eq. (11) when a bound on the reflected weight is available. -/
theorem goldbach_with_principal_test {N w ℓ} {F θ B : Nat → Rat} {L E D₂ M : Rat}
    (hb : UnitBounds N F θ L) (hB : ∀ k, 0 ≤ B k)
    (sifted : ∀ q, Prime q → w < q → B q = 1)
    (test : (weightedTest N F θ B).abs ≤ D₂*E)
    (hℓ : Prime ℓ) (hℓN : ℓ < N) (hM : 0 ≤ M)
    (cap : ∀ n, InInterval N n → Composite n → ℓ ∣ n → B (N-n) ≤ M)
    (allTest : (intervalSum N (fun n => F n-θ n)).abs ≤ E)
    (unitTest : (principalTest N ℓ (fun n => F n-θ n)).abs ≤ E) :
    let budget := (w : Rat)*L + D₂*E + M*(2*E+L) + residualCompositeMass N ℓ F B
    pairedDeficit N F θ ≤ budget ∧
    representations N θ - representations N (primePart F) ≤ 2*L*budget ∧
    (2*L*budget < representations N θ → 0 < representations N (primePart F) ∧
      0 < representations N F) := by
  let budget := (w : Rat)*L + D₂*E + M*(2*E+L) + residualCompositeMass N ℓ F B
  have hcomp := principal_weighted_composites hb hℓ hℓN hM cap allTest unitTest
  have hbudget : lossBudget N w F B L D₂ E ≤ budget := by unfold lossBudget budget; grind
  have ⟨hp, _, hloss, _, hkeep⟩ := unit_bounded_goldbach_loss_bound hb hB sifted test
  have hL := hb.cap_nonneg
  have hmul := Rat.mul_le_mul_of_nonneg_left (c := 2*L) hbudget (by grind)
  exact ⟨Rat.le_trans hp hbudget, Rat.le_trans hloss hmul, fun h => hkeep (by change 2*L*budget < representations N θ at h; grind)⟩

/-- Use the actual truncated optimal Selberg sieve for B in the preservation criterion. -/
theorem optimal_sieve_goldbach_preservation {N w D} (s : List Site) (hD : 1 ≤ D)
    (small : ∀ p ∈ s, p.prime ≤ w) {F θ : Nat → Rat} {L E D₂ : Rat}
    (hb : UnitBounds N F θ L)
    (test : (weightedTest N F θ (integerSieve (optimal (s := s) D))).abs ≤ D₂*E) :
    let B := integerSieve (optimal (s := s) D)
    2*L*lossBudget N w F B L D₂ E < representations N θ →
      0 < representations N (primePart F) ∧ 0 < representations N F := by
  have normalized := optimal_normalized s hD
  have upper := unit_bounded_goldbach_loss_bound hb
    (fun k => (selberg_pointwise_sieve_bound (optimal D) normalized k).1)
    (fun _ hq hlarge => selberg_sieve_on_large_prime (optimal D) normalized small hq hlarge) test
  exact upper.2.2.2.2

end UnitBoundedRigidity
