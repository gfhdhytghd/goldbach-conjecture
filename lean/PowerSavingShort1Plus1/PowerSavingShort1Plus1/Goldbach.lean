import PowerSavingShort1Plus1.Windows
import PowerSavingShort1Plus1.Fourier

namespace PowerSavingShort1Plus1
open Std Lean.Grind
attribute [local instance] Semiring.natCast

def Prime (p : Nat) : Prop := 2 ≤ p ∧ ∀ d, d ∣ p → d = 1 ∨ d = p

def isPrime (p : Nat) : Bool :=
  decide (2 ≤ p) && (List.range' 2 (p-2)).all (fun d => decide (¬ d ∣ p))

theorem isPrime_iff {p : Nat} : isPrime p ↔ Prime p := by
  simp only [isPrime, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range'_1]
  constructor
  · rintro ⟨hp, all⟩
    refine ⟨hp, fun d dvd => ?_⟩
    have dp := Nat.le_of_dvd (by omega : 0 < p) dvd
    have dp' := Nat.pos_of_dvd_of_pos dvd (by omega : 0 < p)
    apply Classical.byContradiction
    intro neither
    exact all d (by omega) dvd
  · rintro ⟨hp, divs⟩
    refine ⟨hp, fun d mem dvd => ?_⟩
    have := divs d dvd
    omega

def Goldbach (n : Nat) : Prop := ∃ p q, Prime p ∧ Prime q ∧ n = p+q

def hasPair (n : Nat) : Bool :=
  (List.range (n+1)).any (fun p => isPrime p && isPrime (n-p))

theorem hasPair_iff {n : Nat} : hasPair n ↔ Goldbach n := by
  simp only [hasPair, List.any_eq_true, List.mem_range, Bool.and_eq_true, isPrime_iff]
  constructor
  · rintro ⟨p, hp, h₁, h₂⟩
    exact ⟨p,n-p,h₁,h₂,by omega⟩
  · rintro ⟨p,q,hp,hq,rfl⟩
    exact ⟨p,by omega,hp,by simpa using hq⟩

def missing (n : Nat) : Bool := decide (4 ≤ n ∧ n % 2 = 0) && !hasPair n

theorem missing_iff {n : Nat} : missing n ↔ 4 ≤ n ∧ n%2 = 0 ∧ ¬ Goldbach n := by
  simp [missing, ← hasPair_iff, and_assoc]

def exceptions (x h : Nat) : Nat := (window x h).countP missing

/-- The reflected long support includes every possible partner throughout the output window. -/
theorem reflected_support {x h y n p : Nat} (hn : n ∈ window x h) (hp : p ∈ window y y)
    (fits : p ≤ n) : x ≤ n-p+2*y ∧ n-p+y ≤ x+h := by
  have := mem_window.mp hn
  have := mem_window.mp hp
  omega

variable {K : Type} [Field K] [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]

/-- Weights on a true-prime convolution can, in particular, be logarithmic.
The right interval restriction is automatic by reflected_support. -/
def primeMass (weight : Nat → K) (y n : Nat) : K :=
  total (window y y) fun p =>
    if p ≤ n ∧ isPrime p ∧ isPrime (n-p) then weight p * weight (n-p) else 0

omit [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K] in
theorem no_pair_mass_zero (weight : Nat → K) {y n : Nat} (h : ¬ Goldbach n) :
    primeMass weight y n = 0 := by
  unfold primeMass
  conv => rhs; rw [← total_zero (K := K) (window y y)]
  apply total_congr
  intro p _
  split
  · rename_i yes
    exact False.elim (h ⟨p,n-p,isPrime_iff.mp yes.2.1,isPrime_iff.mp yes.2.2,by omega⟩)
  · rfl

/-- Indicator charging with an explicit arithmetic discard. -/
theorem count_charge (s : List Nat) (bad drop : Nat → Bool) (en : Nat → K)
    {L : K} (pos : 0 ≤ L) (ne : ∀ n ∈ s, 0 ≤ en n)
    (charge : ∀ n ∈ s, bad n → drop n = false → L ≤ en n) :
    ((s.countP bad : Nat) : K)*L ≤ ((s.countP drop : Nat) : K)*L + total s en := by
  induction s with
  | nil => simp [Semiring.natCast_zero, Semiring.zero_mul]; grind
  | cons n s ih =>
    have ht := ih (fun j hj => ne j (List.mem_cons_of_mem _ hj))
      (fun j hj => charge j (List.mem_cons_of_mem _ hj))
    have p := ne n (by simp)
    have q := charge n (by simp)
    cases hb : bad n <;> cases hd : drop n <;>
      simp [hb, hd, Semiring.natCast_succ] at * <;> grind

/-- On a retained true-prime exception the Fourier residual equals minus the major term.
Any earlier removal of prime powers belongs in the verified major/residual estimates. -/
theorem goldbach_charge (weight : Nat → K) (x h y : Nat) (drop : Nat → Bool)
    (major : Nat → K) {gap : K} (positive : 0 < gap)
    (lower : ∀ n ∈ window x h, 4 ≤ n → n%2=0 → drop n = false → gap ≤ major n) :
    (exceptions x h : K)*gap^2 ≤ (((window x h).countP drop : Nat) : K)*gap^2 +
      total (window x h) (fun n => (primeMass weight y n - major n)^2) := by
  apply count_charge (window x h) missing drop _ OrderedRing.sq_nonneg
    (fun _ _ => OrderedRing.sq_nonneg)
  intro n hn bad hd
  obtain ⟨four,even,fail⟩ := missing_iff.mp bad
  rw [no_pair_mass_zero weight fail]
  have main := lower n hn four even hd
  have := OrderedRing.mul_nonneg (a := major n-gap) (b := major n+gap) (by grind) (by grind)
  grind

/-- One-sided main-term positivity plus an energy bound suffices. The output count
and the multiplier S are integers. All constants in the hypotheses survive explicitly. -/
theorem power_saving_of_energy (weight : Nat → K) (x h y S D A : Nat) (drop : Nat → Bool)
    (major : Nat → K) {gap : K} (positive : 0 < gap)
    (lower : ∀ n ∈ window x h, 4 ≤ n → n%2=0 → drop n = false → gap ≤ major n)
    (discard : (window x h).countP drop * S ≤ D*h)
    (residual : total (window x h) (fun n => (primeMass weight y n - major n)^2) * (S : K) ≤
      (A : K)*(h : K)*gap^2) :
    exceptions x h * S ≤ (D+A)*h := by
  have count := goldbach_charge weight x h y drop major positive lower
  have hs := OrderedRing.natCast_nonneg (R := K) (a := S)
  have weighted := OrderedRing.mul_le_mul_of_nonneg_right count hs
  have dc := OrderedRing.natCast_le_natCast_of_le (R := K) _ _ discard
  rw [Semiring.natCast_mul, Semiring.natCast_mul] at dc
  have := OrderedRing.mul_le_mul_of_nonneg_right dc (OrderedRing.sq_nonneg (a := gap))
  have gapPos : 0 < gap^2 := by have := OrderedRing.mul_pos positive positive; grind
  apply Classical.byContradiction
  intro no
  have strict := OrderedRing.natCast_lt_natCast_of_lt (R := K) _ _ (Nat.lt_of_not_ge no)
  simp only [Semiring.natCast_mul, Semiring.natCast_add] at strict
  have := OrderedRing.mul_lt_mul_of_pos_right strict gapPos
  grind

/-- A finite genuine-prime check independent of all analytic estimates. -/
theorem small_verified_window : exceptions 100 100 = 0 ∧ isPrime 2 ∧ hasPair 4 := by
  decide +kernel

end PowerSavingShort1Plus1
