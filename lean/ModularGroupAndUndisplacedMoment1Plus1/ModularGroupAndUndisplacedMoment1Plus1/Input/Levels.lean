prelude
import ModularGroupAndUndisplacedMoment1Plus1.Input.Foundation.Fourier

namespace AH1
open Lean.Grind TrackQ TrackQ.Dirichlet
attribute [local instance] Semiring.natCast Ring.intCast

variable {R : Type} [CommRing R]

def opened (r m : Nat) : R :=
  divisorSum r fun k _ => if k ∣ m then muR k else 0

def retained (r hd b : Nat) : R :=
  if hd.Coprime r then opened r b else 0

theorem level_regroup {r : Nat} (hr : 0 < r) (hd b : Nat) :
    retained (R := R) r hd b = opened r (hd*b) := by
  unfold retained opened
  rw [← unit_mask hr, ← unit_mask hr]
  grind [Nat.coprime_mul_iff_left]

/-- Any common exterior sample weight, including a signed speed/target mask. -/
theorem finite_regroup (n : Nat) (r hd b : Nat → Nat) (w : Nat → R)
    (pos : ∀ i < n, 0 < r i) :
    sum n (fun i => w i * retained (r i) (hd i) (b i)) =
    sum n (fun i => w i * opened (r i) (hd i*b i)) := by
  apply sum_congr
  intro i hi
  rw [level_regroup (pos i hi)]

theorem long_prime_unit {p q : Nat} (hp : Prime p) (hq : 0 < q) (h : q < p) :
    q.Coprime p := by
  rcases hp.divisors (Nat.gcd_dvd_right q p) with one | all
  · exact one
  · have := Nat.le_of_dvd hq (Nat.gcd_dvd_left q p)
    omega

theorem long_prime_level {g k a p q : Nat} (unit : q.Coprime p)
    (gq : g ∣ q) (kq : k ∣ q/g) (gu : g ∣ a*p) (ku : k ∣ a*p/g) : g*k ∣ a := by
  have first := Nat.mul_dvd_mul_left g kq
  have second := Nat.mul_dvd_mul_left g ku
  rw [Nat.mul_div_cancel' gq] at first
  rw [Nat.mul_div_cancel' gu] at second
  exact (unit.coprime_dvd_left first).dvd_of_dvd_mul_right second

theorem long_prime_vanish {g k a p q : Nat} (hp : Prime p) (hq : 0 < q) (h : q < p)
    (ha : 0 < a) (tooBig : a < g*k) (gq : g ∣ q) (kq : k ∣ q/g) (gu : g ∣ a*p) :
    ¬ k ∣ a*p/g := by
  intro hit
  exact Nat.not_le_of_lt tooBig (Nat.le_of_dvd ha
    (long_prime_level (long_prime_unit hp hq h) gq kq gu hit))

noncomputable def traceTerm {r : Nat} (E : AdditivePhase r R) (d b : Nat) (T : Int) (s : Nat) : R :=
  E.e (-(s : Int)*(↑(d*b) : Int)) * kloosterman E s T

theorem nonunit_completion_zero {r k d b : Nat} (E : AdditivePhase r R)
    (large : 1 < k) (kr : k ∣ r) (kb : k ∣ b) (T : Int) :
    sum r (traceTerm E d b T) = 0 := by
  have nonunit : ¬ UnitAt r (↑(d*b) : Int) := by
    change ¬ (d*b).Coprime r
    intro h
    have hd := Nat.dvd_trans kb (Nat.dvd_mul_left b d)
    have := Nat.dvd_gcd hd kr
    rw [show (d*b).gcd r = 1 from h] at this
    have := Nat.le_of_dvd (by decide : 0 < 1) this
    omega
  unfold traceTerm
  rw [kloosterman_all, ite_eq_right nonunit, Semiring.mul_zero]

def project {r : Nat} (term weight : Nat → R) := sum r fun s => weight s * term s

/-- The weights can contain multiple signed representatives of a residue.
Their periodization, and only their periodization, must add to one. -/
theorem fast_is_negative_prefix {r k d b : Nat} (E : AdditivePhase r R)
    (large : 1 < k) (kr : k ∣ r) (kb : k ∣ b) (T : Int) (z slow fast : Nat → R)
    (unity : ∀ s < r, z s + slow s + fast s = 1) :
    project (r := r) (traceTerm E d b T) fast =
      -(project (r := r) (traceTerm E d b T) z + project (r := r) (traceTerm E d b T) slow) := by
  let f := traceTerm E d b T
  have parts : sum r (fun s => z s*f s + slow s*f s + fast s*f s) = sum r f := by
    apply sum_congr
    intro s hs
    rw [← Semiring.right_distrib, ← Semiring.right_distrib, unity s hs, Semiring.one_mul]
  rw [sum_add, sum_add, show sum r f = 0 from nonunit_completion_zero E large kr kb T] at parts
  change sum r (fun s => fast s*f s) = -(sum r (fun s => z s*f s) + sum r (fun s => slow s*f s))
  grind only


/-- A finite collection of complete levels. The modulus, character, threshold and three
periodized filters can all vary with the row. -/
theorem band_completion (rows : Nat) (r k d b : Nat → Nat)
    (E : (i : Nat) → AdditivePhase (r i) R) (T : Nat → Int) (w : Nat → R)
    (z slow fast : Nat → Nat → R) (large : ∀ i < rows, 1 < k i)
    (kr : ∀ i < rows, k i ∣ r i) (kb : ∀ i < rows, k i ∣ b i)
    (unity : ∀ i < rows, ∀ s < r i, z i s + slow i s + fast i s = 1) :
    let packet := fun (weight : Nat → Nat → R) => sum rows fun i =>
      w i * project (r := r i) (traceTerm (E i) (d i) (b i) (T i)) (weight i)
    packet fast + packet z + packet slow = 0 := by
  dsimp only
  rw [← sum_add, ← sum_add, ← sum_zero rows]
  apply sum_congr
  intro i hi
  have id := fast_is_negative_prefix (d := d i) (E i) (large i hi) (kr i hi) (kb i hi) (T i)
    (z i) (slow i) (fast i) (unity i hi)
  rw [id]
  grind


/-- Finite common exterior rows on a retained high band. The three filters
are periodized over signed representatives of each completion frequency. -/
structure HighBand (R : Type) [CommRing R] where
  size : Nat
  r : Nat → Nat
  k : Nat → Nat
  h : Nat → Nat
  d : Nat → Nat
  b : Nat → Nat
  T : Nat → Int
  phase : (i : Nat) → AdditivePhase (r i) R
  weight : Nat → R
  zero : Nat → Nat → R
  slow : Nat → Nat → R
  fast : Nat → Nat → R
  high : ∀ i < size, 1 < k i
  modulus : ∀ i < size, k i ∣ r i
  multiplier : ∀ i < size, k i ∣ b i
  units : ∀ i < size, (h i*d i).Coprime (r i)
  partition : ∀ i < size, ∀ s < r i, zero i s + slow i s + fast i s = 1

noncomputable def HighBand.mass (a : HighBand R) (w : Nat → Nat → R) :=
  sum a.size fun i => a.weight i *
    project (r := a.r i) (traceTerm (a.phase i) (a.d i) (a.b i) (a.T i)) (w i)

noncomputable def HighBand.off (a : HighBand R) (stationary : R) :=
  a.mass a.fast - stationary

theorem HighBand.stationary_eq (a : HighBand R) (stationary : R) :
    stationary = -(a.mass a.zero + a.mass a.slow + a.off stationary) := by
  have id : a.mass a.fast + a.mass a.zero + a.mass a.slow = 0 :=
    band_completion a.size a.r a.k a.d a.b a.phase a.T a.weight
      a.zero a.slow a.fast a.high a.modulus a.multiplier a.partition
  unfold HighBand.off
  grind only

end AH1
