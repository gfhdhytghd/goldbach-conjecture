import RamanujanFourier1Plus1.Foundation.CyclotomicPhase

/-! Exact convolution on the open interval (0,N) and its finite Fourier transform. -/
namespace TrackY5
open Lean.Grind Dirichlet
attribute [local instance] Semiring.natCast Ring.intCast

variable {R : Type} [CommRing R]

/-- Sum over precisely 1 ≤ a < N, including the empty window. -/
def interior (N : Nat) (f : Nat → R) : R := sum (N-1) fun i => f (i+1)

theorem interior_congr {N : Nat} {f g : Nat → R}
    (h : ∀ a, 0 < a → a < N → f a = g a) : interior N f = interior N g :=
  sum_congr fun i hi => h (i+1) (by omega) (by omega)

theorem interior_scale (N : Nat) (c : R) (f : Nat → R) :
    interior N (fun a => c * f a) = c * interior N f := sum_scale ..

theorem interior_scale_right (N : Nat) (c : R) (f : Nat → R) :
    interior N (fun a => f a * c) = interior N f * c := sum_scale_right ..

theorem sum_interior (n N : Nat) (f : Nat → Nat → R) :
    sum n (fun k => interior N (f k)) = interior N (fun a => sum n (fun k => f k a)) :=
  sum_swap n (N-1) (fun k i => f k (i+1))

def convolution (N : Nat) (f g : Nat → R) : R :=
  interior N fun a => interior N fun b => if a+b = N then f a * g b else 0

def cyclicConvolution (N M : Nat) (f g : Nat → R) : R :=
  interior N fun a => interior N fun b => if Cong M ((a : Int)+b) N then f a * g b else 0

theorem no_alias {N M a b : Nat} (hM : N-1 ≤ M)
    (ha : 0 < a) (haN : a < N) (hb : 0 < b) (hbN : b < N) :
    Cong M ((a : Int)+b) N ↔ a+b = N := by
  rw [cong_iff]
  constructor
  · intro hd
    have hs := Int.natAbs_eq ((a : Int)+b-N)
    have hz := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd (by
      rw [Int.natAbs_natCast]; rcases hs with h | h <;> omega)
    omega
  · intro he
    rw [show (a : Int)+b-N = 0 by omega]
    exact Int.dvd_zero _

theorem no_wraparound_convolution {N M : Nat} (hM : N-1 ≤ M) (f g : Nat → R) :
    convolution N f g = cyclicConvolution N M f g := by
  apply interior_congr
  intro a ha haN
  apply interior_congr
  intro b hb hbN
  simp only [no_alias hM ha haN hb hbN]

def exponentialSum {M : Nat} (E : AdditivePhase M R) (N : Nat) (f : Nat → R) (k : Int) : R :=
  interior N fun a => f a * E.e (k*a)

/-- The square is an ordinary square. The signed target t is usually -N. -/
def sample {M : Nat} (E : AdditivePhase M R) (N : Nat) (f : Nat → R) (t k : Int) : R :=
  (exponentialSum E N f k)^2 * E.e (k*t)

theorem sample_expand {M : Nat} (E : AdditivePhase M R) (N : Nat) (f : Nat → R) (t k : Int) :
    sample E N f t k = interior N (fun a => interior N (fun b =>
      (f a * f b) * E.e (k*((a : Int)+b+t)))) := by
  unfold sample exponentialSum
  rw [show ∀ x : R, x^2 = x*x by intro x; grind]
  rw [← interior_scale_right, ← interior_scale_right]
  apply interior_congr
  intro a _ _
  rw [← interior_scale, ← interior_scale_right]
  apply interior_congr
  intro b _ _
  rw [Int.mul_add, Int.mul_add, E.add, E.add]
  grind

/-- Raw full-grid discrete circle identity. -/
theorem grid_convolution {N M : Nat} (E : AdditivePhase M R) (hM : N-1 ≤ M) (f : Nat → R) :
    (M : R) * convolution N f f = sum M fun k => sample E N f (-(N : Int)) k := by
  rw [no_wraparound_convolution hM, cyclicConvolution, ← interior_scale]
  simp only [sample_expand, sum_interior]
  apply interior_congr
  intro a _ _
  rw [← interior_scale]
  apply interior_congr
  intro b _ _
  rw [sum_scale, E.full]
  simp only [← Int.sub_eq_add_neg, ← cong_iff]
  split <;> grind

/-- Frequency block at a reduced fraction a/q, with d=M/q. -/
def gridBlock {M : Nat} (E : AdditivePhase M R) (N : Nat) (f : Nat → R) (t : Int)
    (q d : Nat) : R :=
  sum q fun a => if a.Coprime q then sample E N f t ((d : Int)*a) else 0

private theorem gcd_fiber {d q : Nat} (hd : 0 < d) (F : Nat → R) :
    sum (d*q) (fun k => if k.gcd (d*q) = d then F k else 0) =
    sum q (fun a => if a.Coprime q then F (d*a) else 0) := by
  let G := fun k : Nat => if k.gcd (d*q) = d then F k else 0
  calc
    _ = sum (d*q) (fun k => if d ∣ k then G k else 0) := by
      apply sum_congr
      intro k _
      by_cases h : k.gcd (d*q) = d
      · have hk := Nat.gcd_dvd_left k (d*q)
        rw [h] at hk
        simp [G,h,hk]
      · simp [G,h]
    _ = sum q (fun a => G (d*a)) := sum_multiples hd q G
    _ = _ := by
      apply sum_congr
      intro a _
      have he : (d*a).gcd (d*q) = d ↔ a.Coprime q := by
        rw [Nat.gcd_mul_left]
        change d * a.gcd q = d ↔ a.gcd q = 1
        exact ⟨fun h => Nat.eq_of_mul_eq_mul_left hd (h.trans (Nat.mul_one d).symm),
          fun h => by rw [h,Nat.mul_one]⟩
      simp only [G,he]

/-- Partition any function of k by the unique reduced form of k/M, including 0/1. -/
theorem denominator_partition {M : Nat} (hM : 0 < M) (F : Nat → R) :
    sum M F = divisorSum M (fun q d => sum q (fun a =>
      if a.Coprime q then F (d*a) else 0)) := by
  calc
    _ = sum M (fun k => divisorSum M (fun d _ => if d = k.gcd M then F k else 0)) := by
      apply sum_congr
      intro k _
      let g := k.gcd M
      have hg : 0 < g ∧ g ∣ M := ⟨Nat.gcd_pos_of_pos_right k hM, Nat.gcd_dvd_right ..⟩
      have hlt : g < M+1 := by have := Nat.le_of_dvd hM hg.2; omega
      unfold divisorSum
      symm
      apply Eq.trans _ ((sum_single (M+1) g (F k)).trans (ite_eq_left hlt))
      apply sum_congr
      intro d _
      by_cases h : d = g
      · subst d; simp [g] at hg ⊢; simp_all [g]
      · change (if 0 < d ∧ d ∣ M then (if d = g then F k else 0) else 0) = _
        simp [h]
    _ = divisorSum M (fun d _ => sum M (fun k => if d = k.gcd M then F k else 0)) :=
      (divisor_sum_exchange ..).symm
    _ = divisorSum M (fun d q => sum q (fun a => if a.Coprime q then F (d*a) else 0)) := by
      apply divisor_congr hM
      intro d q hd _ he
      subst M
      simpa only [eq_comm (a := d)] using gcd_fiber hd (q := q) F
    _ = _ := divisor_flip hM _

theorem discrete_circle_goldbach_identity {N M : Nat} (E : AdditivePhase M R)
    (hM : N-1 ≤ M) (f : Nat → R) :
    (M : R) * convolution N f f = divisorSum M (gridBlock E N f (-(N : Int))) := by
  rw [grid_convolution E hM, denominator_partition E.positive]
  simp only [Int.natCast_mul]
  rfl

theorem shifted_modulus_phase_reciprocity {N r : Nat} (E : AdditivePhase (N+r) R) (k : Int) :
    E.e (k * -(N : Int)) = E.e (k * (r : Int)) := by
  apply E.periodic
  apply cong_iff.mpr
  exact ⟨-k,by rw [Int.natCast_add]; grind⟩

theorem shifted_grid {N r : Nat} (E : AdditivePhase (N+r) R) (f : Nat → R) :
    ((N+r : Nat) : R) * convolution N f f = sum (N+r) (fun k => sample E N f r k) := by
  rw [grid_convolution E (by omega : N-1 ≤ N+r)]
  simp only [sample, shifted_modulus_phase_reciprocity E]

end TrackY5
