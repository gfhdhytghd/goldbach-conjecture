import RamanujanFourier1Plus1.Basic

/-! Primitive sums descend to integer Ramanujan kernels. This permits addition across
moduli without identifying elements of different cyclotomic rings. -/
namespace TrackY5
open Lean.Grind Dirichlet
attribute [local instance] Semiring.natCast Ring.intCast

variable {R : Type} [CommRing R]

def kernelBlock (N q : Nat) (f : Nat → R) (t : Int) : R :=
  interior N fun a => interior N fun b => (f a * f b) * (ramInt q ((a : Int)+b+t) : R)

theorem primitive_block_eq_kernel {q : Nat} (E : AdditivePhase q R) (N : Nat) (f : Nat → R)
    (t : Int) : (sum q fun k => if k.Coprime q then sample E N f t k else 0) =
    kernelBlock N q f t := by
  have expand (k : Nat) :
      (if k.Coprime q then sample E N f t k else 0) =
      interior N (fun a => interior N (fun b => if k.Coprime q then
        (f a * f b) * E.e ((k : Int)*((a : Int)+b+t)) else 0)) := by
    by_cases h : k.Coprime q
    · simp only [ite_eq_left h, sample_expand]
    · simp [h, interior]
  simp only [expand, sum_interior, kernelBlock]
  apply interior_congr
  intro a _ _
  apply interior_congr
  intro b _ _
  rw [← kluyver_integer E, ramanujan, ← sum_scale]
  apply sum_congr
  intro k _
  split <;> grind

theorem grid_block_eq_kernel {M q d : Nat} (E : AdditivePhase M R) (hdq : d*q = M)
    (N : Nat) (f : Nat → R) (t : Int) :
    gridBlock E N f t q d = kernelBlock N q f t := by
  rw [← primitive_block_eq_kernel (E.restrict d q hdq)]
  apply sum_congr
  intro k _
  simp only [sample, exponentialSum, AdditivePhase.restrict, Int.mul_assoc]

/-- The scalar identity over any coefficient ring, even when it contains no primitive root. -/
theorem scalar_circle {N M : Nat} (hMp : 0 < M) (hM : N-1 ≤ M) (f : Nat → R) :
    (M : R) * convolution N f f =
    divisorSum M (fun q _ => kernelBlock N q f (-(N : Int))) := by
  unfold kernelBlock interior
  rw [divisor_sum_exchange]
  rw [no_wraparound_convolution hM, cyclicConvolution, interior, ← sum_scale]
  apply sum_congr
  intro i _
  rw [divisor_sum_exchange, interior, ← sum_scale]
  apply sum_congr
  intro j _
  let u : Int := (↑(i+1) : Int) + ↑(j+1) - ↑N
  have castTrace : divisorSum M (fun q _ => (ramInt q u : R)) =
      (if (M : Int) ∣ u then (M : R) else 0) := by
    have hc := congrArg (Int.cast (R := R)) (trace_partition hMp u)
    unfold divisorSum at hc ⊢
    rw [cast_sum] at hc
    calc
      _ = sum (M+1) (fun q => ((if 0 < q ∧ q ∣ M then ramInt q u else 0 : Int) : R)) := by
        apply sum_congr
        intro q _
        split <;> simp [Ring.intCast_zero]
      _ = _ := hc.trans (by split <;> simp [Ring.intCast_natCast, Ring.intCast_zero])
  have factor (c : R) : divisorSum M (fun q _ => c * (ramInt q u : R)) =
      c * divisorSum M (fun q _ => (ramInt q u : R)) := by
    unfold divisorSum
    rw [← sum_scale]
    apply sum_congr
    intro q _
    split <;> grind
  change _ = divisorSum M (fun q _ => _ * (ramInt q u : R))
  rw [factor,castTrace]
  change (M : R) * (if Cong M ((↑(i+1) : Int) + ↑(j+1)) N then _ else _) = _
  have equiv : Cong M ((↑(i+1) : Int) + ↑(j+1)) N ↔ (M : Int) ∣ u := cong_iff
  simp only [equiv]
  split <;> grind

def mass (N H : Nat) : Int := sum (H+1) fun r => ((N+r : Nat) : Int)

theorem twice_mass (N H : Nat) :
    2 * mass N H = ((H : Int)+1) * (2*(N : Int)+H) := by
  induction H with
  | zero => simp [mass,sum]
  | succ H ih =>
    change 2 * (mass N H + ((N+(H+1) : Nat) : Int)) = _
    simp only [Int.natCast_add,Int.natCast_succ]
    grind

/-- Every phase in this family takes values in the same ring; only the finite window is needed. -/
theorem shifted_modulus_averaged_identity (N H : Nat) (f : Nat → R)
    (E : ∀ r, r ≤ H → AdditivePhase (N+r) R) :
    (mass N H : R) * convolution N f f =
      sum (H+1) (fun r => if h : r ≤ H then sum (N+r) (fun k => sample (E r h) N f r k)
                           else 0) := by
  simp only [mass,cast_sum,Ring.intCast_natCast,← sum_scale_right]
  apply sum_congr
  intro r hr
  have h : r ≤ H := by omega
  simp only [dite_eq_left h]
  exact shifted_grid (E r h) f

/-- Part of the signed average on a selectable set of grid nodes. -/
def shiftedPortion (N H : Nat) (f : Nat → R) (E : ∀ r, r ≤ H → AdditivePhase (N+r) R)
    (keep : Nat → Nat → Bool) : R :=
  sum (H+1) fun r => if h : r ≤ H then sum (N+r) (fun k =>
    if keep r k then sample (E r h) N f r k else 0) else 0

theorem shifted_major_minor_identity (N H : Nat) (f : Nat → R)
    (E : ∀ r, r ≤ H → AdditivePhase (N+r) R) (major : Nat → Nat → Bool) :
    (mass N H : R) * convolution N f f =
      shiftedPortion N H f E major + shiftedPortion N H f E (fun r k => !(major r k)) := by
  rw [shifted_modulus_averaged_identity N H f E]
  unfold shiftedPortion
  rw [← sum_add]
  apply sum_congr
  intro r hr
  simp only [dite_eq_left (show r ≤ H by omega)]
  rw [← sum_add]
  apply sum_congr
  intro k _
  have choose (b : Bool) (z : R) : z = (if b then z else 0) + (if !b then z else 0) := by
    cases b <;> simp <;> grind
  exact choose (major r k) _

/-- A concrete common period for the finite family, including H=0. -/
def commonPeriod (N : Nat) : Nat → Nat
  | 0 => N
  | H+1 => commonPeriod N H * (N+(H+1))

theorem commonPeriod_pos {N : Nat} (hN : 0 < N) (H : Nat) : 0 < commonPeriod N H := by
  induction H with
  | zero => exact hN
  | succ H ih => exact Nat.mul_pos ih (by omega)

theorem dvd_commonPeriod {N H r : Nat} (hr : r ≤ H) : N+r ∣ commonPeriod N H := by
  induction H with
  | zero =>
    have h : r = 0 := by omega
    simp [h, commonPeriod]
  | succ H ih =>
    by_cases h : r = H+1
    · subst r; exact Nat.dvd_mul_left ..
    · exact Nat.dvd_trans (ih (by omega)) (Nat.dvd_mul_right ..)

noncomputable def commonPhase {N : Nat} (hN : 0 < N) (H r : Nat) (hr : r ≤ H) :
    AdditivePhase (N+r) (Cyclotomic.Integers (commonPeriod N H)) :=
  (Cyclotomic.phase _ (commonPeriod_pos hN H)).restrict _ _ (Nat.div_mul_cancel (dvd_commonPeriod hr))

theorem cyclotomic_shifted_average {N : Nat} (hN : 0 < N) (H : Nat)
    (f : Nat → Cyclotomic.Integers (commonPeriod N H)) :
    (mass N H : Cyclotomic.Integers (commonPeriod N H)) * convolution N f f =
      sum (H+1) (fun r => if h : r ≤ H then
        sum (N+r) (fun k => sample (commonPhase hN H r h) N f r k) else 0) :=
  shifted_modulus_averaged_identity N H f (commonPhase hN H)

def modulusWeight (N H q : Nat) : Int := sum (H+1) fun r => if q ∣ N+r then 1 else 0

theorem modulusWeight_floor {N : Nat} (hN : 0 < N) (H q : Nat) :
    modulusWeight N H q = (((N+H)/q : Nat) : Int) - (((N-1)/q : Nat) : Int) := by
  induction H with
  | zero =>
    have he := Nat.succ_div (a := N-1) (b := q)
    rw [show N-1+1 = N by omega] at he
    simp only [modulusWeight,sum,Nat.add_zero,Int.zero_add]
    split <;> rename_i h <;> simp [h] at he <;> omega
  | succ H ih =>
    change modulusWeight N H q + (if q ∣ N+(H+1) then 1 else 0) = _
    rw [ih, ← Nat.add_assoc, Nat.succ_div]
    split <;> simp_all <;> omega

def averagedSpectrum (N H : Nat) (f : Nat → R) : R :=
  sum (N+H+1) fun q => if 0 < q then
    (modulusWeight N H q : R) * kernelBlock N q f (-(N : Int)) else 0

/-- Regrouping the average gives the exact floor-difference weight for each denominator. -/
theorem weighted_denominator_average {N : Nat} (hN : 0 < N) (H : Nat) (f : Nat → R) :
    (mass N H : R) * convolution N f f = averagedSpectrum N H f := by
  let B := fun q => kernelBlock N q f (-(N : Int))
  have oneMod (r : Nat) (hr : r < H+1) :
      ((N+r : Nat) : R) * convolution N f f = sum (N+H+1) (fun q =>
        if 0 < q ∧ q ∣ N+r then B q else 0) := by
    rw [scalar_circle (by omega : 0 < N+r) (by omega)]
    symm
    apply sum_extend _ (by omega : N+r+1 ≤ N+H+1)
    intro q hq _
    exact ite_eq_right fun h => by have := Nat.le_of_dvd (by omega : 0 < N+r) h.2; omega
  simp only [mass,cast_sum,Ring.intCast_natCast,← sum_scale_right]
  rw [sum_congr oneMod, sum_swap]
  apply sum_congr
  intro q _
  by_cases hq : 0 < q
  · change _ = if 0 < q then _ else _
    rw [ite_eq_left hq]
    simp only [modulusWeight,cast_sum,← sum_scale_right,hq,true_and]
    apply sum_congr
    intro r _
    split <;> simp [B,Ring.intCast_one,Ring.intCast_zero] <;> grind
  · change _ = if 0 < q then _ else _
    simp [hq]

theorem wide_interval_goldbach_identity {N : Nat} (hN : 0 < N) (f : Nat → R) :
    ((3*(N : Int)*(N+1)/2 : Int) : R) * convolution N f f =
      sum (2*N+1) (fun q => if 0 < q then
        (((((2*N)/q : Nat) : Int) - (((N-1)/q : Nat) : Int)) : R) *
          kernelBlock N q f (-(N : Int)) else 0) := by
  have he : 2 * mass N N = 3*(N : Int)*(N+1) := (twice_mass N N).trans (by grind)
  have hm : mass N N = 3*(N : Int)*(N+1)/2 := by omega
  simpa only [hm, averagedSpectrum, modulusWeight_floor hN, ← Nat.two_mul, Ring.intCast_sub] using
    weighted_denominator_average hN N f

end TrackY5
