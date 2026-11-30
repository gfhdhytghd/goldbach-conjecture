import SqrtLogGamma0UncondMoment1Plus1.Centered
import SqrtLogGamma0UncondMoment1Plus1.Ledger
import SqrtLogGamma0UncondMoment1Plus1.Residues

namespace AO5
open Std Lean.Grind TrackQ Dispersion AH1 AH1.Ledger AH4 AI2 AN5.Residues
attribute [local instance] Semiring.natCast Ring.intCast

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

/-- The elementary exponential interface needed over an arbitrary ordered field.
The real analytic instantiation is exp, h(N)=log(N)/log(log(N)). -/
structure ExpModel (R : Type) [Field R] [LE R] [LT R] where
  E : R → R
  add : ∀ x y, E (x+y) = E x * E y
  zero : E 0 = 1
  pos : ∀ x, 0 < E x
  mono : ∀ {x y}, x ≤ y → E x ≤ E y
  small : ∀ r : R, 0 < r → ∃ x, E (-x) < r

def Diverges (h : Nat → R) := ∀ t : R, ∃ n₀, ∀ n ≥ n₀, t ≤ h n

theorem ratio_identity (e : ExpModel R) (A C h : R) :
    e.E (C*h) / e.E (A*h/2) = e.E (-(A/2-C)*h) := by
  have eqn := e.add (-(A/2-C)*h) (A*h/2)
  rw [show -(A/2-C)*h+A*h/2=C*h by grind only] at eqn
  have nz : e.E (A*h/2) ≠ 0 := by have := e.pos (A*h/2); grind only
  rw [eqn, Field.div_eq_mul_inv, Semiring.mul_assoc, Field.mul_inv_cancel nz, Semiring.mul_one]

theorem ratio_vanishes (e : ExpModel R) {h : Nat → R} (growth : Diverges h)
    {A C : R} (gap : 0 < A/2-C) : ∀ r : R, 0 < r →
    ∃ n₀, ∀ n ≥ n₀, e.E (C*h n) / e.E (A*h n/2) < r := by
  intro r hr
  obtain ⟨t, ht⟩ := e.small r hr
  obtain ⟨start, large⟩ := growth (t/(A/2-C))
  refine ⟨start, fun n hn => ?_⟩
  have g := OrderedRing.mul_le_mul_of_nonneg_right (large n hn) (Std.le_of_lt gap)
  have nz : A/2-C ≠ 0 := by grind only
  rw [Field.div_mul_cancel nz] at g
  rw [ratio_identity]
  exact Std.lt_of_le_of_lt (e.mono (show -(A/2-C)*h n ≤ -t by grind only)) ht

noncomputable def expLow (e : ExpModel R) (A : R) (h : Nat → R) (n ell : Nat) : R := by
  classical
  exact if (ell:R) < e.E (A*h n) then 1 else 0

variable [IsCharP R 0]

/-- The true level is tested directly against E(A*h(n)). The high price,
physical matching and low margin refer to exactly complementary weights. -/
theorem eventual_subpoly (e : ExpModel R) (h : Nat → R) (growth : Diverges h)
    (A C₀ r K ξ : R) (gap : 0 < A/2-C₀) (hr : 0 < r) (hK : 0 < K)
    (start : Nat) (l : PrimeLog R) (C : TwinProduct R) (x : (n : Nat) → Target R n)
    (a : (n : Nat) → Matched (x n)) (rows : Nat → List (MeanPacket R)) (cost oc : Nat → R)
    (physical : ∀ n ≥ start, 2 ∣ n → PhysicalInput l C (x n) (cost n))
    (support : ∀ n ≥ start, 2 ∣ n → ∀ p ∈ rows n, p.m^16 ≤ n^5 → 1 < p.l)
    (outer : ∀ n ≥ start, 2 ∣ n → (a n).prefixCost ≤ oc n)
    (price : ∀ n ≥ start, 2 ∣ n →
      -(n:R)*(K*(e.E (C₀*h n)/e.E (A*h n/2))) ≤
        centered n (a n).inner (rows n) (fun ell => 1-expLow e A h n ell))
    (reserve : ∀ n ≥ start, 2 ∣ n →
      stripCap l (x n).W n + cost n + (oc n + (n:R)*r) < ξ*mainTerm C (x n))
    (margin : ∀ n ≥ start, 2 ∣ n → -(1-ξ)*mainTerm C (x n) ≤
      centered n (a n).inner (rows n) (expLow e A h n)) :
    ∃ n₀, ∀ n ≥ n₀, 2 ∣ n → ∃ p₁ p₂ : Nat, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ p₁+p₂=n := by
  have rk : 0 < r/K := by
    rw [Field.div_eq_mul_inv]; exact OrderedRing.mul_pos hr (Field.IsOrdered.inv_pos_iff.mpr hK)
  obtain ⟨threshold,hh⟩ := ratio_vanishes e growth gap (r/K) rk
  refine ⟨max 6 (max start threshold),fun n hn he => ?_⟩
  have hs : start ≤ n := by omega
  have top := hh n (by omega)
  have multi := OrderedRing.mul_le_mul_of_nonneg_right (Std.le_of_lt top) (Std.le_of_lt hK)
  have nz : K ≠ 0 := by grind only
  rw [Field.div_mul_cancel nz] at multi
  have nn : (0:R) ≤ (n:R) := OrderedRing.natCast_nonneg
  have bound := OrderedRing.mul_le_mul_of_nonneg_left multi nn
  apply pair_of_centered (expLow e A h n) (a n) (rows n) (by omega) he
    (physical n hs he) (support n hs he) (outer n hs he) _ (reserve n hs he) (margin n hs he)
  have hprice := price n hs he
  grind only

omit [IsCharP R 0] in
theorem centered_energy {I : Nat} (all low high : Nat → R) (cap budget : R)
    (split : ∀ i < I, all i = low i + high i) (total : energy I all ≤ budget)
    (pointwise : ∀ i < I, (high i)^2 ≤ cap^2) :
    energy I low ≤ 2*(budget+(I:R)*cap^2) := by
  have bound := sum_mono (n := I) pointwise
  rw [sum_const] at bound
  have he := low_energy split
  change energy I high ≤ _ at bound
  grind only

omit [IsCharP R 0] in
/-- root^128=Y in the application. A signed test of size root^281 on Y
targets forces energy of order root^434 = Y^(217/64). -/
theorem probe_217 {I : Nat} {f w : Nat → R} {root c B : R}
    (pos : 0 < root) (hc : 0 ≤ c) (signal : c*root^281 ≤ probe I f w)
    (cap : energy I w ≤ B*root^128) : c^2*root^434 ≤ B*energy I f := by
  have positive (k : Nat) : 0 < root^k := by
    induction k with
    | zero => rw [Semiring.pow_zero]; exact OrderedRing.zero_lt_one
    | succ k ih => rw [Semiring.pow_succ]; exact OrderedRing.mul_pos ih pos
  have rp := positive 128
  have r281 := positive 281
  have non := OrderedRing.mul_nonneg hc (Std.le_of_lt r281)
  have h₁ := OrderedRing.mul_le_mul_of_nonneg_left signal non
  have h₂ := OrderedRing.mul_le_mul_of_nonneg_right signal (Std.le_trans non signal)
  have h₃ := probe_lower I f w
  have h₄ := OrderedRing.mul_le_mul_of_nonneg_left cap
    (sum_nonneg (n := I) (fun i _ => OrderedRing.sq_nonneg (a := f i)))
  change energy I f*energy I w ≤ energy I f*(B*root^128) at h₄
  apply (Field.IsOrdered.mul_le_mul_iff_of_pos_right rp).mp
  have powers : root^281 * root^281 = root^434 * root^128 := by
    simp only [← Semiring.pow_add]
  grind only

end AO5
