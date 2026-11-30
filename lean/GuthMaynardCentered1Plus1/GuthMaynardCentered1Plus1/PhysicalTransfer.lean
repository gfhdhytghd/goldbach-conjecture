import GuthMaynardCentered1Plus1.Concentration
import GuthMaynardCentered1Plus1.Minorant

namespace AH3
open Std Lean.Grind GuthMaynardCentered1Plus1
attribute [local instance] Semiring.natCast Ring.intCast
variable {K : Type} [Field K] [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]

def physical (x : Nat) (mult : K) (q : Nat) := mult*((weight x q : Int):K)
def modelCoefficient : K := ((Grid.unit-Grid.Certificate.grid.value : Nat):K)/(((2:Nat):K)*(Grid.unit:K))

theorem coefficient_positive : 0<(modelCoefficient:K) := by
  have p := OrderedRing.pos_natCast_of_pos (R:=K) Grid.unit (by decide)
  have p2 := OrderedRing.pos_natCast_of_pos (R:=K) 2 (by decide)
  have inv := Field.IsOrdered.inv_pos_iff.mpr (OrderedRing.mul_pos p2 p)
  unfold modelCoefficient
  rw [Field.div_eq_mul_inv]
  exact OrderedRing.mul_pos (OrderedRing.pos_natCast_of_pos (R:=K) _
    (Nat.sub_pos_of_lt Grid.Certificate.positive_budget)) inv

theorem coefficient_nonnegative : 0≤(modelCoefficient:K) := Std.le_of_lt coefficient_positive

theorem physical_minorant (x q : Nat) (mult : K) (w : Nat→K) (nn : 0≤mult)
    (bound : Prime q → mult≤w q) : physical x mult q≤primeWeight w q := by
  have wt := weight_le_prime x q
  by_cases prime : Prime q
  · simp only [primeIndicator,prime,↓reduceIte] at wt
    have nonneg := OrderedRing.nonneg_intCast_of_nonneg (R:=K) (1-weight x q) (by omega)
    rw [Ring.intCast_sub,Ring.intCast_one] at nonneg
    have upper := OrderedRing.mul_le_mul_of_nonneg_left (show ((weight x q : Int):K)≤1 by grind) nn
    simp only [physical,primeWeight,prime,↓reduceIte]
    rw [Semiring.mul_one] at upper
    exact Std.le_trans upper (bound prime)
  · simp only [primeIndicator,prime,↓reduceIte] at wt
    have nz := OrderedRing.nonpos_intCast_of_nonpos (R:=K) _ wt
    have upper := OrderedRing.mul_le_mul_of_nonneg_left nz nn
    simpa only [physical,primeWeight,prime,↓reduceIte,Semiring.mul_zero] using upper

/-- Finite centered transfer for this exact signed arithmetic weight and this
certificate's fixed density. The AP and Fourier estimates have explicit types. -/
theorem centered_from_certificate {odds : Factors} (u h H start count t m Q b : Nat) (pr : Factors) (rows : List Factors)
    (x : Nat) (a w : Nat → K) (mult d delta C norm B eps cap z : K)
    (hu : 2*h≤u) (hh : 3*h≤H) (even : t%2=0) (order : odds.Pairwise (·<·))
    (above : ∀ p∈odds, 2<p) (cp : (2::odds).Pairwise Nat.Coprime)
    (st : start%(2::odds).prod=t%(2::odds).prod)
    (tile : ∀ n∈samples start (2::odds).prod count, u<n ∧ n≤u+h)
    (unit : ∀ i∈primesLeft u h, unitAt (2::odds) i=true) (fam : Family (2::odds).prod rows)
    (nd : pr.Nodup) (rn : rows.Nodup) (big : ∀ p∈pr, 3≤p)
    (shape : ∀ s∈rows, s.Sublist pr ∧ s≠[] ∧ s.prod≤Q)
    (bpos : 0<b) (inc : pr.Pairwise (·<·)) (large : ∀ p∈pr, b+1<p)
    (momentSize : 16*((2*m:Nat):K)*z^2≤(b:K))
    (sand : Sandwich (2::odds) t rows (primesLeft u h) a norm delta C)
    (hz : 1≤z) (hC : 0≤C) (hd : 0≤d) (margin : 2*d≤delta) (he : 0<eps) (gap : 2*eps≤modelCoefficient*d)
    (positive : 0≤mult) (logFloor : ∀ q∈right u h, Prime q → mult≤w q)
    (pairCap : ∀ n∈samples start (2::odds).prod count, ∀ p∈primesLeft u h,
      Prime (n-p) → a p*w (n-p)≤cap)
    (g : ArcGrid (primesLeft u h) (right u h) (fun q => physical x mult q-modelWeight (2::odds) rows modelCoefficient q) B)
    (outputs : samples start (2::odds).prod count ⊆ g.output) :
    ∃ modelBad fourierBad : List Nat,
      z^(2*m)*((modelBad.length:K)*d^(2*m)) ≤ concentrationCost rows.length count (2*m) Q z C ∧
      (fourierBad.length:K)*eps^2 ≤ B^2*sumOn (primesLeft u h) (fun p => (a p)^2) ∧
      ∀ n∈samples start (2::odds).prod count, n∉modelBad → n∉fourierBad →
        eps ≤ ((pairs u h n).length:K)*cap ∧
        ∃ p q, Prime p ∧ Prime q ∧ n=p+q ∧ centered n H p ∧ centered n H q := by
  exact centered_concentration u h H start count t m Q b pr rows a w (physical x mult)
    modelCoefficient d delta C norm B eps cap z hu hh even order above cp st tile unit fam nd rn
    big shape bpos inc large momentSize sand hz hC hd margin coefficient_nonnegative he gap
    (fun q mem => physical_minorant x q mult w positive (logFloor q mem)) pairCap g outputs

end AH3
