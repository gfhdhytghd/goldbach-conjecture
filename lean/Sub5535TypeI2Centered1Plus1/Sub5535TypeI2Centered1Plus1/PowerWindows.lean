import Sub5535TypeI2Centered1Plus1.PrimeCounts
import Sub5535TypeI2Centered1Plus1.Parameters

namespace AN3Transfer
open Std Lean.Grind
attribute [local instance] Semiring.natCast
variable {K : Type} [Field K] [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]

/-- The bit length differs from the natural logarithm by a fixed factor at large heights. -/
def logSize (x : Nat) := x.log2+1

/-- Ceiling of H/(M L²). The theorem requires M>0. -/
def representationFloor (x H M : Nat) :=
  let d:=M*(logSize x)^2
  (H+d-1)/d

/-- Every integer width from floor(x^(AN3Data.numerator/AN3Data.denominator)) to floor(x^(n/d)).
A rational upper exponent below one suffices for each fixed real theta<1. -/
def rangeAt (lower den n d x H : Nat) : Prop :=
  0<d ∧ n<d ∧ lower*d≤den*n ∧ x^lower<(H+1)^den ∧ H^d≤x^n

def windowRange := rangeAt AN3Data.numerator AN3Data.denominator

theorem representationFloor_pos {x H M : Nat} (hm : 0<M) (hh : 0<H) :
    0<representationFloor x H M := by
  have one : 0<logSize x := Nat.zero_lt_succ _
  have denominator := Nat.mul_pos hm (Nat.pow_pos one (n:=2))
  unfold representationFloor
  exact Nat.div_pos (by omega) denominator

theorem enough_outside {x H k n : Nat} (hn : x<n ∧ n≤x+H) (even : n%2=0)
    (good : n∉deficient x H k) : k≤(allCentered n H).length := by
  apply Classical.byContradiction
  intro failure
  apply good
  simp only [deficient,List.mem_filter,List.mem_range'_1,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq]
  omega

theorem actual_pair_outside {x H M n : Nat} (hm : 0<M) (hh : 0<H)
    (hn : x<n ∧ n≤x+H) (even : n%2=0) (good : n∉deficient x H (representationFloor x H M)) :
    representationFloor x H M≤(allCentered n H).length ∧ ∃ p q, Nat.Prime p ∧ Nat.Prime q ∧
      n=p+q ∧ (2*(p:Int)-(n:Int)).natAbs≤2*H ∧ (2*(q:Int)-(n:Int)).natAbs≤2*H := by
  have enough := enough_outside hn even good
  have pos := Nat.lt_of_lt_of_le (representationFloor_pos hm hh) enough
  obtain ⟨p,hp⟩ := List.length_pos_iff_exists_mem.mp pos
  exact ⟨enough,p,mem_allCentered.mp hp⟩

/-- Data at one height. The allowance sum is an explicit arithmetic expression
in the one-sided progression and Fourier budgets on the even classes. -/
structure WindowInputs (x H M A C : Nat) (c : K) (nu : Nat→K→Nat→K) where
  odds : Factors
  big : 12≤H
  origin : 2*(H/3)≤x
  stepPos : 0<(2::odds).prod
  order : odds.Pairwise (·<·)
  above : ∀ p∈odds, 2<p
  coprime : (2::odds).Pairwise Nat.Coprime
  modelLimit : Nat→Nat→Nat
  fourierLimit : Nat→Nat→Nat
  slices : ∀ u∈starts x H, ∀ i<(2::odds).prod, (u+1+i)%2=0 →
    SliceInputs odds u (H/3) i (representationFloor x H M) (modelLimit u i) (fourierLimit u i) c nu
  sumBound : ((classIndices x H (2::odds).prod).map
    (fun (u,i) => modelLimit u i+fourierLimit u i)).sum * (logSize x)^A ≤ C*H

def measuredAt (lower den n d : Nat) (c : K) (nu : Nat→K→Nat→K) : Prop :=
  ∃ M>0, ∀ A, ∃ C>0, ∃ x₀, ∀ x≥x₀, ∀ H, rangeAt lower den n d x H → Nonempty (WindowInputs x H M A C c nu)

def centeredAt (lower den n d : Nat) : Prop :=
  ∃ M>0, ∀ A, ∃ C>0, ∃ x₀, ∀ x≥x₀, ∀ H, rangeAt lower den n d x H →
    (deficient x H (representationFloor x H M)).length*(logSize x)^A≤C*H ∧
    ∀ N, x<N → N≤x+H → N%2=0 → N∉deficient x H (representationFloor x H M) →
      representationFloor x H M≤(allCentered N H).length ∧ ∃ p q, Nat.Prime p ∧ Nat.Prime q ∧
        N=p+q ∧ (2*(p:Int)-(N:Int)).natAbs≤2*H ∧ (2*(q:Int)-(N:Int)).natAbs≤2*H

def analyticWindows (n d : Nat) := measuredAt AN3Data.numerator AN3Data.denominator n d (K:=K)
def almostAllCentered := centeredAt AN3Data.numerator AN3Data.denominator

theorem almost_all_from_measured_at {lower den n d : Nat} {c : K} {nu : Nat→K→Nat→K} (hc : 0≤c)
    (source : measuredAt lower den n d c nu)
    (minor : ∀ (u h height : Nat) (mult : K) (w : Nat→K), 0≤mult →
      (∀ q∈right u h, Nat.Prime q → mult≤w q) → ∀ q∈right u h, nu height mult q≤primeWeight w q) :
    centeredAt lower den n d := by
  obtain ⟨M,hm,est⟩ := source
  refine ⟨M,hm,?_⟩
  intro A
  obtain ⟨C,hC,x₀,rows⟩ := est A
  refine ⟨C,hC,x₀,?_⟩
  intro x hx H hw
  obtain ⟨v⟩ := rows x hx H hw
  have small := window_from_slices v.big v.origin v.stepPos v.order v.above v.coprime
    v.modelLimit v.fourierLimit c nu hc v.slices minor
  exact ⟨Nat.le_trans (Nat.mul_le_mul_right _ small) v.sumBound,fun _ a b e g =>
    actual_pair_outside hm (Nat.lt_of_lt_of_le (by decide : 0<12) v.big) ⟨a,b⟩ e g⟩

theorem almost_all_from_measured_windows {n d : Nat} {c : K} {nu : Nat→K→Nat→K} (hc : 0≤c)
    (source : analyticWindows n d c nu)
    (minor : ∀ (u h height : Nat) (mult : K) (w : Nat→K), 0≤mult →
      (∀ q∈right u h, Nat.Prime q → mult≤w q) → ∀ q∈right u h, nu height mult q≤primeWeight w q) :
    almostAllCentered n d := almost_all_from_measured_at hc source minor
end AN3Transfer
