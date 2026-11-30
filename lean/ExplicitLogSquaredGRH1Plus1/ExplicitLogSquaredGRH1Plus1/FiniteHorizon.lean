import ExplicitLogSquaredGRH1Plus1.ShortTotals
import Init.Grind.FieldNormNum

namespace ExplicitLogSquaredGRH1Plus1
open Std Lean.Grind Field.NormNum
attribute [local instance] Semiring.natCast Ring.intCast

namespace Horizon

def logMax : Rat := 48988727/1000000
def logDrop : Rat := 38474378/100000000
def slope : Rat := logDrop/logMax
def segment : Rat := 8502741/10000000
def ratio : Rat := 33/40

/-- If log X ≤ logMax, one block subtracts at least slope * log X. -/
def logRatio : Nat → Rat
  | 0 => 1
  | n+1 => logRatio n - slope

def cost (j : Nat) : Rat := segment * ratio^j * (logRatio j)^3 * logMax

def accumulated : Nat → Rat
  | 0 => 0
  | n+1 => accumulated n + cost n

theorem certificate :
    0 < slope ∧ slope*logMax = logDrop ∧
    (∀ j : Fin 16, 0 ≤ logRatio j.val ∧ 0 ≤ cost j.val) ∧
    accumulated 16 < 207182/1000 := by decide +kernel

end Horizon

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
local notation "ι" => (ofRat (α := R))

private theorem rational_le {a b : Rat} (h : a ≤ b) : (ι a : R) ≤ ι b := by
  have hn := OrderedRing.nonneg_intCast_of_nonneg (R := R) _
    (Rat.num_nonneg.mpr ((Rat.le_iff_sub_nonneg a b).mp h))
  have hd := OrderedRing.natCast_nonneg (R := R) (a := (b-a).den)
  have nonnegative : (0:R) ≤ ι (b-a) := by
    unfold ofRat
    rw [Field.div_eq_mul_inv]
    exact OrderedRing.mul_nonneg hn (Field.IsOrdered.inv_nonneg_iff.mpr hd)
  rw [ofRat_sub] at nonnegative
  grind

private theorem scalar_cube {a b : R} (hn : 0 ≤ a) (h : a ≤ b) : a^3 ≤ b^3 := by
  have ab := OrderedRing.mul_nonneg hn (Std.le_trans hn h)
  have a2 := OrderedRing.sq_nonneg (a := a)
  have b2 := OrderedRing.sq_nonneg (a := b)
  have := OrderedRing.mul_nonneg (a := b-a) (b := b^2+b*a+a^2) (by grind) (by grind)
  grind

private theorem scale_root (s : Scales R) {x : R} (hx : 0 < x) :
    s.root ((1089/1600)*x) = (33/40)*s.root x := by
  have p := OrderedRing.mul_pos (by grind : (0:R) < 1089/1600) hx
  have a := s.root_nonneg (Preorder.le_of_lt hx)
  have b := s.root_nonneg (Preorder.le_of_lt p)
  have aa := s.root_sq (Preorder.le_of_lt hx)
  have bb := s.root_sq (Preorder.le_of_lt p)
  have r := OrderedRing.mul_nonneg (by grind : (0:R) ≤ 33/40) a
  have eq : (s.root ((1089/1600)*x) - (33/40)*s.root x) *
      (s.root ((1089/1600)*x) + (33/40)*s.root x) = 0 := by grind
  rcases Field.of_mul_eq_zero eq with h | h <;> grind

/-- All real cutoffs through cut*(40/33)^32. The logarithm brackets concern
only two fixed real numbers. The counting input is the cubic segment bound. -/
theorem global_sixteen_segments (s : Scales R) (cut : R) (hcut : 4 ≤ cut)
    (l4 : 1 ≤ s.log 4)
    (log_mul : ∀ {a b}, 0 < a → 0 < b → s.log (a*b) = s.log a + s.log b)
    (top : s.log (((1600/1089 : R)^16)*cut) ≤ ι Horizon.logMax)
    (drop : s.log (1089/1600) ≤ -(ι Horizon.logDrop))
    (checked : total s cut = 0)
    (segment : ∀ y, cut < y →
      10000000*((total s y : R) - (total s ((1089/1600)*y) : R)) ≤
        8502741*s.root y*(s.log y)^3)
    (X : R) (hx : 4 ≤ X) (hi : X ≤ ((1600/1089 : R)^16)*cut) :
    1000*(total s X : R) ≤ 207182*s.root X*(s.log X)^2 := by
  have cz : ι (0 : Rat) = 0 := (ofNat_eq (α := R) 0).symm
  have co : ι (1 : Rat) = 1 := (ofNat_eq (α := R) 1).symm
  have cr : ι Horizon.ratio = 33/40 := by
    unfold Horizon.ratio
    rw [ofRat_div]
    congr 1
    · exact (ofNat_eq (α := R) 33).symm
    · exact (ofNat_eq (α := R) 40).symm
  have cs : ι Horizon.segment = 8502741/10000000 := by
    unfold Horizon.segment
    rw [ofRat_div]
    congr 1
    · exact (ofNat_eq (α := R) 8502741).symm
    · exact (ofNat_eq (α := R) 10000000).symm
  obtain ⟨slopePos, slopeEq, range, last⟩ := Horizon.certificate
  have slopeNonneg := rational_le (R := R) (Rat.le_of_lt slopePos)
  rw [cz] at slopeNonneg
  have slopeExact := congrArg (ofRat (α := R)) slopeEq
  rw [ofRat_mul] at slopeExact
  have hxPos : 0 < X := by grind
  have positiveLog := s.log_mono (a := 4) (by grind) hx
  have maxLog := Std.le_trans (s.log_mono hxPos hi) top
  have shrink := OrderedRing.mul_le_mul_of_nonneg_left maxLog slopeNonneg
  have rootX := s.root_nonneg (Preorder.le_of_lt hxPos)
  have sqL := OrderedRing.sq_nonneg (a := s.log X)
  let weight := s.root X*(s.log X)^2
  have hweight : 0 ≤ weight := OrderedRing.mul_nonneg rootX sqL
  let y := fun j : Nat => ((1089/1600 : R)^j)*X
  have atZero : y 0 = X := by simp [y, Semiring.pow_zero, Semiring.one_mul]
  have next (j : Nat) : y (j+1) = (1089/1600)*y j := by
    simp only [y, Semiring.pow_succ]
    grind
  have quarter : (0:R) < 1089/1600 := by grind
  have data (j : Nat) : 0 < y j ∧
      s.root (y j) = ι (Horizon.ratio^j)*s.root X ∧
      s.log (y j) ≤ ι (Horizon.logRatio j)*s.log X := by
    induction j with
    | zero =>
      simp only [atZero, Rat.pow_zero, Horizon.logRatio, co, Semiring.one_mul]
      exact ⟨hxPos, trivial, Std.le_refl _⟩
    | succ j ih =>
      obtain ⟨positive, root, log⟩ := ih
      rw [next]
      have py := OrderedRing.mul_pos quarter positive
      have rootStep := scale_root s positive
      refine ⟨py, ?_, ?_⟩
      · rw [Rat.pow_succ, ofRat_mul, cr, rootStep, root]
        grind
      · rw [log_mul quarter positive, Horizon.logRatio, ofRat_sub]
        grind
  have increment (j : Nat) (hj : j < 16) :
      (total s (y j) : R) - (total s (y (j+1)) : R) ≤ ι (Horizon.cost j)*weight := by
    have nonneg := rational_le (R := R) (range ⟨j,hj⟩).2
    rw [cz] at nonneg
    by_cases first : y j ≤ cut
    · have cnt := count_mono (s.floor_mono first)
      change total s (y j) ≤ total s cut at cnt
      rw [checked] at cnt
      rw [show total s (y j) = 0 by omega, Semiring.natCast_zero]
      have pos := OrderedRing.natCast_nonneg (R := R) (a := total s (y (j+1)))
      have := OrderedRing.mul_nonneg nonneg hweight
      grind
    · obtain ⟨yj, root, log⟩ := data j
      have logY := s.log_mono (a := 4) (by grind) (by grind : 4 ≤ y j)
      have cubes := scalar_cube (by grind : 0 ≤ s.log (y j)) log
      have posRoot := s.root_nonneg (Preorder.le_of_lt yj)
      have prime := segment (y j) (by grind)
      rw [← next j] at prime
      have bounded := OrderedRing.mul_le_mul_of_nonneg_left cubes posRoot
      have factor := rational_le (R := R) (range ⟨j,hj⟩).1
      rw [cz] at factor
      have factor3 := OrderedRing.mul_nonneg (OrderedRing.sq_nonneg
        (a := ι (Horizon.logRatio j))) factor
      have prod := OrderedRing.mul_nonneg posRoot (OrderedRing.mul_nonneg factor3 sqL)
      have replaceLog := OrderedRing.mul_le_mul_of_nonneg_left maxLog prod
      unfold Horizon.cost
      simp only [ofRat_mul, ofRat_npow (Horizon.logRatio j), cs]
      dsimp [weight]
      rw [root] at prime bounded replaceLog
      clear log_mul segment next data
      grind
  have telescope (m : Nat) (hm : m ≤ 16) :
      (total s X : R) - (total s (y m) : R) ≤ ι (Horizon.accumulated m)*weight := by
    induction m with
    | zero => rw [atZero, Horizon.accumulated, cz]; grind
    | succ i ih =>
      have previous := ih (by omega)
      have step := increment i (by omega)
      rw [Horizon.accumulated, ofRat_add]
      grind
  have endBound := telescope 16 (by decide)
  have ypos : (0:R) ≤ (1089/1600)^16 := by grind
  have small := OrderedRing.mul_le_mul_of_nonneg_left hi ypos
  have endY : y 16 ≤ cut := by dsimp [y]; grind
  have lastCnt := count_mono (s.floor_mono endY)
  change total s (y 16) ≤ total s cut at lastCnt
  rw [checked] at lastCnt
  rw [show total s (y 16) = 0 by omega, Semiring.natCast_zero] at endBound
  have endCap := rational_le (R := R) (Rat.le_of_lt last)
  have limit : ι (207182/1000 : Rat) = 207182/1000 := by
    rw [ofRat_div]
    congr 1
    · exact (ofNat_eq (α := R) 207182).symm
    · exact (ofNat_eq (α := R) 1000).symm
  rw [limit] at endCap
  have room := OrderedRing.mul_le_mul_of_nonneg_right endCap hweight
  dsimp [weight] at endBound room
  grind

end ExplicitLogSquaredGRH1Plus1
