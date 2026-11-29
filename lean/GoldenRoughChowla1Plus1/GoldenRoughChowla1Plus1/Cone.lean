import Std

namespace GoldenRoughChowla1Plus1

section TwoClasses
open Lean.Grind Std
variable {F : Type} [CommRing F] [LE F] [LT F] [IsLinearOrder F]
  [LawfulOrderLT F] [OrderedRing F] [DecidableLE F]

/-- No division is needed, so the same endpoint is a lattice witness on integral data.
    H = (rr-ss)/4, K = (rr+ss)/2, L ≤ ar, rb₂ ≤ U, all in count units. -/
def coneFloor (H K L U : F) : F :=
  let t := if 0 ≤ L-H then L-H else 0
  if t ≤ H+K-U then H+K-U else t

def feasibleTwo (H K L U x y v : F) : Prop :=
  0 ≤ x ∧ 0 ≤ y ∧ 0 ≤ v ∧ y = H ∧ x+v = K ∧ L ≤ x+y ∧ y+v ≤ U

theorem cone_lower {H K L U x y v : F} (h : feasibleTwo H K L U x y v) :
    coneFloor H K L U ≤ x := by
  unfold feasibleTwo at h
  dsimp only [coneFloor]
  split <;> split <;> grind

/-- Construct the minimizing symmetric pair counts (T,H,K-T) from any feasible input. -/
theorem cone_attained {H K L U x y v : F} (h : feasibleTwo H K L U x y v) :
    let T := coneFloor H K L U
    feasibleTwo H K L U T H (K-T) := by
  unfold feasibleTwo at *
  dsimp only [coneFloor]
  split <;> split <;> grind

omit [DecidableLE F] in
theorem cone_data_equivalence (x y v rr ss H K : F)
    (mixed : 4*H = rr-ss) (same : 2*K = rr+ss) :
    (rr = x+2*y+v ∧ ss = x-2*y+v) ↔ (y = H ∧ x+v = K) := by grind

end TwoClasses

/-- The rational sieve bounds can be rounded exactly when pair counts are integers. -/
theorem integer_cone_witness {H K x y v : Int} {L U : Rat}
    (hn : 0 ≤ x ∧ 0 ≤ y ∧ 0 ≤ v) (hh : y = H) (hk : x+v = K)
    (hl : L ≤ ((x+y : Int) : Rat)) (hu : ((y+v : Int) : Rat) ≤ U) :
    let T := coneFloor H K L.ceil U.floor
    T ≤ x ∧ 0 ≤ T ∧ 0 ≤ H ∧ 0 ≤ K-T ∧ L ≤ ((T+H : Int) : Rat) ∧
      ((H+(K-T) : Int) : Rat) ≤ U := by
  have hf : feasibleTwo H K L.ceil U.floor x y v :=
    ⟨hn.1, hn.2.1, hn.2.2, hh, hk, Rat.ceil_le_iff.mpr hl, Rat.le_floor_iff.mpr hu⟩
  have hw := cone_attained hf
  exact ⟨cone_lower hf, hw.1, hw.2.1, hw.2.2.1, Rat.ceil_le_iff.mp hw.2.2.2.2.2.1,
    Rat.le_floor_iff.mp hw.2.2.2.2.2.2⟩


/-- Three-class cone after fixing H=y+v and K=x+u+2t+w.
    Variables are aa, aE, aO, EE, EO, OO, respectively. -/
def feasibleThree (H K L U V x y t u v w : Rat) : Prop :=
  0 ≤ x ∧ 0 ≤ y ∧ 0 ≤ t ∧ 0 ≤ u ∧ 0 ≤ v ∧ 0 ≤ w ∧
  y+v = H ∧ x+u+2*t+w = K ∧ L ≤ x+y+t ∧ H+u ≤ U ∧ t+v+w ≤ V

def threeFloor (H K L U V : Rat) := max 0 (max (K+H-U-2*V) (max (L-H-V) (2*L-2*H-K)))

private theorem max_upper (x y z : Rat) : max x y ≤ z ↔ x ≤ z ∧ y ≤ z := by
  change (if x ≤ y then y else x) ≤ z ↔ _
  split <;> grind

private theorem le_max_both (x y : Rat) : x ≤ max x y ∧ y ≤ max x y := by
  change x ≤ (if x ≤ y then y else x) ∧ _
  split <;> grind [max]

theorem three_lower {H K L U V x y t u v w : Rat} (h : feasibleThree H K L U V x y t u v w) :
    threeFloor H K L U V ≤ x := by
  unfold feasibleThree at h
  simp only [threeFloor,max_upper]
  grind

/-- At the minimum EO=OO=0 suffices. T chooses the smallest feasible aO
    at the optimal aa. The construction also proves sufficiency of the projected bounds. -/
theorem three_attained {H K L U V x y t u v w : Rat} (h : feasibleThree H K L U V x y t u v w) :
    let X := threeFloor H K L U V
    let T := max 0 (max ((K-X-U+H)/2) (L-H-X))
    feasibleThree H K L U V X H T (K-X-2*T) 0 0 := by
  let X := threeFloor H K L U V
  let T := max 0 (max ((K-X-U+H)/2) (L-H-X))
  have hX := three_lower h
  have ha := le_max_both 0 (max (K+H-U-2*V) (max (L-H-V) (2*L-2*H-K)))
  have hb := le_max_both (K+H-U-2*V) (max (L-H-V) (2*L-2*H-K))
  have hc := le_max_both (L-H-V) (2*L-2*H-K)
  have hd := le_max_both 0 (max ((K-X-U+H)/2) (L-H-X))
  have he := le_max_both ((K-X-U+H)/2) (L-H-X)
  change X ≤ x at hX
  change 0 ≤ X ∧ _ ≤ X at ha
  change 0 ≤ T ∧ _ ≤ T at hd
  unfold feasibleThree at h
  have h1 : T ≤ V := by simp only [T,max_upper]; grind
  have h2 : T ≤ (K-X)/2 := by simp only [T,max_upper]; grind
  change feasibleThree H K L U V X H T (K-X-2*T) 0 0
  unfold feasibleThree
  grind

end GoldenRoughChowla1Plus1
