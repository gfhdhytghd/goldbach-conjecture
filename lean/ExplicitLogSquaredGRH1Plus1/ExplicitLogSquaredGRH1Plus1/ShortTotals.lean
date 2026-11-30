import ExplicitLogSquaredGRH1Plus1.Arithmetic

namespace ExplicitLogSquaredGRH1Plus1
open Std Lean.Grind
attribute [local instance] Semiring.natCast

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]

/-- Properties of floor, square root and natural logarithm used below.
log_increment is log(1+t) ≤ t for a positive base and nonnegative shift. -/
structure Scales (R : Type) [Field R] [LE R] [LT R] where
  floorN : R → Nat
  floor_mono : ∀ {a b}, a ≤ b → floorN a ≤ floorN b
  floor_nat : ∀ n : Nat, floorN (n : R) = n
  floor_le : ∀ {x}, 0 ≤ x → (floorN x : R) ≤ x
  root : R → R
  root_nonneg : ∀ {x}, 0 ≤ x → 0 ≤ root x
  root_sq : ∀ {x}, 0 ≤ x → (root x)^2 = x
  log : R → R
  log_mono : ∀ {a b}, 0 < a → a ≤ b → log a ≤ log b
  log_increment : ∀ {x h}, 0 < x → 0 ≤ h → x*(log (x+h)-log x) ≤ h

noncomputable def total (s : Scales R) (x : R) := countTo (s.floorN x)

omit [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
private theorem total_mono (s : Scales R) {x y : R} (h : x ≤ y) :
    total s x ≤ total s y := count_mono (s.floor_mono h)

private theorem cube_mono {a b : R} (ha : 0 ≤ a) (h : a ≤ b) : a^3 ≤ b^3 := by
  have hb : 0 ≤ b := by grind
  have ab := OrderedRing.mul_nonneg ha hb
  have a2 := OrderedRing.sq_nonneg (a := a)
  have b2 := OrderedRing.sq_nonneg (a := b)
  have := OrderedRing.mul_nonneg (a := b-a) (b := b^2+a*b+a^2) (by grind) (by grind)
  grind

/-- First finite global block, with the left part supplied by the finite
verification. The endpoint logarithm cap is checked separately in the lab. -/
theorem global_first_segment (s : Scales R) (cut : R) (hcut : 4 ≤ cut)
    (logcap : s.log ((1600/1089)*cut) ≤ 432176/10000)
    (checked : total s cut = 0)
    (segment : ∀ y, cut < y →
      10000000 * ((total s y : R) - (total s ((1089/1600)*y) : R)) ≤
        8502741 * s.root y * (s.log y)^3)
    (X : R) (hx : 4 ≤ X) (hi : X ≤ (1600/1089)*cut) :
    1000*(total s X : R) ≤ 36747*s.root X*(s.log X)^2 := by
  have hp := s.root_nonneg (by grind : 0 ≤ X)
  have prod := OrderedRing.mul_nonneg hp (OrderedRing.sq_nonneg (a := s.log X))
  by_cases base : X ≤ cut
  · have h := total_mono s base
    rw [checked] at h
    rw [show total s X = 0 by omega, Semiring.natCast_zero]
    grind
  · have h := total_mono s (show (1089/1600 : R)*X ≤ cut by grind)
    rw [checked] at h
    have seg := segment X (by grind)
    rw [show total s ((1089/1600)*X) = 0 by omega, Semiring.natCast_zero] at seg
    have top := s.log_mono (by grind : 0 < X) hi
    have b := OrderedRing.mul_le_mul_of_nonneg_left (Std.le_trans top logcap) prod
    grind

/-- A restricted short-total theorem. The external prime input is the existing
cubic segment estimate at rational ratio 1089/1600, plus the finite check.
The width condition is H log X ≤ X. -/
theorem short_totals_of_cubic_segment (s : Scales R) (cut : R)
    (hcut : 8 ≤ cut) (lc : 42 ≤ s.log (cut/2)) (l4 : 1 ≤ s.log 4)
    (checked : total s cut = 0)
    (segment : ∀ y, cut < y →
      10000000 * ((total s y : R) - (total s ((1089/1600)*y) : R)) ≤
        8502741 * s.root y * (s.log y)^3)
    (X H : R) (hX : 4 ≤ X) (hH : 0 < H) (width : H*s.log X ≤ X) :
    500 * ((total s (X+H) : R) - (total s X : R)) * H ≤
      431 * X * s.root X * (s.log X)^2 := by
  have hx : 0 < X := by grind
  have hy : 0 ≤ X+H := by grind
  have hn := s.root_nonneg (Preorder.le_of_lt hx)
  have hm := s.root_nonneg hy
  have lmin := s.log_mono (a := 4) (by grind) hX
  have hl : 1 ≤ s.log X := by grind
  have l2 := OrderedRing.sq_nonneg (a := s.log X)
  have Rhs := OrderedRing.mul_nonneg (OrderedRing.mul_nonneg (Preorder.le_of_lt hx) hn) l2
  by_cases within : X+H ≤ cut
  · have cnt := total_mono s within
    rw [checked] at cnt
    have eq : total s (X+H) = 0 := by omega
    have cnt' := total_mono s (x := X) (y := X+H) (by grind)
    have eq' : total s X = 0 := by omega
    rw [eq, eq', Semiring.natCast_zero]
    grind
  · have high : cut < X+H := by grind
    have h1 := OrderedRing.mul_le_mul_of_nonneg_left hl (Preorder.le_of_lt hH)
    have hc : cut/2 ≤ X := by grind
    have logcut := s.log_mono (by grind : 0 < cut/2) hc
    have log42 : 42 ≤ s.log X := by grind
    have := OrderedRing.mul_le_mul_of_nonneg_left log42 (Preorder.le_of_lt hH)
    have h42 : 42*H ≤ X := by grind
    have inclusion : (1089/1600 : R)*(X+H) ≤ X := by grind
    have counts := total_mono s inclusion
    have countsR := OrderedRing.natCast_le_natCast_of_le (R := R) _ _ counts
    have seg := segment (X+H) high
    have base : 10000000*((total s (X+H) : R) - (total s X : R)) ≤
        8502741*s.root (X+H)*(s.log (X+H))^3 := by grind
    have sqx := s.root_sq (Preorder.le_of_lt hx)
    have sqy := s.root_sq hy
    have roots : 84*s.root (X+H) ≤ 85*s.root X := by
      apply Classical.byContradiction
      intro bad
      have p : 0 < 84*s.root (X+H)-85*s.root X := by grind
      have q : 0 < 84*s.root (X+H)+85*s.root X := by grind
      have := OrderedRing.mul_pos p q
      grind
    have inc := s.log_increment hx (Preorder.le_of_lt hH)
    have diff : 42*(s.log (X+H)-s.log X) ≤ 1 := by
      apply (Field.IsOrdered.mul_le_mul_iff_of_pos_left hx).mp
      grind
    have lY := s.log_mono hx (by grind : X ≤ X+H)
    have cubes := cube_mono (a := 1764*s.log (X+H)) (b := 1765*s.log X)
      (by grind) (by grind)
    have yn := OrderedRing.mul_nonneg (OrderedRing.sq_nonneg (a := s.log (X+H)))
      (by grind : 0 ≤ s.log (X+H))
    have rg := OrderedRing.mul_le_mul_of_nonneg_right roots
      (by grind : 0 ≤ (1764*s.log (X+H))^3)
    have lg := OrderedRing.mul_le_mul_of_nonneg_left cubes (by grind : 0 ≤ 85*s.root X)
    have l3 := OrderedRing.mul_nonneg l2 (by grind : 0 ≤ s.log X)
    have prod := OrderedRing.mul_nonneg hn l3
    have coeff : 500*((total s (X+H) : R) - (total s X : R)) ≤
        431*s.root X*(s.log X)^3 := by grind
    have bounded := OrderedRing.mul_le_mul_of_nonneg_right coeff (Preorder.le_of_lt hH)
    have w := OrderedRing.mul_le_mul_of_nonneg_left width (OrderedRing.mul_nonneg hn l2)
    grind

/-- Elementary centered estimate in the narrow-width region. -/
theorem centered_small_width (s : Scales R) (X H : R) (hX : 4 ≤ X) (hH : 0 ≤ H)
    (width : H ≤ s.root X * (s.log X)^2) :
    5*(centeredCount (s.floorN X) (s.floorN H) : R)*H ≤
      3*X*s.root X*(s.log X)^2 := by
  have four := s.floor_nat 4
  have hx := s.floor_mono hX
  rw [← Semiring.ofNat_eq_natCast (α := R) 4] at four
  rw [four] at hx
  have card := centered_cardinality (s.floorN X) (s.floorN H) hx
  have bound := OrderedRing.natCast_le_natCast_of_le (R := R) _ _ card
  rw [Semiring.natCast_mul, Semiring.natCast_mul,
    ← Semiring.ofNat_eq_natCast (α := R) 5, ← Semiring.ofNat_eq_natCast (α := R) 3] at bound
  have fx := s.floor_le (by grind : 0 ≤ X)
  have a := OrderedRing.mul_le_mul_of_nonneg_right bound hH
  have b := OrderedRing.mul_le_mul_of_nonneg_right fx hH
  have c := OrderedRing.mul_le_mul_of_nonneg_left width (by grind : 0 ≤ X)
  grind

end ExplicitLogSquaredGRH1Plus1
