import SpectralDispersion1Plus1.Master
import SpectralDispersion1Plus1.Correlation

namespace Dispersion
open Std Lean.Grind TrackQ TrackQ.Dirichlet
attribute [local instance] Semiring.natCast Ring.intCast

variable {R : Type} [Field R] [LE R]

private def rightVaughan (l : PrimeLog R) (V a m : Nat) : R :=
  if 0 < m ∧ m ≤ a ∧ m ∣ a then conv (high V (vonMangoldt l.L)) (fun _ => 1) (a/m) else 0

private theorem typeII_padded (l : PrimeLog R) (U V : Nat) {a N : Nat} (ha : a ≤ N) :
    typeII l U V a = sum (N+1) (fun m => high U muR m * rightVaughan l V a m) := by
  rw [sum_extend (m := a+1) (n := N+1) _ (by omega)]
  · apply sum_congr
    intro m hm
    have hh : m ≤ a := by omega
    unfold rightVaughan
    simp only [hh,true_and]
    split <;> grind
  · intro m hm _
    have hh : ¬ m ≤ a := by omega
    simp [rightVaughan,hh,Semiring.mul_zero]

/-- Rows for Cauchy in (q,m). The inner variable a runs through the products
m*k; the signed first Vaughan coefficient is outside this row. -/
noncomputable def dispersionRow (l : PrimeLog R) (d : TailData R) (N j q m : Nat) : R :=
  if d.tag q = j then
    sum (N+1) fun a => sum (N+1) fun b =>
      (rightVaughan l d.V a m * vonMangoldt l.L b * d.w a * d.w b) *
      (((klCoefficient q b ((N:Int)-a) : Int) : R) * kernelWeight d.profile N q (shiftSize a b N))
  else 0

theorem block_as_rows (l : PrimeLog R) (d : TailData R) (N j : Nat) :
    block N d.tag j (klTypeII d.profile l d.w d.U d.V N) =
    sum (N+1) (fun q => sum (N+1) (fun m => high d.U muR m * dispersionRow l d N j q m)) := by
  apply sum_congr
  intro q _
  by_cases hq : d.tag q = j
  · simp only [ite_eq_left hq, dispersionRow]
    unfold klTypeII
    simp only [← sum_scale]
    rw [sum_swap (f := fun m a => sum (N+1) (fun b =>
      high d.U muR m * ((rightVaughan l d.V a m * vonMangoldt l.L b * d.w a * d.w b) *
      (((klCoefficient q b ((N:Int)-a) : Int) : R) * kernelWeight d.profile N q (shiftSize a b N)))))]
    apply sum_congr
    intro a ha
    rw [sum_swap]
    apply sum_congr
    intro b _
    rw [typeII_padded l d.U d.V (by omega : a ≤ N)]
    simp only [← sum_scale_right]
    exact sum_congr fun _ _ => by grind
  · simp only [ite_eq_right hq,dispersionRow,Semiring.mul_zero,sum_zero]

omit [LE R] in
private theorem flatten_sum (N : Nat) (f : Nat → Nat → R) :
    sum ((N+1)*(N+1)) (fun i => f (i/(N+1)) (i%(N+1))) = sum (N+1) (fun q => sum (N+1) (f q)) := by
  rw [sum_blocks]
  apply sum_congr
  intro q _
  apply sum_congr
  intro m hm
  rw [Nat.mul_add_div (by omega : 0 < N+1), Nat.div_eq_of_lt hm,Nat.add_zero,
    Nat.mul_add_mod, Nat.mod_eq_of_lt hm]

noncomputable def rowValue (l : PrimeLog R) (d : TailData R) (N j i : Nat) : R :=
  dispersionRow l d N j (i/(N+1)) (i%(N+1))

noncomputable def rowAlpha (l : PrimeLog R) (d : TailData R) (N j i : Nat) : R :=
  @ite R (rowValue l d N j i = 0) (Classical.propDecidable _) 0 (high d.U muR (i%(N+1)))

def rowNorm (N : Nat) (f : Nat → R) := moment ((N+1)*(N+1)) (fun _ => 1) f f

variable [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

/-- The positive row measure v can carry both the smooth q weight divided by q
and the smooth m window. The factors x and y split the exact physical summand. -/
theorem block_dispersion_weighted (l : PrimeLog R) (d : TailData R) (N j : Nat) (v x y : Nat → R)
    (nonneg : ∀ i < (N+1)*(N+1), 0 ≤ v i)
    (splitWeight : ∀ i < (N+1)*(N+1), v i*x i*y i =
      high d.U muR (i%(N+1))*rowValue l d N j i) :
    (klBlock l d N j + block N d.tag j d.pole)^2 ≤
      moment ((N+1)*(N+1)) v x x * moment ((N+1)*(N+1)) v y y := by
  have hc := weighted_cauchy ((N+1)*(N+1)) v x y nonneg
  have he : moment ((N+1)*(N+1)) v x y =
      block N d.tag j (klTypeII d.profile l d.w d.U d.V N) := by
    unfold moment
    rw [sum_congr splitWeight, block_as_rows]
    exact flatten_sum N (fun q m => high d.U muR m * dispersionRow l d N j q m)
  rw [he] at hc
  unfold klBlock
  rw [block_sub]
  grind

/-- With counting measure, discard every padded row having zero inner amplitude. -/
theorem block_dispersion (l : PrimeLog R) (d : TailData R) (N j : Nat) :
    (klBlock l d N j + block N d.tag j d.pole)^2 ≤
      rowNorm N (rowAlpha l d N j) * rowNorm N (rowValue l d N j) := by
  apply block_dispersion_weighted l d N j (fun _ => 1) (rowAlpha l d N j) (rowValue l d N j)
    (fun _ _ => OrderedRing.zero_le_one)
  intro i _
  unfold rowAlpha
  split <;> grind

/-- A sufficient second-moment input. A signed bound for the centered sum can
be weaker. The separate pole cost here is explicit. -/
def DispersionEstimate (l : PrimeLog R) (d : TailData R) (N : Nat) : Prop :=
  ∀ i < d.blocks, ∃ radius : R, 0 ≤ radius ∧
    rowNorm N (rowAlpha l d N (i+1)) * rowNorm N (rowValue l d N (i+1)) ≤ radius^2 ∧
    radius + block N d.tag (i+1) d.pole ≤ price d N (i+1) ∧
    radius - block N d.tag (i+1) d.pole ≤ price d N (i+1)

theorem dispersion_implies_M22 (l : PrimeLog R) (d : TailData R) (N : Nat)
    (h : DispersionEstimate l d N) : M22 l d N := by
  intro i hi
  obtain ⟨r,hr,en,lo,up⟩ := h i hi
  have hh := Std.le_trans (block_dispersion l d N (i+1)) en
  let x := klBlock l d N (i+1) + block N d.tag (i+1) d.pole
  change x^2 ≤ r^2 at hh
  have right : x ≤ r := by
    apply Classical.byContradiction
    intro h'
    have := OrderedRing.mul_pos (a := x-r) (b := x+r) (by grind) (by grind)
    grind
  have left : -r ≤ x := by
    apply Classical.byContradiction
    intro h'
    have := OrderedRing.mul_pos (a := -x-r) (b := -x+r) (by grind) (by grind)
    grind
  dsimp [x] at left right
  grind

theorem dispersion_bound_implies_strong_goldbach_1plus1 [IsCharP R 0]
    (l : PrimeLog R) (C : TwinProduct R) (d : Nat → TailData R)
    (finite : ∀ N, 4 ≤ N → N ≤ verifiedLimit → 2 ∣ N → GoldbachPair N)
    (up : ∀ N, verifiedLimit < N → 2 ∣ N → Upstream l C (d N) N)
    (margin : ∀ N, verifiedLimit < N → 2 ∣ N → EffectiveMargin l C (d N) N)
    (disp : ∀ N, verifiedLimit < N → 2 ∣ N → DispersionEstimate l (d N) N) :
    ∀ N, 4 ≤ N → 2 ∣ N → GoldbachPair N :=
  typeII_kloosterman_bound_implies_strong_goldbach_1plus1 l C d finite up margin
    (fun N hn he => dispersion_implies_M22 l (d N) N (disp N hn he))

end Dispersion
