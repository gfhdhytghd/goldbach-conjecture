import KuznetsovKloosterman1Plus1.Kernel
import KuznetsovKloosterman1Plus1.CrossDispersion

namespace AA1
open Std Lean.Grind TrackQ TrackQ.Dirichlet Dispersion
attribute [local instance] Semiring.natCast Ring.intCast

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable [IsCharP R 0]

/-- Range predicates only. The kernel identity is deduced from the same sampled bump
used by the physical delta. Tag zero is the small-modulus part. -/
structure Geometry (d : TailData R) (N : Nat) where
  η : R
  ω : Bump R
  qPositive : 0 < d.Q
  qSquared : d.Q*d.Q = (N:R)
  widthPositive : 0 < η
  widthMax : 2*η ≤ 1
  samples : d.profile = profile d.Q ω
  support : ∀ a ≤ N, d.w a ≠ 0 →
    -η*(N:R) < 2*(a:R)-(N:R) ∧ 2*(a:R)-(N:R) < η*(N:R)
  large : ∀ q ≤ N, d.tag q ≠ 0 → 2*η*d.Q ≤ (q:R)

theorem support_shift (d : TailData R) (N : Nat) (g : Geometry d N) {a b : Nat}
    (ha : a ≤ N) (hb : b ≤ N) (wa : d.w a ≠ 0) (wb : d.w b ≠ 0) :
    (shiftSize a b N : R) < g.η*d.Q*d.Q := by
  obtain ⟨al,au⟩ := g.support a ha wa
  obtain ⟨bl,bu⟩ := g.support b hb wb
  rw [Semiring.mul_assoc, g.qSquared]
  by_cases h : N ≤ a+b
  · have he : shiftSize a b N + N = a+b := by unfold shiftSize; omega
    have eqn := congrArg (fun n : Nat => (n:R)) he
    simp only [Semiring.natCast_add] at eqn
    grind
  · have he : shiftSize a b N + (a+b) = N := by unfold shiftSize; omega
    have eqn := congrArg (fun n : Nat => (n:R)) he
    simp only [Semiring.natCast_add] at eqn
    grind

/-- Second Vaughan factor at k=a/m. Padding zeros retain the exact convolution. -/
def betaAt (l : PrimeLog R) (V a m : Nat) : R :=
  if 0 < m ∧ m ≤ a ∧ m ∣ a then conv (high V (vonMangoldt l.L)) (fun _ => 1) (a/m) else 0

omit [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] [IsCharP R 0] in
private theorem typeII_padded (l : PrimeLog R) (U V : Nat) {a N : Nat} (ha : a ≤ N) :
    typeII l U V a = sum (N+1) (fun m => high U muR m * betaAt l V a m) := by
  rw [sum_extend (m := a+1) (n := N+1) _ (by omega)]
  · apply sum_congr
    intro m hm
    have hh : m ≤ a := by omega
    unfold betaAt
    simp only [hh,true_and]
    split <;> grind
  · intro m hm _
    have hh : ¬ m ≤ a := by omega
    simp [betaAt,hh,Semiring.mul_zero]

/-- The normalized h-plus factor depends on q alone. klCoefficient is the
faithful integer evaluation of the full s-contraction, including its 1/q. -/
noncomputable def row (l : PrimeLog R) (d : TailData R) (N j q m : Nat) : R :=
  if d.tag q = j then
    sum (N+1) fun a => sum (N+1) fun b =>
      (betaAt l d.V a m * vonMangoldt l.L b * d.w a * d.w b) *
      (((klCoefficient q b ((N:Int)-a) : Int) : R) *
        ((normal d.profile N)⁻¹ * plus d.profile.sample N q))
  else 0

theorem critical_as_rows (l : PrimeLog R) (d : TailData R) (N j : Nat) (g : Geometry d N)
    (hj : j ≠ 0) :
    block N d.tag j (klTypeII d.profile l d.w d.U d.V N) =
      sum (N+1) (fun m => high d.U muR m * sum (N+1) (row l d N j · m)) := by
  simp only [← sum_scale]
  rw [sum_swap (f := fun m q => high d.U muR m * row l d N j q m)]
  apply sum_congr
  intro q hq
  by_cases hit : d.tag q = j
  · simp only [row,ite_eq_left hit]
    unfold klTypeII
    simp only [← sum_scale]
    rw [sum_swap (f := fun m a => sum (N+1) (fun b =>
        high d.U muR m * ((betaAt l d.V a m * vonMangoldt l.L b * d.w a * d.w b) *
          (((klCoefficient q b ((N:Int)-a) : Int) : R) *
          ((normal d.profile N)⁻¹ * plus d.profile.sample N q)))))]
    apply sum_congr
    intro a ha
    rw [sum_swap]
    apply sum_congr
    intro b hb
    rw [typeII_padded l d.U d.V (by omega : a ≤ N)]
    simp only [← sum_scale_right]
    apply sum_congr
    intro m _
    by_cases wa : d.w a = 0 <;> by_cases wb : d.w b = 0
    all_goals try (simp only [wa, Semiring.mul_zero, Semiring.zero_mul]; done)
    all_goals try (simp only [wb, Semiring.mul_zero, Semiring.zero_mul]; done)
    have hk := critical_kernel d.Q g.η g.ω g.qPositive (T := N)
      (support_shift d N g (by omega) (by omega) wa wb)
      (g.large q (by omega) (fun h => hj (hit ▸ h)))
    rw [← g.samples] at hk
    rw [hk]
    grind
  · simp only [row,ite_eq_right hit,Semiring.mul_zero,sum_zero]

structure Windows (R : Type) [Field R] [LE R] (M : Nat) where
  count : Nat
  v : Nat → Nat → R
  nonnegative : ∀ i < count, ∀ m < M, 0 ≤ v i m
  partition : ∀ m < M, sum count (v · m) = 1

omit [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] [IsCharP R 0] in
private theorem reassemble {M : Nat} (W : Windows R M) (f : Nat → R) :
    sum W.count (fun i => sum M (fun m => W.v i m*f m)) = sum M f := by
  rw [sum_swap]
  exact sum_congr fun m hm => by rw [sum_scale_right,W.partition m hm,Semiring.one_mul]

noncomputable def rowSum (l : PrimeLog R) (d : TailData R) (N j m : Nat) : R :=
  sum (N+1) (row l d N j · m)

noncomputable def realCross (l : PrimeLog R) (d : TailData R) (N j : Nat) (v : Nat → R) : R :=
  crossEnergy (N+1) (N+1) v (row l d N j) (fun _ _ => 0)

omit [IsCharP R 0] in
theorem critical_window_bound (l : PrimeLog R) (d : TailData R) (N j : Nat) (v : Nat → R)
    (hv : ∀ m<N+1, 0 ≤ v m) :
    (sum (N+1) fun m => v m*(high d.U muR m * rowSum l d N j m))^2 ≤
      moment (N+1) v (high d.U muR) (high d.U muR) * realCross l d N j v := by
  have h := weighted_cauchy (N+1) v (high d.U muR) (rowSum l d N j) hv
  have hd : realCross l d N j v = moment (N+1) v (rowSum l d N j) (rowSum l d N j) := by
    unfold realCross
    rw [cross_energy_identity]
    apply sum_congr
    intro m _
    simp only [sum_zero,rowSum]; grind
  rw [hd]
  simpa only [moment,Semiring.mul_assoc] using h

/-- A bound on signed cross energies and two explicit pole costs per critical block.
No prime-pair witness or lower bound on the representation count is an input here. -/
def CrossCriterion (l : PrimeLog R) (d : TailData R) (N : Nat) : Prop :=
  ∀ i < d.blocks, ∃ (W : Windows R (N+1)) (radius : Nat → R),
    (∀ k < W.count, 0 ≤ radius k ∧
      moment (N+1) (W.v k) (high d.U muR) (high d.U muR) *
        realCross l d N (i+1) (W.v k) ≤ (radius k)^2) ∧
    sum W.count radius + block N d.tag (i+1) d.pole ≤ price d N (i+1) ∧
    sum W.count radius - block N d.tag (i+1) d.pole ≤ price d N (i+1)

theorem criterion_implies_centered (l : PrimeLog R) (d : TailData R) (N : Nat) (g : Geometry d N)
    (crit : CrossCriterion l d N) : M22 l d N := by
  intro i hi
  obtain ⟨W,r,h,low,upp⟩ := crit i hi
  let f := fun m => high d.U muR m * rowSum l d N (i+1) m
  let x := fun k => sum (N+1) (fun m => W.v k m*f m)
  have bound (k : Nat) (hk : k < W.count) : -r k ≤ x k ∧ x k ≤ r k := by
    obtain ⟨hr,hen⟩ := h k hk
    have hsq : (x k)^2 ≤ (r k)^2 :=
      Std.le_trans (critical_window_bound l d N (i+1) (W.v k) (W.nonnegative k hk)) hen
    constructor
    · apply Classical.byContradiction
      intro hn
      have := OrderedRing.mul_pos (a := -x k-r k) (b := -x k+r k) (by grind) (by grind)
      grind
    · apply Classical.byContradiction
      intro hn
      have := OrderedRing.mul_pos (a := x k-r k) (b := x k+r k) (by grind) (by grind)
      grind
  have hlo := sum_nonneg (n := W.count) (f := fun k => r k + x k) (fun k hk => by have := (bound k hk).1; grind)
  rw [sum_add] at hlo
  have hhi := sum_mono (n := W.count) (f := x) (g := r) (fun k hk => (bound k hk).2)
  have eqn : sum W.count x = sum (N+1) f := reassemble W f
  have he := critical_as_rows l d N (i+1) g (by omega)
  change _ = sum (N+1) f at he
  unfold klBlock
  rw [block_sub,he,← eqn]
  grind

/-- Divisibility by two, equivalent to the usual doubling predicate. -/
abbrev Even (N : Nat) : Prop := 2 ∣ N

theorem even_iff_double (N : Nat) : Even N ↔ ∃ k, N = k+k := by
  constructor <;> rintro ⟨k,h⟩ <;> exact ⟨k,by omega⟩

/-- All-even conditional bridge, with an explicit finite overlap and the exact
proper-prime-power stripping cap from the arithmetic census. -/
theorem strong_binary_goldbach_of_cross
    (l : PrimeLog R) (C : TwinProduct R) (d : Nat → TailData R)
    (finite : ∀ N, 4 ≤ N → N ≤ 4*10^18 → 2 ∣ N → GoldbachPair N)
    (geom : ∀ N, verifiedLimit < N → 2 ∣ N → Geometry (d N) N)
    (smallAndOther : ∀ N, verifiedLimit < N → 2 ∣ N → Upstream l C (d N) N)
    (margin : ∀ N, verifiedLimit < N → 2 ∣ N → EffectiveMargin l C (d N) N)
    (cross : ∀ N, verifiedLimit < N → 2 ∣ N → CrossCriterion l (d N) N) :
    ∀ N, 4 ≤ N → Even N → ∃ p q, TrackQ.Prime p ∧ TrackQ.Prime q ∧ p+q=N := by
  intro N hN hEven
  obtain ⟨p,q,hp,hq,he⟩ := typeII_kloosterman_bound_implies_strong_goldbach_1plus1
    l C d finite smallAndOther margin (fun n hn even =>
      criterion_implies_centered l (d n) n (geom n hn even) (cross n hn even)) N hN hEven
  exact ⟨p,q,hp,hq,he.symm⟩

end AA1
