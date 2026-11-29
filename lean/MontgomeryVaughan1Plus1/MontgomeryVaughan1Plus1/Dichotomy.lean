import MontgomeryVaughan1Plus1.DivisorCount
import MontgomeryVaughan1Plus1.PrimePowerStripping

namespace MontgomeryVaughan1Plus1
open Std Lean.Grind
attribute [local instance] Semiring.natCast

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

structure CircleBlock (R : Type) [Field R] [LE R] [LT R] (x t : Nat) where
  height : R
  pos : 0 < height
  weight : Nat → R
  major : Nat → R
  minor : Nat → R
  support : ∀ n, weight n ≠ 0 → Prime n ∨ ProperPrimePower n
  fourier : ∀ n ∈ block x, convolution n weight = major n + minor n
  stripping : ∀ n ∈ block x, powerMass n weight * (t:R)^7 ≤ height

/-- Normalized major-arc consequence of the log-free estimate in the pole-only case. -/
structure GallagherLogFreeZeroDensity {x t : Nat} (b : CircleBlock R x t) where
  pole : Nat → R
  main : ∀ n ∈ block x, 2 ∣ n → 4*b.height ≤ pole n
  error : ∀ n ∈ block x, 2 ∣ n → 8*(pole n - b.major n) ≤ pole n

/-- g = min(1,(1-beta) log X). This is the scaled small-conductor consequence of Page's bound. -/
structure PageEffectiveSiegelBound (c : Conductor) (g : R) (t : Nat) : Prop where
  gap : 0 < g
  capped : g ≤ 1
  small : c.r ≤ t^12 → 1 ≤ g * (t:R)^7

/-- Coefficients are divided by the endpoint scale. Signed losses include both mixed terms.
The second alternative of mixed records their joint bound in the coprime case. -/
structure DeuringHeilbronnRepulsion {x t : Nat} (b : CircleBlock R x t) (c : Conductor) (g : R) where
  pole : Nat → R
  squareLoss : Nat → R
  mixedLoss : Nat → R
  main : ∀ n ∈ block x, 2 ∣ n → 8*b.height ≤ pole n
  singular : ∀ n ∈ block x, 2 ∣ n →
    squareLoss n * (ratioDen n c.factors : R) ≤ (ratioNum c n : R) * pole n
  archimedean : ∀ n ∈ block x, 2 ∣ n → 2*squareLoss n ≤ (2-g)*pole n
  mixed : ∀ n ∈ block x, 2 ∣ n → mixedLoss n ≤ 0 ∨ 3*(mixedLoss n + squareLoss n) ≤ pole n
  error : ∀ n ∈ block x, 2 ∣ n → n.gcd c.r ≤ t^12 →
    8*(pole n - squareLoss n - mixedLoss n - b.major n) ≤
      (if c.r ≤ t^12 then g else 1)*pole n

inductive MajorArcZeroFreeOrSiegelDichotomy {x t : Nat} (b : CircleBlock R x t) (C : Nat) : Type where
  | noZero (lf : GallagherLogFreeZeroDensity b)
  | siegel (c : Conductor) (g : R) (dh : DeuringHeilbronnRepulsion b c g)
      (page : PageEffectiveSiegelBound c g t) (divisors_le : (divisors c.r).length ≤ C*t^4)

structure VaughanMinorArcMeanSquare {x t : Nat} (b : CircleBlock R x t) (C : Nat) : Prop where
  energy : total (block x) (fun n => (b.minor n)^2) * (t:R)^22 ≤ (C*x : Nat) * b.height^2

abbrev MinorArcMeanSquare := @VaughanMinorArcMeanSquare

private theorem aux_den_pos (c : Conductor) (n : Nat) : 0 < ratioDen n c.factors := by
  have h := c.large
  generalize c.factors = ps at h ⊢
  induction ps with
  | nil => simp [ratioDen]
  | cons p ps ih =>
    have hp := h p (by simp)
    apply Nat.mul_pos _ (ih (fun q hq => h q (by simp [hq])))
    split <;> omega

private theorem cast_pow_ge {t : Nat} (ht : 1 ≤ t) (j : Nat) : (1:R) ≤ (t:R)^j := by
  have h := OrderedRing.natCast_le_natCast_of_le (R := R) 1 (t^j) (Nat.pow_pos (by omega))
  simp only [Semiring.natCast_pow] at h
  grind

theorem two_thirds {A B M : R} {u v : Nat} (hv : 0 < v) (hA : 0 ≤ A)
    (ratio : 3*u ≤ v) (loss : B*(v:R) ≤ (u:R)*A)
    (mixed : M ≤ 0 ∨ 3*(M+B) ≤ A) : 2*A ≤ 3*(A-B-M) := by
  rcases mixed with hm | hm
  · have den := OrderedRing.natCast_lt_natCast_of_lt (R := R) _ _ hv
    have hr := OrderedRing.natCast_le_natCast_of_le (R := R) _ _ ratio
    simp only [Semiring.natCast_mul] at hr
    have cross := OrderedRing.mul_le_mul_of_nonneg_right hr hA
    have bv : 3*B ≤ A := (Field.IsOrdered.mul_le_mul_iff_of_pos_right
      (show 0 < (v:R) by grind)).mp (by grind)
    grind
  · grind

/-- Construct both the actual discard mask and its cardinal bound from the three cases. -/
theorem siegelDichotomySplit {x t C : Nat} (ht : 1 ≤ t) (b : CircleBlock R x t)
    (data : MajorArcZeroFreeOrSiegelDichotomy b C) :
    ∃ bad : Nat → Bool, (block x).countP bad * t^8 ≤ (2*C+24)*x ∧
      ∀ n ∈ block x, 2 ∣ n → bad n = false → 2*b.height ≤ b.major n * (t:R)^7 := by
  have pos := b.pos
  have t7 := cast_pow_ge (R := R) ht 7
  have stretch {a : R} (ha : 2*b.height ≤ a) : 2*b.height ≤ a*(t:R)^7 := by
    have := OrderedRing.mul_le_mul_of_nonneg_left t7 (show 0 ≤ a by grind)
    grind
  have bounds (n : Nat) (hn : n ∈ block x) : 0 < n ∧ n ≤ 2*x := by
    have := mem_block.mp hn
    omega
  cases data with
  | noZero lf =>
    refine ⟨fun _ => false, by simp, fun n hn he _ => stretch ?_⟩
    have := lf.main n hn he
    have := lf.error n hn he
    grind
  | siegel c g dh page divBound =>
    have g0 := page.gap
    have g1 := page.capped
    by_cases small : c.r ≤ t^12
    · refine ⟨fun _ => false, by simp, fun n hn he _ => ?_⟩
      have main := dh.main n hn he
      have err := dh.error n hn he (Nat.le_trans (Nat.gcd_le_right n (conductor_positive c)) small)
      simp only [ite_eq_left small] at err
      have gp := OrderedRing.mul_le_mul_of_nonneg_right g1 (show 0 ≤ dh.pole n by grind)
      have arch := dh.archimedean n hn he
      have hg := OrderedRing.mul_le_mul_of_nonneg_right main (show 0 ≤ g by grind)
      have hgpos := OrderedRing.mul_pos pos g0
      have keep : 2*b.height*g ≤ b.major n := by
        rcases dh.mixed n hn he with hm | hm <;> grind only
      have e1 := OrderedRing.mul_le_mul_of_nonneg_right keep (show 0 ≤ (t:R)^7 by grind)
      have e2 := OrderedRing.mul_le_mul_of_nonneg_left (page.small small) (show 0 ≤ 2*b.height by grind)
      grind
    · let f := fun n : Nat => decide (t^12 < n.gcd c.r)
      let m := fun n : Nat => decide (2 ∣ n ∧ c.star ∣ n)
      have rp : 0 < c.r := by omega
      have gc := large_gcd_count (block x) (r := c.r) (u := t^12) rp (block_nodup x) bounds
      have gCap := Nat.le_trans gc (Nat.mul_le_mul_right (2*x) divBound)
      have t4p := Nat.pow_pos (n := 4) (show 0 < t by omega)
      have gCost : (block x).countP f * t^8 ≤ 2*C*x := by
        apply Nat.le_of_mul_le_mul_right (c := t^4) _ t4p
        change (block x).countP f * t^12 ≤ C*t^4*(2*x) at gCap
        have id : t^12 = t^8*t^4 := Nat.pow_add t 8 4
        rw [id] at gCap
        grind
      have mc := count_even_multiples c (block x) (2*x) (block_nodup x) bounds
      have cm := (Nat.le_div_iff_mul_le rp).mp mc
      have le8 := Nat.pow_le_pow_right (show 0 < t by omega) (by decide : 8 ≤ 12)
      have mCost : (block x).countP m * t^8 ≤ 24*x :=
        Nat.le_trans (Nat.mul_le_mul_left _ (Nat.le_trans le8 (by omega : t^12 ≤ c.r))) (by
          change (block x).countP m * c.r ≤ 12*(2*x) at cm
          omega)
      refine ⟨fun n => f n || m n, ?_, fun n hn he good => stretch ?_⟩
      · have hu := Nat.mul_le_mul_right (t^8) (count_union (block x) f m)
        rw [Nat.add_mul] at hu ⊢
        omega
      · have hgood : n.gcd c.r ≤ t^12 ∧ ¬c.star ∣ n := by simpa [f,m,he] using good
        have main := dh.main n hn he
        have err := dh.error n hn he hgood.1
        simp only [ite_eq_right small] at err
        have margin := two_thirds (aux_den_pos c n) (by grind : 0 ≤ dh.pole n)
          (singularSeriesRatio c n (Or.inl hgood.2)) (dh.singular n hn he) (dh.mixed n hn he)
        grind

/-- The finite Chebyshev inequality. Energy includes all frequencies in the block. -/
theorem besselMinorArcCounting (xs : List Nat) (active : Nat → Bool) (v : Nat → R) {H s : R}
    (hH : 0 ≤ H) (gap : ∀ n ∈ xs, active n = true → H ≤ -v n*s) :
    (xs.countP active : R)*H^2 ≤ total xs (fun n => (v n)^2) * s^2 := by
  induction xs with
  | nil => simp [total, Semiring.natCast_zero, Semiring.zero_mul]
  | cons n xs ih =>
    have ht := ih (fun m hm => gap m (by simp [hm]))
    by_cases ha : active n = true
    · have hh := sq_mono hH (gap n (by simp) ha)
      simp only [total, List.map_cons, List.sum_cons] at ht ⊢
      simp [ha, Semiring.natCast_succ]
      grind
    · have hh := OrderedRing.sq_nonneg (a := v n*s)
      simp only [total, List.map_cons, List.sum_cons] at ht ⊢
      simp [ha]
      grind

theorem dyadic_transfer {x t C : Nat} (ht : 1 ≤ t) (b : CircleBlock R x t)
    (data : MajorArcZeroFreeOrSiegelDichotomy b C) (minor : MinorArcMeanSquare b C) :
    (block x).countP exceptional * t^8 ≤ (3*C+24)*x := by
  obtain ⟨bad,bc,mg⟩ := siegelDichotomySplit ht b data
  let active := fun n => exceptional n && !bad n
  have pos := b.pos
  have charge := besselMinorArcCounting (block x) active b.minor (H := b.height) (s := (t:R)^7)
    (by grind) (by
      intro n hn ha
      obtain ⟨ex,good⟩ : exceptional n = true ∧ bad n = false := by simpa [active] using ha
      obtain ⟨_,ev,missing⟩ := (exceptional_iff n).mp ex
      have ma := mg n hn (Nat.dvd_of_mod_eq_zero ev) good
      have eqn := b.fourier n hn
      rw [convolution_eq_powerMass b.support missing] at eqn
      have pp := b.stripping n hn
      rw [eqn] at pp
      grind only)
  have t8 := cast_pow_ge (R := R) ht 8
  have scaled := OrderedRing.mul_le_mul_of_nonneg_right charge (show 0 ≤ (t:R)^8 by grind)
  have budget := minor.energy
  have h2 := OrderedRing.mul_pos pos pos
  have activeBound : (block x).countP active * t^8 ≤ C*x := by
    apply OrderedRing.le_of_natCast_le_natCast (R := R)
    apply (Field.IsOrdered.mul_le_mul_iff_of_pos_right (show 0 < b.height^2 by grind)).mp
    simp only [Semiring.natCast_mul, Semiring.natCast_pow] at *
    grind
  have cover := count_imp (block x) exceptional (fun n => bad n || active n)
    (by intro n _ he; cases hb : bad n <;> simp [active,hb,he])
  have both := Nat.mul_le_mul_right (t^8) (Nat.le_trans cover (count_union (block x) bad active))
  rw [Nat.add_mul] at both ⊢
  grind

end MontgomeryVaughan1Plus1
