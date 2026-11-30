import SubSevenTenthsEffective1Plus1.Localization

namespace SubSevenTenthsEffective1Plus1
open Lean.Grind
attribute [local instance] Semiring.natCast

/-- Translate an effective gap in conductor units into the log-block units
used in the real-zero test. The analytic lower bound is an explicit premise. -/
theorem real_gap_test {c delta : Rat} (cmax : c≤11/20) (nonneg : 0≤delta)
    (source : 3/1000 ≤ c*delta) : 1/200≤delta := by
  have h := Rat.mul_le_mul_of_nonneg_right cmax nonneg
  grind only

theorem no_close_parameters : (13/4 : Rat)*(4/13)=1 ∧
    (4/13 : Rat)<5/12 ∧ 1-(4/13 : Rat)=9/13 := by decide +kernel

theorem final_damping_rates : (401/1303 : Rat) * (1303/401) = 1 ∧
    (4/13 : Rat) < 401/1303 ∧ (401/1303 : Rat) < Schedule.R ∧
    1-(401/1303 : Rat) = 902/1303 ∧ (902/1303 : Rat) < 9/13 := by decide +kernel

/-- At the ordinary gap cap the regular-square bill is the same on each annulus. -/
theorem ordinary_annulus_rate (a : Rat) :
    a-(2-4*((753/2000-a)/(4*Schedule.gap)))*Schedule.gap=617/2000 ∧
    Schedule.R-401/1303=81/325750 := by
  dsimp [Schedule.gap,Schedule.R]
  constructor <;> grind only

set_option exponentiation.threshold 1600

/-- Rounding the close and ordinary rates on the same dyadic block costs
at most the fixed factor 2^77. -/
theorem compare_branch_scales (k : Nat) :
    (scale 1303 k)^401 ≤ (scale 250 k)^77 * 2^77 := by
  unfold scale
  rw [← Nat.pow_mul, ← Nat.pow_mul, ← Nat.pow_add]
  apply Nat.pow_le_pow_right (by decide)
  apply Nat.le_of_mul_le_mul_right (c := 250) _ (by decide)
  calc
    k/1303*401*250 ≤ k/1303*1303*77 := by
      rw [Nat.mul_assoc,Nat.mul_assoc]
      exact Nat.mul_le_mul_left _ (by decide)
    _ ≤ k*77 := Nat.mul_le_mul_right 77 (Nat.div_mul_le_self k 1303)
    _ ≤ (k/250*250+250)*77 :=
      Nat.mul_le_mul_right _ (Nat.le_of_lt (Nat.lt_div_mul_add (by decide)))
    _ = (k/250*77+77)*250 := by simp only [Nat.add_mul]; ac_rfl

/-- Combine the conductor-dependent branch at 77/250 and the rectangle
branch at 401/1303 even when the alternative changes on every dyadic block. -/
theorem global_two_prime_by_zero_test {A B start Z : Nat}
    (alternatives : ∀ k, start ≤ k →
      (block (2^k)).countP exceptional * (scale 1303 k)^401 ≤ A*2^k ∨
      (block (2^k)).countP exceptional * (scale 250 k)^77 ≤ B*2^k)
    (hz : 4 ≤ Z) :
    (E Z)^1303 ≤ (1303*(max A (B*2^77)+(2^start)^401)*2^1303*2^902)^1303 * Z^902 := by
  apply from_eventual_blocks (s := 401) (d := 1303) (by decide) _ hz
  intro k hk
  cases alternatives k hk with
  | inl normal =>
    exact Nat.le_trans normal (Nat.mul_le_mul_right _ (Nat.le_max_left ..))
  | inr close =>
    have rescale := Nat.mul_le_mul_left ((block (2^k)).countP exceptional) (compare_branch_scales k)
    rw [← Nat.mul_assoc] at rescale
    have paid := Nat.le_trans rescale (Nat.mul_le_mul_right _ close)
    rw [Nat.mul_right_comm B] at paid
    exact Nat.le_trans paid (Nat.mul_le_mul_right _ (Nat.le_max_right ..))

/-- Integer-power form for the genuine exceptional set, with separate
ordinary and attenuated analytic energy providers. -/
theorem global_two_prime_902_1303 {R : Type} [Field R] [LE R] [LT R] [Std.LawfulOrderLT R]
    [Std.IsLinearOrder R] [OrderedRing R] {A B D start Z : Nat}
    (blocks : ∀ k, start ≤ k → ClassEvidence R (block (2^k)))
    (discard : ∀ k h, (blocks k h).discards*(scale 1303 k)^401 ≤ D*2^k)
    (normal : ∀ k h, (blocks k h).normalEnergy.budget*(((scale 1303 k)^401 : Nat) : R) ≤
      ((A*2^k : Nat) : R)*(blocks k h).normal.height^2)
    (attenuated : ∀ k h, (blocks k h).attenuatedEnergy.budget*(((scale 1303 k)^401 : Nat) : R) ≤
      ((B*2^k : Nat) : R)*(blocks k h).attenuated.height^2)
    (hz : 4 ≤ Z) :
    (E Z)^1303 ≤ (1303*(A+B+D+(2^start)^401)*2^1303*2^902)^1303 * Z^902 :=
  global_from_analytic_inputs (s := 401) (d := 1303) (by decide) blocks discard normal attenuated hz

/-- With the uniform real-gap input all blocks use the constant-height class. -/
theorem uniform_gap_two_prime_902_1303 {R : Type} [Field R] [LE R] [LT R] [Std.LawfulOrderLT R]
    [Std.IsLinearOrder R] [OrderedRing R] {A D start Z : Nat}
    (blocks : ∀ k, start ≤ k → ArcData R (block (2^k)))
    (energy : ∀ k h, TierEnergy (blocks k h))
    (discard : ∀ k h, (block (2^k)).countP (blocks k h).bad*(scale 1303 k)^401 ≤ D*2^k)
    (normal : ∀ k h, (energy k h).budget*(((scale 1303 k)^401 : Nat) : R) ≤
      ((A*2^k : Nat) : R)*(blocks k h).height^2)
    (hz : 4 ≤ Z) :
    (E Z)^1303 ≤ (1303*(A+D+(2^start)^401)*2^1303*2^902)^1303 * Z^902 := by
  apply from_eventual_blocks (s := 401) (d := 1303) (C := A+D) (by decide) _ hz
  intro k h
  simpa only [Nat.add_mul] using (blocks k h).tier_count (energy k h) (discard k h) (normal k h)

/-- Exact localized version of the single-height reduction. The analytic
Fourier cost is K and every discarded progression is counted in the actual window. -/
theorem uniform_gap_window {R : Type} [Field R] [LE R] [LT R] [Std.LawfulOrderLT R]
    [Std.IsLinearOrder R] [OrderedRing R] {X H K : Nat} (a : ArcData R (window X H))
    (t : TierEnergy a) (periods : List Nat)
    (cover : ∀ n ∈ window X H, a.bad n → ∃ q ∈ periods, q ∣ n)
    (budget : t.budget ≤ (K : R)*a.height^2) :
    localE X H ≤ K+(periods.map (hits X H)).sum := by
  have disc := progression_budget periods a.bad cover
  have fit : t.budget*((1 : Nat) : R) ≤ (K : R)*a.height^2 := by
    simpa only [Semiring.natCast_one,Semiring.mul_one] using budget
  simpa only [localE,Nat.mul_one] using a.tier_count (s := 1) t
    (by simpa only [Nat.mul_one] using disc) fit

/-- An integer lower scale for the periods in the uniform-gap window.
The factor D absorbs the fixed small-conductor lcm in the analytic argument. -/
def gapPeriod (X D : Nat) := max 1 ((scale 1303 X.log2)^401/D)

theorem period_total {X H J : Nat} (jpos : 0<J) (periods : List Nat)
    (large : ∀ q∈periods, J≤q) :
    (periods.map (hits X H)).sum ≤ periods.length*(H/J+1) := by
  induction periods with
  | nil => simp
  | cons q qs ih =>
    have hq := large q (by simp)
    have part := hits_le X H (Nat.lt_of_lt_of_le jpos hq)
    have divs := Nat.div_le_div_left (a := H) hq jpos
    have rest := ih (fun a ha => large a (by simp [ha]))
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul]
    omega

/-- A power-scale form of the local uniform-gap theorem, for any rational
Fourier exponent alpha/beta exceeding 7/12. -/
theorem uniform_gap_window_rates {R : Type} [Field R] [LE R] [LT R]
    [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [OrderedRing R]
    {X H K D alpha beta : Nat} (_den : 0<beta) (_epsilon : 7*beta<12*alpha)
    (a : ArcData R (window X H)) (e : TierEnergy a) (periods : List Nat)
    (cover : ∀ n∈window X H, a.bad n → ∃ q∈periods, q ∣ n)
    (large : ∀ q∈periods, gapPeriod X D≤q)
    (fourier : e.budget ≤ (((K*upperScale X alpha beta : Nat) : R))*a.height^2) :
    localE X H ≤ K*upperScale X alpha beta + periods.length*(H/gapPeriod X D+1) := by
  have first := uniform_gap_window a e periods cover fourier
  have pos : 0 < gapPeriod X D := Nat.lt_of_lt_of_le (by decide : 0<1) (Nat.le_max_left ..)
  exact Nat.le_trans first (Nat.add_le_add_left (period_total pos periods large) _)

/-- For H ≤ X^(3/4), the certified saving 43/500 leaves the exponent
83/125 after the two-height window energy and progression budgets are supplied. -/
theorem local_two_prime_83_125 {R : Type} [Field R] [LE R] [LT R] [Std.LawfulOrderLT R]
    [Std.IsLinearOrder R] [OrderedRing R] {A B D X H : Nat}
    (hx : 0<X) (width : H^4≤X^3) (w : WindowData R X H 43 500 A B D) :
    (localE X H)^500 ≤ (A+B+D)^500 * X^332 := by
  have windowBudget := w.bound (by decide)
  rw [Nat.mul_pow] at windowBudget
  have lengths := Nat.pow_le_pow_left width 125
  rw [← Nat.pow_mul, ← Nat.pow_mul] at lengths
  change H^500 ≤ X^375 at lengths
  apply Nat.le_of_mul_le_mul_right (c := X^43) _ (Nat.pow_pos hx)
  rw [Nat.mul_assoc, ← Nat.pow_add]
  exact Nat.le_trans windowBudget (Nat.mul_le_mul_left _ lengths)

end SubSevenTenthsEffective1Plus1
