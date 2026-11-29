import GuthMaynardShort1Plus1.Windows
import GuthMaynardShort1Plus1.Density

namespace GuthMaynardShort1Plus1
open Std Lean.Grind
attribute [local instance] Semiring.natCast

variable {K : Type} [Field K] [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]

def precisionScale (s : Scale K) (a x : Nat) : K := (s.log x)^a

def tolerance (s : Scale K) (kind : Shape) (a x h : Nat) : K :=
  (unitSize kind x h : K) / precisionScale s a x

def dyadicDigits (n : Nat) : Nat := n.log2+1

/-- Growth laws for the ordinary logarithm and real powers. For n comparable to x,
any fixed multiple of (sqrt n + 1) times a fixed power of its binary digit count is
eventually below x, and below floor(x^θ) when θ > 1/2. -/
structure ScaleGrowth (s : Scale K) : Prop where
  log_le_digits : ∀ n, s.log n ≤ (dyadicDigits n : K)
  grows : ∀ θ : K, 0 < θ → θ < 1 → ∀ a : Nat, 0 < a → ∀ c k : Nat, ∃ x₀ : Nat,
    ∀ x h : Nat, x₀ ≤ x → PowerWindow s θ x h →
      0 < h ∧ 2*h ≤ x ∧ 3 ≤ precisionScale s a x ∧
      ∀ n, x ≤ n → n ≤ x+h →
        let size : K := (c : K)*((n.sqrt+1 : Nat) : K)*(dyadicDigits n : K)^k
        size ≤ (x : K) ∧ (1/2 < θ → size ≤ (h : K))

private theorem scale_pow_bound {a b : K} (ha : 0 ≤ a) (hb : a ≤ b) (k : Nat) :
    0 ≤ a^k ∧ a^k ≤ b^k := by
  induction k with
  | zero => simp [Semiring.pow_zero, OrderedRing.zero_le_one]
  | succ k ih =>
    have first := OrderedRing.mul_le_mul_of_nonneg_right ih.2 ha
    have second := OrderedRing.mul_le_mul_of_nonneg_left hb (Std.le_trans ih.1 ih.2)
    rw [Semiring.pow_succ, Semiring.pow_succ]
    exact ⟨OrderedRing.mul_nonneg ih.1 ha, Std.le_trans first second⟩

theorem powerBudget_scaled (s : Scale K) (growth : ScaleGrowth s) {x n : Nat} (hx : x ≤ n)
    (a : Nat) : powerBudget s.log n * precisionScale s a x ≤
    (2 : K)*((n.sqrt+1 : Nat) : K)*(dyadicDigits n : K)^(a+3) := by
  let b : K := (dyadicDigits n : K)
  have ⟨_,sq⟩ := scale_pow_bound (s.log_nonneg n) (growth.log_le_digits n) 2
  have ⟨nonneg,pw⟩ := scale_pow_bound (s.log_nonneg x)
    (Std.le_trans (s.log_mono x n hx) (growth.log_le_digits n)) a
  have c0 := OrderedRing.natCast_nonneg (R := K) (a := positionBound n)
  have u := OrderedRing.mul_le_mul_of_nonneg_right sq nonneg
  have v := OrderedRing.mul_le_mul_of_nonneg_left pw (OrderedRing.sq_nonneg (a := b))
  have bound := OrderedRing.mul_le_mul_of_nonneg_left (Std.le_trans u v) c0
  have cast : (positionBound n : K) = 2*((n.sqrt+1 : Nat) : K)*b := by
    simp only [positionBound, Semiring.natCast_mul, b, dyadicDigits]
    grind
  simp only [powerBudget, precisionScale, cast]
  rw [Semiring.pow_succ (n := a+2), Semiring.pow_succ (n := a+1), Semiring.pow_succ (n := a)]
  change _ ≤ 2 * _ * (b^a*b*b*b)
  change _ ≤ (positionBound n : K) * (b^2 * b^a) at bound
  rw [cast] at bound
  grind

theorem ScaleGrowth.eventually_large {s : Scale K} (growth : ScaleGrowth s) (θ : K)
    (pos : 0 < θ) (short : θ < 1) (a : Nat) (ha : 0 < a) : ∃ x₀ : Nat,
    ∀ x h : Nat, x₀ ≤ x → PowerWindow s θ x h →
      0 < h ∧ 2*h ≤ x ∧ 3 ≤ precisionScale s a x ∧
      ∀ n ∈ window x h,
        powerBudget s.log n ≤ tolerance s .unrestricted a x h ∧
        (1/2 < θ → powerBudget s.log n ≤ tolerance s .centered a x h) := by
  obtain ⟨x₀,large⟩ := growth.grows θ pos short a ha 2 (a+3)
  refine ⟨x₀, fun x h hx wh => ?_⟩
  obtain ⟨hpos,hlen,hL,numeric⟩ := large x h hx wh
  refine ⟨hpos,hlen,hL, fun n hn => ?_⟩
  have ⟨lower,upper,_,_⟩ := mem_window.mp hn
  have step := powerBudget_scaled s growth (Nat.le_of_lt lower) a
  have ⟨whole,near⟩ := numeric n (Nat.le_of_lt lower) upper
  have two : ((2 : Nat) : K) = 2 := by grind
  rw [two] at whole near
  have hposL : 0 < precisionScale s a x := by grind
  have divide (u : K) (bound : powerBudget s.log n * precisionScale s a x ≤ u) :
      powerBudget s.log n ≤ u/precisionScale s a x := by
    apply (Field.IsOrdered.mul_le_mul_iff_of_pos_right hposL).mp
    rw [Field.div_mul_cancel (show precisionScale s a x ≠ 0 by grind)]
    exact bound
  exact ⟨divide _ (Std.le_trans step whole), fun ht => divide _ (Std.le_trans step (near ht))⟩

/-- Coefficient mean square of the actual major contribution minus the singular model.
For L=(log x)^a and U the model scale this is O(h U² / L³). -/
structure InghamGuthMaynardMajorArc (s : Scale K) (kind : Shape) (arc : ArcCoefficients K)
    (threshold : K) : Prop where
  estimate : ∀ θ : K, threshold < θ → θ < 1 → ∀ a : Nat, 0 < a →
    ∃ C : K, 0 < C ∧ ∃ x₀ : Nat, ∀ x h : Nat, x₀ ≤ x → PowerWindow s θ x h →
      majorEnergy s kind arc a x h * precisionScale s a x ≤
        C * (h : K) * (tolerance s kind a x h)^2

/-- Short-sum peak/Parseval control, or local spectral mass for a long sum.
At the two requested thresholds these are explicit additional analytic inputs. -/
structure ShortMinorArcBound (s : Scale K) (kind : Shape) (arc : ArcCoefficients K)
    (threshold : K) : Prop where
  estimate : ∀ θ : K, threshold < θ → θ < 1 → ∀ a : Nat, 0 < a →
    ∃ C : K, 0 < C ∧ ∃ x₀ : Nat, ∀ x h : Nat, x₀ ≤ x → PowerWindow s θ x h →
      ∃ budget : K, MinorEstimate (window x h) h (minor s kind arc a x h) budget kind ∧
        budget * precisionScale s a x ≤ C * (h : K) * (tolerance s kind a x h)^2

/-- Fixed θ and all requested log powers, uniformly in the starting integer x. -/
def ShortIntervalConclusion (s : Scale K) (kind : Shape) (θ : K) : Prop :=
  ∀ a : Nat, 0 < a → ∃ C : K, 0 < C ∧ ∃ x₀ : Nat,
    ∀ x h : Nat, x₀ ≤ x → PowerWindow s θ x h →
    ∃ E : List Nat, E ⊆ window x h ∧ E.Nodup ∧
      (E.length : K) * precisionScale s a x ≤ C * (h : K) ∧
      ∀ n ∈ window x h, n ∉ E → representation kind n h ∧
        -(2*tolerance s kind a x h) ≤ primeConvolution kind s.log x h n - model s kind x h n ∧
        primeConvolution kind s.log x h n - model s kind x h n ≤ 2*tolerance s kind a x h

theorem short_interval_of_arc_bounds (s : Scale K) (kind : Shape) (arc : ArcCoefficients K)
    (growth : ScaleGrowth s) {majorFrom minorFrom θ : K}
    (ma : InghamGuthMaynardMajorArc s kind arc majorFrom)
    (mi : ShortMinorArcBound s kind arc minorFrom)
    (hm : majorFrom < θ) (hi : minorFrom < θ) (ht : 0 < θ) (short : θ < 1)
    (centered : kind = .centered → 1/2 < θ) : ShortIntervalConclusion s kind θ := by
  intro a ha
  obtain ⟨C, hC, xm, major⟩ := ma.estimate θ hm short a ha
  obtain ⟨D, hD, xi, minorBlock⟩ := mi.estimate θ hi short a ha
  obtain ⟨xg, regular⟩ := growth.eventually_large θ ht short a ha
  refine ⟨2*(C+D), by grind, max xg (max xm xi), ?_⟩
  intro x h large windowSize
  obtain ⟨hpos,hlen,hL,allow⟩ := regular x h (by omega) windowSize
  obtain ⟨budget, cert, saveMinor⟩ := minorBlock x h (by omega) windowSize
  have saveMajor := major x h (by omega) windowSize
  let L := precisionScale s a x
  let U : K := (unitSize kind x h : K)
  let d := tolerance s kind a x h
  have Upos : 0 < U := by
    have unn : 0 < unitSize kind x h := by cases kind <;> simp [unitSize] <;> omega
    have c := OrderedRing.natCast_lt_natCast_of_lt (R := K) _ _ unn
    simpa [U, Semiring.natCast_zero] using c
  have Lpos : 0 < L := by change 0 < precisionScale s a x; grind
  have ident : d*L = U := Field.div_mul_cancel (show L ≠ 0 by grind)
  have dpos : 0 < d := by
    have eq : d = U*L⁻¹ := Field.div_eq_mul_inv ..
    rw [eq]
    exact OrderedRing.mul_pos Upos (Field.IsOrdered.inv_pos_iff.mpr Lpos)
  have pp (n : Nat) (hn : n ∈ window x h) : powerBudget s.log n ≤ d := by
    obtain ⟨whole,near⟩ := allow n hn
    cases kind with
    | centered => exact near (centered rfl)
    | unrestricted => exact whole
  have floor (n : Nat) (hn : n ∈ window x h) : 2*d < model s kind x h n := by
    have low : (3 : K) ≤ L := hL
    have prod := OrderedRing.mul_le_mul_of_nonneg_left low (Std.le_of_lt dpos)
    have mf : U ≤ model s kind x h n := model_floor s kind hlen hn
    grind
  obtain ⟨E, sub, nd, charge, good⟩ := strip_and_count s kind arc a x h dpos cert pp floor
  refine ⟨E, sub, nd, ?_, good⟩
  have spent := OrderedRing.mul_le_mul_of_nonneg_right charge (Std.le_of_lt Lpos)
  have dsq : 0 < d^2 := by have := OrderedRing.mul_pos dpos dpos; grind
  apply (Field.IsOrdered.mul_le_mul_iff_of_pos_right dsq).mp
  change majorEnergy s kind arc a x h * L ≤ C * (h : K) * d^2 at saveMajor
  change budget * L ≤ D * (h : K) * d^2 at saveMinor
  change (E.length : K) * d^2 * L ≤ 2 * (majorEnergy s kind arc a x h+budget) * L at spent
  change (E.length : K) * L * d^2 ≤ 2*(C+D)*(h : K)*d^2
  grind

theorem centered_short_goldbach (s : Scale K) (arc : ArcCoefficients K) (growth : ScaleGrowth s)
    (ma : InghamGuthMaynardMajorArc s .centered arc (17/30))
    (mi : ShortMinorArcBound s .centered arc (17/30)) {θ : K}
    (lo : 17/30 < θ) (hi : θ < 1) : ShortIntervalConclusion s .centered θ :=
  short_interval_of_arc_bounds s .centered arc growth ma mi lo lo (by grind) hi (by grind)

/-- A full-convolution minor estimate at the indicated threshold is indispensable. -/
theorem unrestricted_short_goldbach (s : Scale K) (arc : ArcCoefficients K) (growth : ScaleGrowth s)
    {threshold θ : K} (ma : InghamGuthMaynardMajorArc s .unrestricted arc 0)
    (mi : ShortMinorArcBound s .unrestricted arc threshold)
    (ht : 0 < θ) (lo : threshold < θ) (hi : θ < 1) : ShortIntervalConclusion s .unrestricted θ :=
  short_interval_of_arc_bounds s .unrestricted arc growth ma mi ht lo ht hi (by intro h; cases h)

theorem unrestricted_candidate (s : Scale K) (arc : ArcCoefficients K) (growth : ScaleGrowth s)
    (ma : InghamGuthMaynardMajorArc s .unrestricted arc 0)
    (mi : ShortMinorArcBound s .unrestricted arc (17/90)) {θ : K}
    (lo : 17/90 < θ) (hi : θ < 1) : ShortIntervalConclusion s .unrestricted θ :=
  unrestricted_short_goldbach s arc growth ma mi (by grind) lo hi

end GuthMaynardShort1Plus1
