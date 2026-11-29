import UnitBoundedRigidity.Squarefree

namespace UnitBoundedRigidity
open Mask

/-! The diagonalization uses the entire Boolean lattice. Only the admissible
coefficients and the completing-square sum are truncated at D. -/

private theorem local_reciprocal (p : Site) : 1 + p.h⁻¹ = p.g⁻¹ := by
  apply Eq.symm
  apply Rat.inv_eq_of_mul_eq_one
  have hr := p.h_relation
  have hc := Rat.mul_inv_cancel p.h (Rat.ne_of_gt p.h_pos)
  grind

/-- Euler product expansion of 1/g over the divisors of k. -/
theorem mobius_inversion_g_h (k : Mask s) :
    1 / k.g = subSum k (fun j => 1 / j.h) := by
  simp only [Rat.div_def, Rat.one_mul]
  induction k with
  | nil => rfl
  | @bit p s b k ih =>
    cases b
    · exact ih
    · simp only [g, h, subSum, ite_true, Bool.false_eq_true, ite_false]
      simp only [Rat.inv_mul_rev]
      have flip (j : Mask s) : j.h⁻¹ * p.h⁻¹ = p.h⁻¹ * j.h⁻¹ := Rat.mul_comm ..
      simp only [flip, subSum_scale, ← ih, ← local_reciprocal]
      grind

private theorem meet_times_join (d e : Mask s) : (meet d e).g * (join d e).g = d.g * e.g := by
  induction d with
  | nil => cases e; rfl
  | @bit p _ a d ih =>
    cases e with | bit b e =>
      have he := ih e
      cases a <;> cases b <;> simp [meet,join,g] <;> grind

private theorem kernel_factor (d e : Mask s) :
    d.g * e.g * total s (fun j => inc j d * inc j e * j.h⁻¹) = (join d e).g := by
  have hsum := mobius_inversion_g_h (meet d e)
  simp only [Rat.div_def, Rat.one_mul, subSum_inc, inc_meet] at hsum
  rw [← hsum, ← meet_times_join]
  have hc := Rat.mul_inv_cancel _ (Rat.ne_of_gt (g_pos (meet d e)))
  grind

def transformed (weights : Mask s → Rat) (j : Mask s) : Rat :=
  above j (fun d => weights d * d.g)

def quadratic (weights : Mask s → Rat) : Rat :=
  total s (fun d => total s (fun e => weights d * weights e * (join d e).g))

private theorem expand_row (j : Mask s) (x : Mask s → Rat) :
    (above j x)^2 / j.h =
      total s (fun d => total s (fun e => (x d * x e) * (inc j d * inc j e * j.h⁻¹))) := by
  let a (d : Mask s) := inc j d * x d
  have entry (d e : Mask s) :
      (x d * x e) * (inc j d * inc j e * j.h⁻¹) = a d * (a e * j.h⁻¹) := by
    dsimp [a]; grind
  simp only [entry, total_scale, total_mul_right]
  rw [above_inc]
  change (total s a)^2 / j.h = _
  simp only [Rat.div_def]
  grind

private theorem diagonal (weights : Mask s → Rat) :
    quadratic weights = total s (fun j => (transformed weights j)^2 / j.h) := by
  let x (d : Mask s) := weights d * d.g
  let term (j d e : Mask s) := (x d * x e) * (inc j d * inc j e * j.h⁻¹)
  symm
  calc
    _ = total s (fun j => total s (fun d => total s (fun e => term j d e))) :=
      total_congr (fun j => expand_row j x)
    _ = total s (fun d => total s (fun j => total s (fun e => term j d e))) := total_swap ..
    _ = total s (fun d => total s (fun e => total s (fun j => term j d e))) :=
      total_congr (fun d => total_swap s s (fun j e => term j d e))
    _ = quadratic weights := by
      apply total_congr
      intro d
      apply total_congr
      intro e
      dsimp only [term]
      rw [total_scale, ← kernel_factor d e]
      dsimp [x]
      grind

/-- Exact quadratic form and the normalization functional in the new coordinates. -/
theorem selberg_quadratic_diagonalization (weights : Mask s → Rat) :
    quadratic weights = total s (fun j => (transformed weights j)^2 / j.h) ∧
    weights (empty s) = total s (fun j => j.mu * transformed weights j) := by
  refine ⟨diagonal weights, ?_⟩
  have hi := signed_inversion (empty s) (fun d => weights d * d.g)
  simpa only [transformed, above_empty, g_empty, mu_empty, Rat.one_mul, Rat.mul_one] using hi.symm

def cutoff (D : Nat) (k : Mask s) : Rat := if k.value ≤ D then 1 else 0

def truncatedH (D : Nat) (k : Mask s) : Rat := k.h * cutoff D k

def normalizer (s : List Site) (D : Nat) : Rat := total s (truncatedH D)

private theorem cutoff_nonneg (D : Nat) (k : Mask s) : 0 ≤ cutoff D k := by
  unfold cutoff; split <;> decide

private theorem truncated_nonneg (D : Nat) (k : Mask s) : 0 ≤ truncatedH D k :=
  Rat.mul_nonneg (Rat.le_of_lt k.h_pos) (cutoff_nonneg D k)

theorem normalizer_pos (s) {D} (hD : 1 ≤ D) : 0 < normalizer s D := by
  have he := term_le_total (truncated_nonneg D) (empty s)
  have hu : truncatedH D (empty s) = 1 := by simp [truncatedH,cutoff,hD]
  rw [hu] at he
  unfold normalizer
  grind

def Supported (D : Nat) (weights : Mask s → Rat) : Prop :=
  ∀ d, D < d.value → weights d = 0

private theorem transformed_supported {D} {weights : Mask s → Rat} (hs : Supported D weights) :
    Supported D (transformed weights) := by
  intro j hj
  exact above_supported (fun d hd => by simp [hs d hd]) j hj

/-- Möbius inverse of the proposed minimizing coordinates, divided by g(d). -/
def optimal (D : Nat) (d : Mask s) : Rat :=
  (d.mu * above d (truncatedH D) / normalizer s D) / d.g

theorem optimal_normalized (s) {D} (hD : 1 ≤ D) : optimal D (empty s) = 1 := by
  have hc := Rat.mul_inv_cancel _ (Rat.ne_of_gt (normalizer_pos s hD))
  simpa only [optimal, mu_empty, g_empty, above_empty, Rat.one_mul, Rat.div_def,
    (show (1 : Rat)⁻¹ = 1 from Rat.inv_eq_of_mul_eq_one (Rat.one_mul 1)), Rat.mul_one, normalizer] using hc

theorem optimal_supported (s) (D) : Supported D (optimal (s := s) D) := by
  intro d hd
  have ht : ∀ k : Mask s, D < k.value → truncatedH D k = 0 := by
    intro k hk
    simp [truncatedH, cutoff, Nat.not_le_of_gt hk]
  simp [optimal, above_supported ht d hd, Rat.div_def]

theorem optimal_coordinates (D : Nat) (j : Mask s) :
    transformed (optimal D) j = j.mu * truncatedH D j / normalizer s D := by
  unfold transformed
  have entry (d : Mask s) : optimal D d * d.g =
      (normalizer s D)⁻¹ * (d.mu * above d (truncatedH D)) := by
    unfold optimal
    rw [Rat.div_mul_cancel (Rat.ne_of_gt d.g_pos), Rat.div_def, Rat.mul_comm]
  simp only [entry, above_scale, signed_inversion, Rat.div_def]
  exact Rat.mul_comm ..

def squareRemainder (D : Nat) (weights : Mask s → Rat) : Rat :=
  total s (fun j => truncatedH D j *
    (transformed weights j / j.h - j.mu / normalizer s D)^2)

private theorem square_expansion (h m y G : Rat) (hp : 0 < h) (hm : m = 1 ∨ m = -1) :
    h * (y/h - m/G)^2 = y^2/h + ((-2) * G⁻¹) * (m*y) + (G⁻¹)^2 * h := by
  have hc := Rat.mul_inv_cancel h (Rat.ne_of_gt hp)
  simp only [Rat.div_def]
  rcases hm with rfl | rfl <;> grind

private theorem complete_square {weights : Mask s → Rat} {D} (hs : Supported D weights)
    (h₁ : weights (empty s) = 1) (hD : 1 ≤ D) :
    quadratic weights - 1 / normalizer s D = squareRemainder D weights := by
  let G := normalizer s D
  let y := transformed weights
  have entry (j : Mask s) : truncatedH D j * (y j / j.h - j.mu / G)^2 =
      (y j)^2 / j.h + ((-2)*G⁻¹) * (j.mu * y j) + (G⁻¹)^2 * truncatedH D j := by
    by_cases hj : j.value ≤ D
    · simpa only [truncatedH, cutoff, ite_eq_left hj, Rat.mul_one] using
        square_expansion j.h j.mu (y j) G j.h_pos j.mu_sign
    · have hz : y j = 0 := transformed_supported hs j (by omega)
      simp [hz, truncatedH, cutoff, hj, Rat.div_def, Rat.pow_succ, Rat.add_zero]
  have ⟨hq, hlin⟩ := selberg_quadratic_diagonalization weights
  change quadratic weights = total s (fun j => (y j)^2 / j.h) at hq
  change weights (empty s) = total s (fun j => j.mu * y j) at hlin
  change quadratic weights - 1/G = total s (fun j => truncatedH D j * (y j / j.h - j.mu/G)^2)
  simp only [entry, total_add, total_scale, ← hq, ← hlin, h₁]
  change quadratic weights - 1/G = quadratic weights + _ + (G⁻¹)^2 * G
  have hc := Rat.mul_inv_cancel G (Rat.ne_of_gt (normalizer_pos s hD))
  simp only [Rat.div_def]; grind

private theorem remainder_nonneg (D) (weights : Mask s → Rat) : 0 ≤ squareRemainder D weights :=
  total_nonneg s (fun j => Rat.mul_nonneg (truncated_nonneg D j) (square_nonneg _))

private theorem optimum_remainder_zero (s) (D) : squareRemainder D (optimal (s := s) D) = 0 := by
  rw [squareRemainder, ← total_zero s]
  apply total_congr
  intro j
  rw [optimal_coordinates]
  by_cases hj : j.value ≤ D
  · have hc := Rat.mul_inv_cancel _ (Rat.ne_of_gt j.h_pos)
    simp only [truncatedH, cutoff, ite_eq_left hj, Rat.mul_one, Rat.div_def]
    grind
  · simp [truncatedH, cutoff, hj]

/-- Exact excess, its sign, and attainment by the normalized supported coefficients. -/
theorem selberg_constrained_minimum {D} (hD : 1 ≤ D) (weights : Mask s → Rat)
    (hs : Supported D weights) (h₁ : weights (empty s) = 1) :
    quadratic weights - 1 / normalizer s D = squareRemainder D weights ∧
    0 ≤ squareRemainder D weights ∧
    1 / normalizer s D ≤ quadratic weights ∧
    quadratic (optimal (s := s) D) = 1 / normalizer s D := by
  have he := complete_square hs h₁ hD
  have hn := remainder_nonneg D weights
  have ho := complete_square (optimal_supported s D) (optimal_normalized s hD) hD
  rw [optimum_remainder_zero] at ho
  exact ⟨he, hn, by grind, by grind⟩


/-- Sum over masks v with no selected coordinate in common with d. -/
def complementSum (d : Mask s) (f : Mask s → Rat) : Rat :=
  match d with
  | .nil => f .nil
  | .bit false d => complementSum d (fun v => f (.bit false v)) +
                    complementSum d (fun v => f (.bit true v))
  | .bit true d => complementSum d (fun v => f (.bit false v))

private def disjoint : Mask s → Mask s → Bool
  | .nil, .nil => true
  | .bit a d, .bit b v => !(a && b) && disjoint d v

private theorem complement_scale (d : Mask s) (a : Rat) (f : Mask s → Rat) :
    complementSum d (fun v => a * f v) = a * complementSum d f := by
  induction d with
  | nil => rfl
  | bit b d ih => cases b <;> simp only [complementSum, ih] <;> grind

private theorem complement_congr (d : Mask s) {f u : Mask s → Rat}
    (hf : ∀ v, disjoint d v = true → f v = u v) : complementSum d f = complementSum d u := by
  induction d with
  | nil => exact hf .nil rfl
  | bit b d ih =>
    cases b <;> simp only [complementSum]
    · congr 1
      · exact ih (fun v hv => hf (.bit false v) (by simpa [disjoint] using hv))
      · exact ih (fun v hv => hf (.bit true v) (by simpa [disjoint] using hv))
    · exact ih (fun v hv => hf (.bit false v) (by simpa [disjoint] using hv))

private theorem disjoint_product (d v : Mask s) (hd : disjoint d v = true) :
    (join d v).value = d.value * v.value := by
  induction d with
  | nil => cases v; rfl
  | @bit p _ a d ih =>
    cases v with | bit b v =>
      cases a <;> cases b <;> simp [disjoint] at hd <;>
        simp [join, value, ih v hd, Nat.mul_assoc, Nat.mul_left_comm]

/-- Weighted extensions k = d ∪ v with v disjoint from d. -/
private def extensions (d : Mask s) (f : Mask s → Rat) : Rat :=
  complementSum d (fun v => v.h * f (join d v))

private theorem extensions_false (p : Site) (d : Mask s) (f : Mask (p :: s) → Rat) :
    extensions (.bit false d) f =
      extensions d (fun k => f (.bit false k)) + p.h * extensions d (fun k => f (.bit true k)) := by
  simp [extensions, complementSum, join, h, Rat.mul_assoc, complement_scale]

private theorem extensions_true (p : Site) (d : Mask s) (f : Mask (p :: s) → Rat) :
    extensions (.bit true d) f = extensions d (fun k => f (.bit true k)) := by
  simp [extensions, complementSum, join, h]

private theorem weighted_multiples (d : Mask s) (f : Mask s → Rat) :
    above d (fun k => k.h * f k) = d.h * extensions d f := by
  induction d with
  | nil => simp [above, extensions, complementSum, h, join]
  | @bit p s b d ih =>
    cases b <;> simp [above, h, Rat.mul_assoc, above_scale, extensions_false,
      extensions_true, ih] <;> grind

private theorem divisor_factor (d : Mask s) : d.g * subSum d h = d.h := by
  induction d with
  | nil => simp [g, h, subSum]
  | @bit p s b d ih =>
    have hp := p.h_relation
    cases b <;> simp [g, h, subSum, subSum_scale, ih] <;> grind

/-- Each mask k is counted once by k ↦ (k ∩ d, k outside d).
    Summing in those coordinates factors the weight of each pair. -/
private theorem packing (d : Mask s) (f : Mask s → Rat) :
    total s (fun k => k.h * f (join d k)) = subSum d h * extensions d f := by
  induction d with
  | nil => simp [total, subSum, h, extensions, complementSum, join]
  | @bit p s b d ih =>
    have h₀ := ih (fun k => f (.bit (p := p) false k))
    have h₁ := ih (fun k => f (.bit (p := p) true k))
    cases b <;> simp [total, subSum, h, join, Rat.mul_assoc, total_scale, subSum_scale,
      extensions_false, extensions_true] <;> grind

private theorem extensions_cutoff (D) (d : Mask s) :
    extensions d (cutoff D) =
      complementSum d (fun v => if v.value ≤ D / d.value then v.h else 0) := by
  apply complement_congr
  intro v hv
  simp only [cutoff, disjoint_product d v hv, Nat.le_div_iff_mul_le (value_pos d),
    Nat.mul_comm v.value d.value]
  split <;> simp

private theorem optimal_factor (D) (d : Mask s) :
    optimal D d = d.mu / normalizer s D * subSum d h * extensions d (cutoff D) := by
  have hc := Rat.mul_inv_cancel d.g (Rat.ne_of_gt d.g_pos)
  have hd := divisor_factor d
  have hw : above d (truncatedH D) = d.h * extensions d (cutoff D) := weighted_multiples d _
  simp only [optimal, hw, ← hd, Rat.div_def]
  grind

/-- The usual closed coefficient formula with the numerical D/d cutoff. -/
theorem selberg_weight_formula (D) (d : Mask s) :
    optimal D d = d.mu / normalizer s D * subSum d h *
      complementSum d (fun v => if v.value ≤ D / d.value then v.h else 0) := by
  rw [optimal_factor, extensions_cutoff]

/-- The numerator without its sign is the mass of a subset of the truncated masks. -/
theorem selberg_weights_le_one {D} (hD : 1 ≤ D) (d : Mask s) : (optimal D d).abs ≤ 1 := by
  let packed := total s (fun k => k.h * cutoff D (join d k))
  have hp : 0 ≤ packed := total_nonneg s (fun k =>
    Rat.mul_nonneg (Rat.le_of_lt k.h_pos) (cutoff_nonneg D _))
  have hle : packed ≤ normalizer s D := by
    apply total_mono
    intro k
    apply Rat.mul_le_mul_of_nonneg_left _ (Rat.le_of_lt k.h_pos)
    have hk := value_join_ge d k
    unfold cutoff
    split <;> split <;> first | decide | omega
  have he : optimal D d = (d.mu / normalizer s D) * packed := by
    rw [optimal_factor]
    dsimp only [packed]
    rw [packing, Rat.mul_assoc]
  have hG := normalizer_pos s hD
  have hc := Rat.mul_inv_cancel _ (Rat.ne_of_gt hG)
  have hi := Rat.le_of_lt (Rat.inv_pos.mpr hG)
  have hup := Rat.mul_le_mul_of_nonneg_right hle hi
  have hlo := Rat.mul_nonneg hp hi
  rw [he, Rat.div_def, abs_le_iff]
  rcases d.mu_sign with hs | hs <;> rw [hs] <;> grind

/-- V evaluated on a divisibility-flag vector. -/
def flagSieve (weights : Mask s → Rat) (flags : Mask s) : Rat :=
  (subSum flags weights)^2

private theorem unit_mask (d : Mask s) (hu : d.value = 1) : d = empty s := by
  induction d with
  | nil => rfl
  | @bit p s b d ih =>
    cases b
    · exact congrArg (bit false) (ih hu)
    · change p.prime * d.value = 1 at hu
      have hp := p.isPrime.1
      have := Nat.le_mul_of_pos_right p.prime (value_pos d)
      omega

private theorem single_empty (s) (a : Rat) :
    total s (fun d => if d = empty s then a else 0) = a := by
  induction s with
  | nil => simp [total, empty]
  | cons p s ih => simp [total, empty, ih, Rat.add_zero]

/-- V(k) as a sum over the selected squarefree divisors that divide the integer k. -/
def integerSieve (weights : Mask s → Rat) (k : Nat) : Rat :=
  (total s (fun d => if d.value ∣ k then weights d else 0))^2

theorem selberg_pointwise_sieve_bound (weights : Mask s → Rat) (h₁ : weights (empty s) = 1)
    (k : Nat) : 0 ≤ integerSieve weights k ∧
    (Nat.gcd k (primeProduct s) = 1 → integerSieve weights k = (weights (empty s))^2 ∧
      integerSieve weights k = 1) := by
  refine ⟨square_nonneg _, fun coprime => ?_⟩
  have he (d : Mask s) : (if d.value ∣ k then weights d else 0) =
      (if d = empty s then weights (empty s) else 0) := by
    by_cases hd : d.value ∣ k
    · have hu := Nat.dvd_gcd hd (value_dvd_product d)
      rw [coprime] at hu
      simp [unit_mask d (Nat.eq_one_of_dvd_one hu)]
    · have hn : d ≠ empty s := fun he => hd (by simp [he])
      simp [hd, hn]
  simp only [integerSieve, he, single_empty, h₁]
  exact ⟨True.intro, by decide +kernel⟩


private theorem incident_probability (d e : Mask s) :
    total s (fun k => inc d k * inc e k * independentMass k) = (join d e).g := by
  induction d with
  | nil => cases e; simp [total, inc, independentMass, join, g]
  | @bit p s a d ih =>
    cases e with | bit b e =>
      have factor (u : Rat) (k : Mask s) :
          inc d k * inc e k * (u * independentMass k) =
          u * (inc d k * inc e k * independentMass k) := by grind
      cases a <;> cases b <;> simp [total, inc, independentMass, bitProbability, join, g,
        factor, total_scale, ih e] <;> grind

/-- The independent Bernoulli expectation is exactly the lcm quadratic form. -/
theorem selberg_independent_mean (weights : Mask s → Rat) :
    total s (fun k => independentMass k * flagSieve weights k) = quadratic weights := by
  let term (k d e : Mask s) := (weights d * weights e) * (inc d k * inc e k * independentMass k)
  have row (k : Mask s) : independentMass k * flagSieve weights k =
      total s (fun d => total s (fun e => term k d e)) := by
    let a (d : Mask s) := inc d k * weights d
    have he (d e : Mask s) : term k d e = a d * (a e * independentMass k) := by
      dsimp [term, a]; grind
    simp only [he, total_scale, total_mul_right, flagSieve, subSum_inc]
    change independentMass k * (total s a)^2 = _
    grind
  calc
    _ = total s (fun k => total s (fun d => total s (fun e => term k d e))) := total_congr row
    _ = total s (fun d => total s (fun k => total s (fun e => term k d e))) := total_swap ..
    _ = total s (fun d => total s (fun e => total s (fun k => term k d e))) :=
      total_congr (fun d => total_swap s s (fun k e => term k d e))
    _ = quadratic weights := by simp only [term, total_scale, incident_probability, quadratic]

theorem optimal_independent_mean (s) {D} (hD : 1 ≤ D) :
    total s (fun k => independentMass k * flagSieve (optimal D) k) = 1 / normalizer s D := by
  rw [selberg_independent_mean]
  exact (selberg_constrained_minimum hD _ (optimal_supported s D) (optimal_normalized s hD)).2.2.2


private theorem disjoint_meet (d v : Mask s) : disjoint d v = true ↔ meet d v = empty s := by
  induction d with
  | nil => cases v; simp [meet, empty, disjoint]
  | bit a d ih =>
    cases v with | bit b v =>
      cases a <;> cases b <;> simp [meet, disjoint, empty, ih v]

private theorem complement_as_total (d : Mask s) (f : Mask s → Rat) :
    complementSum d f = total s (fun v => if disjoint d v then f v else 0) := by
  induction d with
  | nil => simp [complementSum, total, disjoint]
  | bit a d ih => cases a <;> simp [complementSum, total, disjoint, ih, Rat.add_zero]

/-- With distinct prime labels the complementary masks give exactly the gcd=1 condition. -/
theorem selberg_weight_formula_arithmetic (D : Nat) (d : Mask s) (hs : DistinctPrimes s) :
    optimal D d = d.mu / normalizer s D * subSum d h *
      total s (fun v => if Nat.gcd d.value v.value = 1 ∧ v.value ≤ D / d.value then v.h else 0) := by
  rw [selberg_weight_formula, complement_as_total]
  apply congrArg (fun x => (d.mu / normalizer s D * subSum d h) * x)
  apply total_congr
  intro v
  have hc : disjoint d v = true ↔ Nat.gcd d.value v.value = 1 := by
    rw [disjoint_meet, ← value_meet d v hs]
    exact ⟨fun e => by rw [e, value_empty], unit_mask _⟩
  by_cases hd : disjoint d v = true
  · simp [hd, hc.mp hd]
  · simp [hd, mt hc.mpr hd]

theorem integerSieve_eq_flagSieve (weights : Mask s → Rat) (hs : DistinctPrimes s) (k : Nat) :
    integerSieve weights k = flagSieve weights (divisorFlags s k) := by
  unfold integerSieve flagSieve
  rw [subSum_inc]
  apply congrArg (· ^ 2)
  apply total_congr
  intro d
  rw [incidence_flags d hs]
  split <;> simp

/-- All prime inputs above the largest sieving prime pass the sieve. -/
theorem selberg_sieve_on_large_prime (weights : Mask s → Rat) (h₁ : weights (empty s) = 1)
    {w q : Nat} (small : ∀ p ∈ s, p.prime ≤ w) (hq : Prime q) (large : w < q) :
    integerSieve weights q = 1 := by
  have absent : q ∉ s.map Site.prime := by
    intro hm
    obtain ⟨p, hm, he⟩ := List.mem_map.mp hm
    have := small p hm
    omega
  exact ((selberg_pointwise_sieve_bound weights h₁ q).2
    (prime_coprime_product hq s absent)).2

end UnitBoundedRigidity
