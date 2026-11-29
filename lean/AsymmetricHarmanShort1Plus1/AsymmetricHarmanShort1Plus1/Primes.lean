import AsymmetricHarmanShort1Plus1.Fourier
import Init.Data.Nat.Sqrt.Lemmas
import Init.Data.List.Nat.Sum

namespace AsymmetricHarmanShort1Plus1
open Std Lean.Grind
attribute [local instance] Semiring.natCast

def Prime (p : Nat) : Prop := 2 ≤ p ∧ ∀ d, d ∣ p → d = 1 ∨ d = p

def PowerBase (m p : Nat) : Prop := p ≤ m ∧ Prime p ∧ ∃ k, 2 ≤ k ∧ m = p^k

def ProperPower (m : Nat) : Prop := ∃ p, PowerBase m p

inductive Shape where | centered | dyadic (y : Nat) deriving DecidableEq

/-- x and h are integers. Doubling gives the exact interval even for odd x. -/
def leftMask (kind : Shape) (x h i : Nat) : Bool :=
  match kind with
  | .centered => decide (x ≤ 2*i+2*h ∧ 2*i ≤ x+2*h)
  | .dyadic y => decide (y < i ∧ i ≤ 2*y)

def rightMask (kind : Shape) (x h i : Nat) : Bool :=
  match kind with
  | .centered => leftMask .centered x h i
  | .dyadic y => decide (x ≤ i+2*y ∧ i+y ≤ x+h)

def nearHalf (n h i : Nat) : Prop := 2*i ≤ n+2*h ∧ n ≤ 2*i+2*h

def representation (kind : Shape) (n h : Nat) : Prop :=
  ∃ p q, Prime p ∧ Prime q ∧ n = p+q ∧
    (match kind with
    | .centered => nearHalf n h p ∧ nearHalf n h q
    | .dyadic y => y < p ∧ p ≤ 2*y)

def window (x h : Nat) : List Nat :=
  (List.range' (x+1) h).filter fun n => decide (4 ≤ n ∧ n % 2 = 0)

theorem mem_window {n x h : Nat} :
    n ∈ window x h ↔ x < n ∧ n ≤ x+h ∧ 4 ≤ n ∧ n % 2 = 0 := by
  simp only [window, List.mem_filter, List.mem_range'_1, decide_eq_true_eq]; omega

theorem window_nodup (x h : Nat) : (window x h).Nodup :=
  List.Pairwise.filter _ (List.nodup_range' 1)

theorem centered_geometry {p q x h n : Nat} (hx : x ≤ n) (hs : n = p+q)
    (hp : leftMask .centered x h p = true) (hq : leftMask .centered x h q = true) :
    nearHalf n h p ∧ nearHalf n h q := by
  simp only [leftMask, decide_eq_true_eq] at hp hq
  unfold nearHalf
  omega

variable {K : Type} [Field K] [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]

/-- For a proper prime power the prime base is unique in the standard interpretation. -/
noncomputable def mangoldt (log : Nat → K) (n : Nat) : K := by
  classical
  exact if Prime n then log n else if h : ProperPower n then log h.choose else 0

omit [LT K] [LawfulOrderLT K] [OrderedRing K] in
theorem mangoldt_bounds (log : Nat → K) (pos : ∀ n, 0 ≤ log n)
    (mono : ∀ i j, i ≤ j → log i ≤ log j) (n : Nat) :
    0 ≤ mangoldt log n ∧ mangoldt log n ≤ log n := by
  classical
  unfold mangoldt
  split
  · exact ⟨pos _, Std.le_refl _⟩
  · split
    next h => exact ⟨pos _, mono _ _ h.choose_spec.1⟩
    next => exact ⟨Std.le_refl _, pos _⟩

noncomputable def pairWeight (kind : Shape) (log : Nat → K) (x h n i : Nat) : K :=
  if leftMask kind x h i && rightMask kind x h (n-i)
  then mangoldt log i * mangoldt log (n-i) else 0

noncomputable def primePairWeight (kind : Shape) (log : Nat → K) (x h n i : Nat) : K := by
  classical
  exact if Prime i ∧ Prime (n-i) then pairWeight kind log x h n i else 0

omit [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K] in
theorem prime_pair_weight_formula (kind : Shape) (log : Nat → K) (x h n i : Nat) :
    primePairWeight kind log x h n i =
      if (by classical exact decide (Prime i ∧ Prime (n-i))) &&
          leftMask kind x h i && rightMask kind x h (n-i)
      then log i * log (n-i) else 0 := by
  classical
  by_cases hp : Prime i ∧ Prime (n-i)
  · simp [hp, primePairWeight, pairWeight, mangoldt]
  · simp [hp, primePairWeight]

noncomputable def convolution (kind : Shape) (log : Nat → K) (x h n : Nat) : K :=
  total (List.range (n+1)) (pairWeight kind log x h n)

noncomputable def primeConvolution (kind : Shape) (log : Nat → K) (x h n : Nat) : K :=
  total (List.range (n+1)) (primePairWeight kind log x h n)

/-- Each bad position is a proper power or the reflection of a proper power. -/
private def powers (n : Nat) : List Nat :=
  (List.range (n.sqrt+1)).flatMap fun p => (List.range (n.log2+1)).map (p^·)

private theorem power_mem {m n : Nat} (hn : 0 < n) (hm : m ≤ n) (h : ProperPower m) :
    m ∈ powers n := by
  obtain ⟨p, _, hp, k, hk, rfl⟩ := h
  have hp2 := hp.1
  have square := Nat.le_trans (Nat.pow_le_pow_right (by omega : 0 < p) hk) hm
  have hpSmall : p ≤ n.sqrt := by
    apply Classical.byContradiction
    intro no
    have z := Nat.mul_self_le_mul_self (show n.sqrt+1 ≤ p by omega)
    have lim := Nat.lt_succ_sqrt n
    simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul] at square
    exact (Nat.not_lt_of_ge (Nat.le_trans z square)) lim
  have kSmall := (Nat.le_log2 (Nat.ne_of_gt hn)).mpr (Nat.le_trans (Nat.pow_le_pow_left hp2 k) hm)
  exact List.mem_flatMap.mpr ⟨p, List.mem_range.mpr (by omega),
    List.mem_map.mpr ⟨k, List.mem_range.mpr (by omega), rfl⟩⟩

private noncomputable def badPosition (n i : Nat) : Bool := by
  classical exact decide (ProperPower i ∨ ProperPower (n-i))

def positionBound (n : Nat) : Nat := 2*((n.sqrt+1)*(n.log2+1))

private theorem bad_count {n : Nat} (hn : 0 < n) :
    (((List.range (n+1)).filter (badPosition n)).length) ≤ positionBound n := by
  classical
  let xs := (List.range (n+1)).filter (badPosition n)
  have sub : xs ⊆ powers n ++ (powers n).map (n-·) := by
    intro i hi
    obtain ⟨mem, flag⟩ := List.mem_filter.mp hi
    have hi' : i ≤ n := Nat.le_of_lt_succ (List.mem_range.mp mem)
    rcases (of_decide_eq_true flag : ProperPower i ∨ ProperPower (n-i)) with hl | hr
    · exact List.mem_append.mpr (.inl (power_mem hn hi' hl))
    · exact List.mem_append.mpr (.inr (List.mem_map.mpr
        ⟨n-i, power_mem hn (Nat.sub_le n i) hr, by omega⟩))
  have nd : xs.Nodup := List.Pairwise.filter _ List.nodup_range
  have len := nd.length_le_of_subset sub
  simp only [List.length_append, List.length_map] at len
  have plen : (powers n).length = (n.sqrt+1)*(n.log2+1) := by
    simp [powers, List.length_flatMap, List.map_const', List.sum_replicate_nat]
  change xs.length ≤ 2*((n.sqrt+1)*(n.log2+1))
  omega

private theorem masked_cap (xs : List Nat) (flag : Nat → Bool) (cap : K) :
    total xs (fun i => if flag i then cap else 0) = ((xs.filter flag).length : K)*cap := by
  induction xs with
  | nil => simp [total, Semiring.natCast_zero, Semiring.zero_mul]
  | cons i xs ih =>
    cases h : flag i <;> simp [total, h, Semiring.natCast_succ] at ih ⊢ <;> grind

private theorem total_diff (xs : List Nat) (f g : Nat → K) :
    total xs (fun i => f i - g i) = total xs f - total xs g := by
  induction xs with
  | nil => simp [total]; grind
  | cons i xs ih => simp only [total, List.map_cons, List.sum_cons] at *; grind

def powerBudget (log : Nat → K) (n : Nat) : K := (positionBound n : K)*(log n)^2

theorem prime_power_stripping (kind : Shape) (log : Nat → K) (pos : ∀ n, 0 ≤ log n)
    (mono : ∀ i j, i ≤ j → log i ≤ log j) (x h n : Nat) (hn : 0 < n) :
    primeConvolution kind log x h n ≤ convolution kind log x h n ∧
    convolution kind log x h n - primeConvolution kind log x h n ≤ powerBudget log n := by
  classical
  let w := pairWeight kind log x h n
  let v := primePairWeight kind log x h n
  have weights (i : Nat) (hi : i ∈ List.range (n+1)) :
      v i ≤ w i ∧ w i - v i ≤ (if badPosition n i then (log n)^2 else 0) := by
    have hi' : i ≤ n := Nat.le_of_lt_succ (List.mem_range.mp hi)
    obtain ⟨ai,bi⟩ := mangoldt_bounds log pos mono i
    obtain ⟨aj,bj⟩ := mangoldt_bounds log pos mono (n-i)
    have ci := Std.le_trans bi (mono _ _ hi')
    have cj := Std.le_trans bj (mono _ _ (Nat.sub_le n i))
    have prod0 := OrderedRing.mul_nonneg ai aj
    have limit1 := OrderedRing.mul_le_mul_of_nonneg_right ci aj
    have limit2 := OrderedRing.mul_le_mul_of_nonneg_left cj (pos n)
    have bound : 0 ≤ w i ∧ w i ≤ (log n)^2 := by
      dsimp [w, pairWeight]
      split <;> constructor <;> grind [OrderedRing.sq_nonneg (a := log n)]
    by_cases primes : Prime i ∧ Prime (n-i)
    · simp only [v, primePairWeight, ite_eq_left primes, w]
      split <;> grind [OrderedRing.sq_nonneg (a := log n)]
    · simp only [v, primePairWeight, ite_eq_right primes]
      refine ⟨bound.1, ?_⟩
      by_cases bad : ProperPower i ∨ ProperPower (n-i)
      · simp only [badPosition, decide_eq_true bad, ite_true]; grind
      · have zero : w i = 0 := by
          have dead (m : Nat) (np : ¬Prime m) (nb : ¬ProperPower m) :
              mangoldt log m = 0 := by simp [mangoldt, np, nb]
          by_cases p : Prime i
          · have z := dead (n-i) (by grind) (by grind)
            simp [w, pairWeight, z, Semiring.mul_zero]
          · have z := dead i p (by grind)
            simp [w, pairWeight, z, Semiring.zero_mul]
        simp [badPosition, bad, zero]; grind
  refine ⟨total_le (fun i hi => (weights i hi).1), ?_⟩
  have upper := total_le (fun i hi => (weights i hi).2)
  rw [total_diff, masked_cap] at upper
  have card := OrderedRing.natCast_le_natCast_of_le (R := K) _ _ (bad_count hn)
  exact Std.le_trans upper (OrderedRing.mul_le_mul_of_nonneg_right card OrderedRing.sq_nonneg)

omit [IsLinearOrder K] [OrderedRing K] in
theorem prime_pair_of_positive (kind : Shape) (log : Nat → K) {x h n : Nat}
    (hn : x < n) (pos : 0 < primeConvolution kind log x h n) : representation kind n h := by
  classical
  apply Classical.byContradiction
  intro missing
  have dead (i : Nat) (hi : i ∈ List.range (n+1)) : primePairWeight kind log x h n i = 0 := by
    have hi' : i ≤ n := Nat.le_of_lt_succ (List.mem_range.mp hi)
    unfold primePairWeight pairWeight
    split
    next hh =>
      split
      next hb =>
        obtain ⟨h₁,h₂⟩ := Bool.and_eq_true_iff.mp hb
        exfalso
        apply missing
        refine ⟨i,n-i,hh.1,hh.2,by omega,?_⟩
        cases kind with
        | centered => exact centered_geometry (by omega) (by omega) h₁ h₂
        | dyadic y => simpa [leftMask] using h₁
      next => rfl
    next => rfl
  have zero : (List.range (n+1)).map (primePairWeight kind log x h n) =
      (List.range (n+1)).map (fun _ => (0 : K)) := List.map_congr_left dead
  unfold primeConvolution total at pos
  rw [zero, List.map_const'] at pos
  have sumZero (k : Nat) : (List.replicate k (0 : K)).sum = 0 := by
    induction k with
    | zero => rfl
    | succ k ih => simp [List.replicate_succ, ih]; grind
  rw [sumZero] at pos
  exact Std.lt_irrefl pos

def conv {R : Type} [Zero R] [Add R] [Mul R] (f g : Nat → R) (n : Nat) : R :=
  total (List.range (n+1)) fun i => f i * g (n-i)

theorem asymmetric_convolution {f g rho : Nat → K} (pos : ∀ i, 0 ≤ f i)
    (lower : ∀ i, rho i ≤ g i) (n : Nat) : conv f rho n ≤ conv f g n :=
  total_le (fun i _ => OrderedRing.mul_le_mul_of_nonneg_left (lower _) (pos i))

noncomputable def cutWeight (mask : Nat → Bool) (log : Nat → K) (i : Nat) : K :=
  if mask i then mangoldt log i else 0

omit [LT K] [LawfulOrderLT K] [OrderedRing K] in
theorem cutWeight_nonneg (mask : Nat → Bool) (log : Nat → K) (pos : ∀ n, 0 ≤ log n)
    (mono : ∀ i j, i ≤ j → log i ≤ log j) (n : Nat) : 0 ≤ cutWeight mask log n := by
  unfold cutWeight
  split
  · exact (mangoldt_bounds log pos mono n).1
  · exact Std.le_refl _

omit [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K] in
theorem masked_convolution (kind : Shape) (log : Nat → K) (x h n : Nat) :
    conv (cutWeight (leftMask kind x h) log) (cutWeight (rightMask kind x h) log) n =
      convolution kind log x h n := by
  unfold conv convolution total
  apply congrArg List.sum
  apply List.map_congr_left
  intro i _
  cases hl : leftMask kind x h i <;> cases hr : rightMask kind x h (n-i) <;>
    simp [cutWeight, pairWeight, hl, hr, Semiring.zero_mul, Semiring.mul_zero]

/-- A lower bound for the mixed coefficient, less the proper-power budget,
is a quantitative lower bound for the genuine-prime coefficient. -/
theorem prime_mass_from_minorant (kind : Shape) (log : Nat → K) (pos : ∀ n, 0 ≤ log n)
    (mono : ∀ i j, i ≤ j → log i ≤ log j) {x h n : Nat} (hn : 0 < n) {rho : Nat → K}
    (lower : ∀ i, rho i ≤ cutWeight (rightMask kind x h) log i) :
    conv (cutWeight (leftMask kind x h) log) rho n - powerBudget log n ≤
      primeConvolution kind log x h n := by
  have transfer := asymmetric_convolution (cutWeight_nonneg (leftMask kind x h) log pos mono) lower n
  rw [masked_convolution] at transfer
  have strip := (prime_power_stripping kind log pos mono x h n hn).2
  grind

/-- Restricted prime support {5} and a negative value at the composite 9.
    At 18 the mixed convolution vanishes and the signed square is one. -/
theorem symmetric_counterexample :
    ∃ (f rho : Nat → Int) (n : Nat), 4 ≤ n ∧ n % 2 = 0 ∧
      (∀ i, 0 ≤ f i) ∧ (∀ i, rho i ≤ f i) ∧
      conv f f n = 0 ∧ conv f rho n = 0 ∧ 0 < conv rho rho n := by
  let f : Nat → Int := fun i => if i = 5 then 1 else 0
  let rho : Nat → Int := fun i => if i = 9 then -1 else f i
  refine ⟨f, rho, 18, by decide, by decide, ?_, ?_, by decide, by decide, by decide⟩
  · intro i
    dsimp [f]
    split <;> decide
  · intro i
    dsimp [rho]
    split
    next he => subst i; decide
    next => exact Std.le_refl _

end AsymmetricHarmanShort1Plus1
