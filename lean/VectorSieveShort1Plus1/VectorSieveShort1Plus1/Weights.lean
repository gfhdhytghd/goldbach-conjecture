import VectorSieveShort1Plus1.Fourier

namespace VectorSieveShort1Plus1
open Std Lean.Grind

def conv {R : Type} [Zero R] [Add R] [Mul R] (f g : Nat → R) (n : Nat) : R :=
  total (List.range (n+1)) fun m => f m * g (n-m)

variable {K : Type} [CommRing K] [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]

omit [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K] in
theorem total_sub (xs : List Nat) (f g : Nat → K) :
    total xs (fun i => f i - g i) = total xs f - total xs g := by
  induction xs with
  | nil => simp [total]; grind
  | cons i xs ih =>
    simp only [total, List.map_cons, List.sum_cons] at *
    grind

omit [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K] in
theorem conv_sub_right (f g h : Nat → K) (n : Nat) :
    conv f (fun i => g i - h i) n = conv f g n - conv f h n := by
  unfold conv
  rw [← total_sub]
  apply congrArg (total _)
  funext i
  grind

omit [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K] in
theorem conv_sub_left (f g h : Nat → K) (n : Nat) :
    conv (fun i => f i-g i) h n = conv f h n - conv g h n := by
  unfold conv
  rw [← total_sub]
  apply congrArg (total _)
  funext i
  grind

theorem conv_le_right {a b c : Nat → K} (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, b i ≤ c i)
    (n : Nat) : conv a b n ≤ conv a c n :=
  total_le fun i _ => OrderedRing.mul_le_mul_of_nonneg_left (hb _) (ha i)

theorem conv_le_left {a b c : Nat → K} (hab : ∀ i, a i ≤ b i) (hc : ∀ i, 0 ≤ c i)
    (n : Nat) : conv a c n ≤ conv b c n :=
  total_le fun i _ => OrderedRing.mul_le_mul_of_nonneg_right (hab i) (hc _)

/-- Pair the negative short-side term with the long majorant. -/
theorem vector_sieve_convolution_lower {f g l u s t : Nat → K}
    (hf : ∀ i, 0 ≤ f i) (hl : ∀ i, l i ≤ f i) (hu : ∀ i, f i ≤ u i)
    (hs : ∀ i, 0 ≤ s i) (ht : ∀ i, 0 ≤ t i) (hg : ∀ i, s i - t i ≤ g i) (n : Nat) :
    conv l s n - conv u t n ≤ conv f g n := by
  have a := conv_le_left hl hs n
  have b := conv_le_left hu ht n
  have c := conv_le_right hf hg n
  rw [conv_sub_right] at c
  grind

/-- Harman (10.1.4), or Grimmelt (6), takes t = short upper - short lower. -/
theorem harman_three_convolutions {f g l u v w : Nat → K} (hf : ∀ i, 0 ≤ f i)
    (hg : ∀ i, 0 ≤ g i) (hl : ∀ i, l i ≤ f i) (hu : ∀ i, f i ≤ u i)
    (hv : ∀ i, v i ≤ g i) (hw : ∀ i, g i ≤ w i) (n : Nat) :
    conv l w n + conv u v n - conv u w n ≤ conv f g n := by
  have h := vector_sieve_convolution_lower (g := g) hf hl hu
    (s := w) (t := fun i => w i - v i) (fun i => Std.le_trans (hg i) (hw i))
    (fun i => by have := hv i; have := hw i; grind)
    (fun i => by have := hv i; grind) n
  rw [conv_sub_right] at h
  grind

/-- Both signed errors from Grimmelt (10)–(13), retained on every target. -/
theorem nonnegative_model_lower {a b omega nu modelPos model : Nat → K}
    (ha : ∀ i, 0 ≤ a i) (hnu : ∀ i, nu i ≤ b i) (hw : ∀ i, omega i ≤ a i)
    (hp : ∀ i, 0 ≤ modelPos i) (n : Nat) :
    conv omega model n + conv a (fun i => nu i - modelPos i) n +
      conv omega (fun i => modelPos i - model i) n ≤ conv a b n := by
  have h₁ := conv_le_right ha hnu n
  have h₂ := conv_le_left hw hp n
  rw [conv_sub_right, conv_sub_right]
  grind

omit [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K] in
theorem model_slack_identity (a b omega nu p model : Nat → K) (n : Nat) :
    conv a b n - (conv omega model n + conv a (fun i => nu i-p i) n +
      conv omega (fun i => p i-model i) n) =
      conv a (fun i => b i-nu i) n + conv (fun i => a i-omega i) p n := by
  simp only [conv_sub_right, conv_sub_left]
  grind

theorem cross_differences_upper {a u b v : Nat → K}
    (hau : ∀ i, a i ≤ u i) (hvb : ∀ i, v i ≤ b i) (n : Nat) :
    conv a b n ≤ conv u b n - conv u v n + conv a v n := by
  have cmp := conv_le_left hau (fun i => show 0 ≤ b i-v i by have := hvb i; grind) n
  simp only [conv_sub_right] at cmp
  grind

omit [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K] in
theorem vector_slack_identity (a b l u s t : K) :
    a*b-(l*s-u*t) = a*(b-(s-t))+(a-l)*s+(u-a)*t := by grind

omit [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K] in
theorem model_specialization (a l u s t model : K) :
    l*model + a*((s-t)-s) + l*(s-model) - (l*s-u*t) = (u-a)*t := by grind

omit [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K] in
theorem coupled_vector_identity (a e s t : Nat → K) (n : Nat) :
    conv (fun i => a i - e i) s n - conv (fun i => a i + e i) t n =
      conv a (fun i => s i-t i) n - conv e (fun i => s i+t i) n := by
  unfold conv
  rw [← total_sub, ← total_sub]
  apply congrArg (total _)
  funext i
  grind

def Prime (n : Nat) := 2 ≤ n ∧ ∀ d, d ∣ n → d = 1 ∨ d = n

def primeTest (n : Nat) : Bool :=
  decide (2 ≤ n) && (List.range' 2 (n-2)).all (fun d => n % d != 0)

theorem primeTest_iff (n : Nat) : primeTest n = true ↔ Prime n := by
  simp only [primeTest, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range'_1, bne_iff_ne, Prime]
  constructor
  · rintro ⟨lo, h⟩
    refine ⟨lo, fun d hd => ?_⟩
    have le := Nat.le_of_dvd (by omega : 0 < n) hd
    have nz : d ≠ 0 := by rintro rfl; simp_all
    have md := Nat.mod_eq_zero_of_dvd hd
    by_cases h1 : d = 1
    · exact .inl h1
    by_cases hn : d = n
    · exact .inr hn
    exact False.elim (h d (by omega) md)
  · rintro ⟨lo, h⟩
    refine ⟨lo, fun d hd eq => ?_⟩
    have := h d (Nat.dvd_of_mod_eq_zero eq)
    omega

namespace Witness770

def rough (i : Nat) : Int :=
  if 380 ≤ i ∧ i ≤ 388 ∧ i % 2 ≠ 0 ∧ i % 3 ≠ 0 then 1 else 0

def removed (i : Nat) : Int :=
  rough i * (([5,7,11,13,17,19] : List Nat).filter (fun p => i % p == 0)).length

def lower (i : Nat) : Int := rough i - removed i

def primes (i : Nat) : Int :=
  if 380 ≤ i ∧ i ≤ 388 then (if primeTest i then 1 else 0) else 0

set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
theorem ac4_counterexample :
    lower 385 = -2 ∧ removed 385 = 3 ∧
    conv primes primes 770 = 0 ∧ conv lower lower 770 = 4 ∧
    conv lower rough 770 - conv rough removed 770 = -5 := by decide +kernel

end Witness770
end VectorSieveShort1Plus1
