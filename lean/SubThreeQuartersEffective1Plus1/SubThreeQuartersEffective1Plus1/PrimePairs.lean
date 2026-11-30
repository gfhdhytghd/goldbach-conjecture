import Std
import Init.Grind.Ordered.Field

namespace Nat

/-- Natural primality in the dependency-free library. -/
def Prime (p : Nat) : Prop := 2 ≤ p ∧ ∀ d : Nat, d ∣ p → d = 1 ∨ d = p

end Nat

namespace SubThreeQuartersEffective1Plus1
open Std Lean.Grind
attribute [local instance] Semiring.natCast

abbrev Prime := Nat.Prime

def ProperPrimePower (m : Nat) : Prop := ∃ p k : Nat, Prime p ∧ 2 ≤ k ∧ m = p^k

def Goldbach (n : Nat) : Prop := ∃ p q, Prime p ∧ Prime q ∧ p + q = n

def isPrime (p : Nat) : Bool :=
  decide (2 ≤ p) && (List.range' 2 (p-2)).all (fun d => decide (¬d ∣ p))

@[simp] theorem isPrime_iff (p : Nat) : isPrime p = true ↔ Prime p := by
  simp only [isPrime, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  constructor
  · rintro ⟨hp,test⟩
    refine ⟨hp, fun d hd => ?_⟩
    have pos := Nat.pos_of_dvd_of_pos hd (by omega)
    have le := Nat.le_of_dvd (by omega) hd
    by_cases core : 2 ≤ d ∧ d < p
    · exact False.elim (test d (List.mem_range'_1.mpr ⟨core.1, by omega⟩) hd)
    · omega
  · rintro ⟨hp,prime⟩
    refine ⟨hp, fun d hm hd => ?_⟩
    have bounds := List.mem_range'_1.mp hm
    have := prime d hd
    omega

def hasPrimePair (n : Nat) := (List.range (n+1)).any (fun p => isPrime p && isPrime (n-p))

@[simp] theorem hasPrimePair_iff (n : Nat) : hasPrimePair n = true ↔ Goldbach n := by
  simp only [hasPrimePair, List.any_eq_true, List.mem_range, Bool.and_eq_true, isPrime_iff]
  constructor
  · rintro ⟨p,hp,prime,other⟩
    exact ⟨p,n-p,prime,other,by omega⟩
  · rintro ⟨p,q,hp,hq,eqn⟩
    exact ⟨p,by omega,hp,(by omega : n-p = q) ▸ hq⟩

def exceptional (n : Nat) : Bool := decide (4 ≤ n ∧ n % 2 = 0) && !hasPrimePair n

@[simp] theorem exceptional_iff (n : Nat) :
    exceptional n = true ↔ 4 ≤ n ∧ n % 2 = 0 ∧ ¬Goldbach n := by
  simp [exceptional, ← hasPrimePair_iff, and_assoc]

def Even (n : Nat) : Prop := ∃ k, n = 2*k

def exceptionalNumbers (Z : Nat) := (List.range (Z+1)).filter exceptional

theorem mem_exceptionalNumbers (n Z : Nat) : n ∈ exceptionalNumbers Z ↔
    4 ≤ n ∧ n ≤ Z ∧ Even n ∧ ¬∃ p q, Nat.Prime p ∧ Nat.Prime q ∧ p+q=n := by
  simp only [exceptionalNumbers,List.mem_filter,List.mem_range,exceptional_iff,Goldbach]
  have he : n % 2 = 0 ↔ Even n := by
    constructor
    · intro h; exact ⟨n/2, by omega⟩
    · rintro ⟨k, hk⟩; omega
  constructor
  · rintro ⟨lt, low, even, missing⟩
    exact ⟨low, by omega, he.mp even, missing⟩
  · rintro ⟨low, le, even, missing⟩
    exact ⟨by omega, low, he.mpr even, missing⟩

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

universe u
def total {ι : Type u} (xs : List ι) (f : ι → R) := (xs.map f).sum

theorem sq_mono {a b : R} (ha : 0 ≤ a) (hab : a ≤ b) : a^2 ≤ b^2 := by
  have := OrderedRing.mul_nonneg (a := b-a) (b := b+a) (by grind) (by grind)
  grind

def convolution (n : Nat) (f g : Nat → R) : R :=
  total (List.range (n+1)) fun p => f p * g (n-p)

noncomputable def powerMass (n : Nat) (f g : Nat → R) : R := by
  classical
  exact total (List.range (n+1)) fun p =>
    if ProperPrimePower p ∨ ProperPrimePower (n-p) then f p * g (n-p) else 0

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
/-- For a missing representation every nonzero summand has a proper prime power. -/
theorem convolution_eq_powerMass {n : Nat} {f g : Nat → R}
    (left : ∀ m, f m ≠ 0 → Prime m ∨ ProperPrimePower m)
    (right : ∀ m, g m ≠ 0 → Prime m ∨ ProperPrimePower m) (missing : ¬Goldbach n) :
    convolution n f g = powerMass n f g := by
  classical
  unfold convolution powerMass total
  apply congrArg List.sum
  apply List.map_congr_left
  intro p hp
  simp only [List.mem_range] at hp
  by_cases h : ProperPrimePower p ∨ ProperPrimePower (n-p)
  · simp [h]
  · simp [h]
    by_cases h₁ : f p = 0
    · simp [h₁, Semiring.zero_mul]
    by_cases h₂ : g (n-p) = 0
    · simp [h₂, Semiring.mul_zero]
    have hl := left p h₁
    have hr := right (n-p) h₂
    exact False.elim (missing ⟨p, n-p, hl.resolve_right (fun h' => h (.inl h')),
      hr.resolve_right (fun h' => h (.inr h')), by omega⟩)

end SubThreeQuartersEffective1Plus1
