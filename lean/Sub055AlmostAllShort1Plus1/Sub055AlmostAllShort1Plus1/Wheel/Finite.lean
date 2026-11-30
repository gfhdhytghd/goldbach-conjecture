import Std
import Init.Grind.Ordered.Field

namespace Sub055AlmostAllShort1Plus1.Wheel
open Std Lean.Grind
attribute [local instance] Semiring.natCast

variable {α β : Type} {K : Type} [Field K]

def sumOn (xs : List α) (f : α → K) : K := (xs.map f).sum

@[simp] theorem snil (f : α → K) : sumOn [] f = 0 := rfl
@[simp] theorem scons (i : α) (xs : List α) (f : α → K) :
    sumOn (i::xs) f = f i + sumOn xs f := by simp [sumOn]

theorem scongr {xs : List α} {f g : α → K} (h : ∀ i ∈ xs, f i = g i) :
    sumOn xs f = sumOn xs g := congrArg List.sum (List.map_congr_left h)

@[simp] theorem szero (xs : List α) : sumOn xs (fun _ => (0:K)) = 0 := by
  induction xs <;> simp [*] <;> grind

theorem sadd (xs : List α) (f g : α → K) :
    sumOn xs (fun i => f i+g i) = sumOn xs f + sumOn xs g := by
  induction xs <;> simp [*] <;> grind

theorem smul (xs : List α) (c : K) (f : α → K) :
    sumOn xs (fun i => c*f i) = c*sumOn xs f := by
  induction xs <;> simp [*] <;> grind

theorem sswap (xs : List α) (ys : List β) (f : α → β → K) :
    sumOn xs (fun i => sumOn ys (f i)) = sumOn ys (fun j => sumOn xs (fun i => f i j)) := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp only [scons, sadd, ih]

@[simp] theorem sappend (xs ys : List α) (f : α → K) :
    sumOn (xs++ys) f = sumOn xs f+sumOn ys f := by
  induction xs <;> simp [*] <;> grind

@[simp] theorem smap (xs : List α) (g : α → β) (f : β → K) :
    sumOn (xs.map g) f = sumOn xs (fun i => f (g i)) := by simp [sumOn, Function.comp_def]

theorem sflat (xs : List α) (g : α → List β) (f : β → K) :
    sumOn (xs.flatMap g) f = sumOn xs (fun i => sumOn (g i) f) := by
  induction xs <;> simp [*]

theorem sconst (xs : List α) (a : K) : sumOn xs (fun _ => a) = (xs.length:K)*a := by
  induction xs <;> simp [*, Semiring.natCast_succ, Semiring.natCast_zero] <;> grind

theorem sfilter [DecidablePred P] (xs : List α) (f : α → K) :
    sumOn (xs.filter (fun i => decide (P i))) f =
      sumOn xs (fun i => if P i then f i else 0) := by
  induction xs with
  | nil => simp
  | cons x xs ih => by_cases h : P x <;> simp [ih,h] <;> grind

theorem spoint [DecidableEq α] (xs : List α) (nd : xs.Nodup) (i : α) (f : α → K) :
    sumOn xs (fun j => if i=j then f j else 0) = if i ∈ xs then f i else 0 := by
  induction xs with
  | nil => simp
  | cons j xs ih =>
    obtain ⟨hj,ht⟩ := List.nodup_cons.mp nd
    by_cases h : i = j
    · subst j; simp [ih ht,hj]; grind
    · simp [h, ih ht] <;> grind

theorem sperm {xs ys : List α} (per : xs.Perm ys) (f : α → K) :
    sumOn xs f = sumOn ys f := by
  induction per with
  | nil => rfl
  | cons _ _ ih => simp [ih]
  | swap => simp; grind
  | trans _ _ a b => exact a.trans b

variable [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]

theorem sle {xs : List α} {f g : α → K} (h : ∀ i ∈ xs, f i ≤ g i) :
    sumOn xs f ≤ sumOn xs g := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have h₁ := h x (by simp)
    have h₂ := ih (fun j hj => h j (List.mem_cons_of_mem x hj))
    simp only [scons]; grind

theorem snonneg {xs : List α} {f : α → K} (h : ∀ i ∈ xs, 0 ≤ f i) : 0 ≤ sumOn xs f := by
  simpa using (sle (f := fun _ => 0) h)

noncomputable section
local instance finiteDecidable (p : Prop) : Decidable p := Classical.propDecidable p

def mag (a : K) : K := if 0 ≤ a then a else -a

theorem mag_nonneg (a : K) : 0 ≤ mag a := by unfold mag; split <;> grind
theorem le_mag (a : K) : a ≤ mag a := by unfold mag; split <;> grind
theorem neg_le_mag (a : K) : -a ≤ mag a := by unfold mag; split <;> grind

theorem mag_mul (a b : K) : mag (a*b) = mag a * mag b := by
  by_cases ha : 0 ≤ a <;> by_cases hb : 0 ≤ b
  · simp [mag, ha, hb, OrderedRing.mul_nonneg ha hb]
  · have h := OrderedRing.mul_nonpos_of_nonneg_of_nonpos ha (show b ≤ 0 by grind)
    simp [mag, ha, hb]; split <;> grind
  · have h := OrderedRing.mul_nonpos_of_nonpos_of_nonneg (show a ≤ 0 by grind) hb
    simp [mag, ha, hb]; split <;> grind
  · have h := OrderedRing.mul_nonneg_of_nonpos_of_nonpos (show a ≤ 0 by grind) (show b ≤ 0 by grind)
    simp [mag, ha, hb, h]; grind

theorem mag_sum (xs : List α) (f : α → K) : mag (sumOn xs f) ≤ sumOn xs (fun i => mag (f i)) := by
  induction xs with
  | nil => simp [mag]
  | cons x xs ih =>
    have := le_mag (f x)
    have := neg_le_mag (f x)
    have := le_mag (sumOn xs f)
    have := neg_le_mag (sumOn xs f)
    simp only [scons]
    unfold mag; split <;> grind [mag]

theorem pow_pos_or_zero {a : K} (ha : 0 ≤ a) (n : Nat) : 0 ≤ a^n := by
  induction n with
  | zero => simp [Semiring.pow_zero]; grind
  | succ n ih => rw [Semiring.pow_succ]; exact OrderedRing.mul_nonneg ih ha

theorem pow_mono {a b : K} (ha : 0 ≤ a) (hab : a ≤ b) (n : Nat) : a^n ≤ b^n := by
  induction n with
  | zero => simp [Semiring.pow_zero]
  | succ n ih =>
    simp only [Semiring.pow_succ]
    exact Std.le_trans (OrderedRing.mul_le_mul_of_nonneg_right ih ha)
      (OrderedRing.mul_le_mul_of_nonneg_left hab (pow_pos_or_zero (Std.le_trans ha hab) n))

omit [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K] in
theorem even_pow (m : Nat) (a : K) : a^(2*m) = (mag a)^(2*m) := by
  induction m with
  | zero => simp [Semiring.pow_zero]
  | succ m ih =>
    rw [Nat.mul_succ, Semiring.pow_add, Semiring.pow_add, ih]
    unfold mag; split <;> grind

theorem mag_markov (xs : List α) (f : α → K) (d : K) (m : Nat) (hd : 0 ≤ d) :
    (((xs.filter (fun x => decide (d < mag (f x)))).length : Nat) : K)*d^(2*m) ≤
      sumOn xs (fun x => (f x)^(2*m)) := by
  rw [← sconst, sfilter]
  apply sle
  intro i _
  rw [even_pow m (f i)]
  split
  next h => exact pow_mono hd (Std.le_of_lt h) _
  next => exact pow_pos_or_zero (mag_nonneg _) _

end
end Sub055AlmostAllShort1Plus1.Wheel
