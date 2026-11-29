import TransferenceThreshold1Plus1.Basic

namespace TransferenceThreshold1Plus1

/-- The slack is exactly the ordered convolution of the two nonnegative deficits. -/
theorem majorant_identity (N : Nat) (f ν : Nat → Rat) :
    conv N f f + conv N ν ν = 2 * conv N f ν +
      conv N (fun n => ν n - f n) (fun n => ν n - f n) := by
  have e : conv N f f + conv N ν ν =
      conv N f ν + (conv N ν f + conv N (fun n => ν n-f n) (fun n => ν n-f n)) := by
    unfold conv
    repeat rw [← sumTo_add]
    apply sumTo_congr
    intro n _ _
    grind
  rw [conv_comm N ν f] at e
  grind

theorem majorant_lower_bound (N : Nat) (f ν : Nat → Rat)
    (h : ∀ n, 0 < n → n < N → f n ≤ ν n) :
    2 * conv N f ν - conv N ν ν ≤ conv N f f := by
  have hdef : 0 ≤ conv N (fun n => ν n-f n) (fun n => ν n-f n) := by
    apply sumTo_nonneg
    intro n hn hN
    have a := h n hn (by omega)
    have b := h (N-n) (by omega) (by omega)
    exact Rat.mul_nonneg (by grind) (by grind)
  have := majorant_identity N f ν
  grind

theorem super_half_transference_1plus1 (N : Nat) (f ν : Nat → Rat) (M₀ η ε : Rat)
    (h : ∀ n, 0 < n → n < N → f n ≤ ν n) (hM : 0 < M₀) (hgap : ε < 2*η)
    (hmix : (1/2 + η)*M₀ ≤ conv N f ν) (hauto : conv N ν ν ≤ (1+ε)*M₀) :
    (2*η-ε)*M₀ ≤ conv N f f ∧ 0 < (2*η-ε)*M₀ := by
  have := majorant_lower_bound N f ν h
  exact ⟨by grind, Rat.mul_pos (by grind) hM⟩

theorem dense_pigeonhole (N : Nat) (f : Nat → Rat)
    (hf : ∀ n, 0 < n → n < N → f n ≤ 1) :
    2 * sumTo (N-1) f - ((N-1 : Nat) : Rat) ≤ conv N f f := by
  let one := fun _ : Nat => (1 : Rat)
  have mixed (g : Nat → Rat) : conv N g one = sumTo (N-1) g := by
    apply sumTo_congr
    intro n _ _
    exact Rat.mul_one _
  have h := majorant_lower_bound N f one hf
  rw [mixed, mixed, show sumTo (N-1) one = ((N-1 : Nat) : Rat) by
    rw [show one = fun _ => (1 : Rat) by rfl, sumTo_const, Rat.mul_one]] at h
  exact h

/-- Mean-one majorant on 1,...,5 with exactly the constant-weight autocorrelation.
    Even a prime-supported f can have relative mass 3/5 with no pair in its support. -/
def exampleMajorant : Nat → Rat
  | 1 | 2 | 3 => 1
  | 5 => 2
  | _ => 0

def exampleMinorant : Nat → Rat
  | 2 => 1
  | 5 => 2
  | _ => 0

theorem relative_mass_counterexample :
    (∀ n, 0 ≤ exampleMinorant n ∧ exampleMinorant n ≤ exampleMajorant n) ∧
    sumTo 5 exampleMinorant = 3 ∧ sumTo 5 exampleMajorant = 5 ∧
    conv 6 exampleMajorant exampleMajorant = 5 ∧ conv 6 exampleMinorant exampleMajorant = 2 ∧
    conv 6 exampleMinorant exampleMinorant = 0 := by
  constructor
  · intro n
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | _+6 => simp only [exampleMinorant, exampleMajorant] <;> decide
  · simp only [conv, sumTo]; decide +kernel

end TransferenceThreshold1Plus1
