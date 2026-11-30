import Std

namespace WideArcPowerSaving1Plus1

/-- All integers in the half-open window (x,x+h]. -/
def window (x h : Nat) : List Nat := List.range' (x + 1) h

theorem mem_window {x h n : Nat} : n ∈ window x h ↔ x < n ∧ n ≤ x+h := by
  simp only [window, List.mem_range'_1]
  omega

def multipleCount (x h d : Nat) : Nat := (window x h).countP (fun n => decide (d ∣ n))

theorem multiple_count_exact (x h d : Nat) :
    multipleCount x h d + x / d = (x+h) / d := by
  induction h with
  | zero => simp [multipleCount, window]
  | succ h ih =>
    unfold multipleCount window at *
    rw [List.range'_1_concat, List.countP_append]
    have align : x+1+h = (x+h)+1 := by omega
    rw [align, ← Nat.add_assoc x h 1, Nat.succ_div]
    by_cases hit : d ∣ x+h+1 <;> simp [hit] <;> omega

theorem progression_discard (x h : Nat) {d : Nat} (hd : 0 < d) :
    multipleCount x h d ≤ h/d + 1 := by
  have eq := multiple_count_exact x h d
  rw [Nat.add_div hd] at eq
  split at eq <;> omega

/-- The cutoff need only be at most c times the spacing. For a primitive
quadratic conductor, the application is c = 24 and spacing = r*. -/
theorem scaled_discard {x h d k c : Nat} (hd : 0 < d) (hk : k ≤ c*d) :
    multipleCount x h d * k ≤ c*h + k := by
  calc
    _ ≤ (h/d+1)*k := Nat.mul_le_mul_right _ (progression_discard x h hd)
    _ = h/d*k + k := by grind
    _ ≤ h/d*(c*d) + k := Nat.add_le_add_right (Nat.mul_le_mul_left _ hk) _
    _ = c*(h/d*d) + k := by grind
    _ ≤ _ := Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.div_mul_le_self ..)) _

/-- Integral-power encoding of count ≤ 2c H^(1-a/b), including d > H. -/
theorem progression_rational_power {x h d c a b : Nat} (hh : 0 < h) (hc : 0 < c)
    (hd : 0 < d) (ab : a ≤ b) (cut : h^a ≤ (c*d)^b) :
    (multipleCount x h d)^b ≤ (2*c)^b * h^(b-a) := by
  have one : 1 ≤ (2*c)^b * h^(b-a) := Nat.mul_pos
    (Nat.pow_pos (by omega)) (Nat.pow_pos hh)
  by_cases dh : d ≤ h
  · have qpos := Nat.div_pos dh hd
    have cnt : multipleCount x h d ≤ 2*(h/d) := by
      have := progression_discard x h hd
      omega
    have m : multipleCount x h d * d ≤ 2*h := by
      calc
        _ ≤ 2*(h/d)*d := Nat.mul_le_mul_right _ cnt
        _ = 2*(h/d*d) := by grind
        _ ≤ 2*h := Nat.mul_le_mul_left _ (Nat.div_mul_le_self ..)
    have mult : multipleCount x h d * (c*d) ≤ 2*c*h := by
      have := Nat.mul_le_mul_left c m
      grind
    have A := Nat.pow_le_pow_left mult b
    rw [Nat.mul_pow, Nat.mul_pow (2*c) h b] at A
    have aux := Nat.le_trans (Nat.mul_le_mul_left ((multipleCount x h d)^b) cut) A
    have decomp : h^b = h^(b-a)*h^a := by rw [← Nat.pow_add, Nat.sub_add_cancel ab]
    rw [decomp, ← Nat.mul_assoc] at aux
    exact Nat.le_of_mul_le_mul_right aux (Nat.pow_pos hh)
  · have bound := progression_discard x h hd
    rw [Nat.div_eq_of_lt (by omega)] at bound
    exact Nat.le_trans (by simpa using Nat.pow_le_pow_left bound b) one

theorem count_union_le (xs : List Nat) (p q : Nat → Bool) :
    xs.countP (fun n => p n || q n) ≤ xs.countP p + xs.countP q := by
  induction xs with
  | nil => simp
  | cons n xs ih =>
    cases h₁ : p n <;> cases h₂ : q n <;> simp [h₁, h₂] at * <;> omega

theorem union_count (xs ds : List Nat) :
    xs.countP (fun n => ds.any (fun d => decide (d ∣ n))) ≤
      (ds.map fun d => xs.countP (fun n => decide (d ∣ n))).sum := by
  induction ds with
  | nil => simp
  | cons d ds ih =>
    simpa using Nat.le_trans (count_union_le xs (fun n => decide (d ∣ n))
      (fun n => ds.any (fun e => decide (e ∣ n)))) (Nat.add_le_add_left ih _)

theorem endpoint_example : multipleCount 100 1 101 = 1 ∧ 1 / (101 : Nat) = 0 := by decide

end WideArcPowerSaving1Plus1
