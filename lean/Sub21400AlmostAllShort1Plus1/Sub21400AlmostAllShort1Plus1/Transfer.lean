import Sub21400AlmostAllShort1Plus1.Arithmetic

namespace Sub21400AlmostAllShort1Plus1

def pairWeight (Y n : Nat) (f g : Nat → Int) : Int :=
  ((List.range' (Y+1) Y).map fun p => f p * g (n-p)).sum

private theorem row_count (xs : List Nat) (n : Nat) (f g : Nat → Int) (A B : Int)
    (pA : 0 ≤ A) (pg : ∀ q, 0 ≤ g q)
    (small : ∀ p, f p ≤ if p.Prime then A else 0)
    (large : ∀ q, g q ≤ if q.Prime then B else 0) :
    (xs.map fun p => f p*g (n-p)).sum ≤
    A*B*((xs.filter fun p => decide (p.Prime ∧ (n-p).Prime)).length : Int) := by
  induction xs with
  | nil => simp
  | cons p xs ih =>
    have term := Int.mul_le_mul_of_nonneg_right (small p) (pg (n-p))
    have companion := Int.mul_le_mul_of_nonneg_left (large (n-p)) pA
    by_cases hp : p.Prime <;> by_cases hq : (n-p).Prime <;>
      simp [hp, hq] at term companion ⊢ <;> grind

theorem signed_pair_majorant (Y n : Nat) (f g : Nat → Int) (A B : Int)
    (pA : 0 ≤ A) (pg : ∀ q, 0 ≤ g q)
    (small : ∀ p, f p ≤ if p.Prime then A else 0)
    (large : ∀ q, g q ≤ if q.Prime then B else 0) :
    pairWeight Y n f g ≤ A*B*(rY Y n : Int) :=
  row_count _ n f g A B pA pg small large

/-- A lower estimate outside E transfers to the number of genuine prime summands
    with exactly the same exceptional-set budget. -/
theorem transfer_exception_count (X H Y t : Nat) (E : List Nat) (f g : Nat → Int) (A B : Int)
    (pA : 0 < A) (pB : 0 < B) (pg : ∀ q, 0 ≤ g q)
    (small : ∀ p, f p ≤ if p.Prime then A else 0)
    (large : ∀ q, g q ≤ if q.Prime then B else 0)
    (lower : ∀ n, X < n → n ≤ X+H → n%2=0 → n ∉ E → A*B*t ≤ pairWeight Y n f g) :
    (poorEven X H Y t).length ≤ E.length := by
  have distinct : (poorEven X H Y t).Nodup := (List.nodup_range' _).filter _
  apply distinct.length_le_of_subset
  intro n hn
  change n ∈ poorEven X H Y t at hn
  simp only [poorEven, List.mem_filter, List.mem_range'_1, decide_eq_true_eq] at hn
  apply Classical.byContradiction
  intro out
  have h := lower n (by omega) (by omega) hn.2.1 out
  have maj := signed_pair_majorant Y n f g A B (by omega) pg small large
  have pos := Int.mul_pos pA pB
  have less : (rY Y n : Int) < (t : Int) := by exact_mod_cast hn.2.2
  have fail := Int.mul_lt_mul_of_pos_left less pos
  omega

end Sub21400AlmostAllShort1Plus1
