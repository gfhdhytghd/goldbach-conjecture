import BuchstabSwitching1Plus1.Switching

namespace BuchstabSwitching1Plus1
namespace Antipodal

instance (N z m : Nat) : Decidable (Window N z m) :=
  inferInstanceAs (Decidable (z ≤ m ∧ m+z ≤ N))

/-- The arithmetic carrier contains both endpoints of the reflected pair. -/
def eligible (N z : Nat) (i : Fin (N+1)) : Prop :=
  (Window N z i.val ∧ Rough z i.val) ∧ (Window N z i.rev.val ∧ Rough z i.rev.val)

instance (N z : Nat) (i : Fin (N+1)) : Decidable (eligible N z i) :=
  inferInstanceAs (Decidable ((_ ∧ _) ∧ (_ ∧ _)))

private theorem eligible_rev {N z} (i : Fin (N+1)) : eligible N z i.rev ↔ eligible N z i := by
  simp only [eligible,Fin.rev_rev,and_comm]

/-- keep selects whole two-point orbits by the value at their smaller endpoint. -/
def left (N z : Nat) (keep : Fin (N+1) → Bool) (i : Fin (N+1)) : Rat :=
  if i < i.rev ∧ keep i = true ∧ eligible N z i then 1 else 0

def right (N z : Nat) (keep : Fin (N+1) → Bool) (i : Fin (N+1)) : Rat :=
  left N z keep i.rev

def support (N z : Nat) (keep : Fin (N+1) → Bool) (i : Fin (N+1)) : Rat :=
  left N z keep i + right N z keep i

/-- Keeping every orbit realizes the entire arithmetic intersection off its midpoint. -/
theorem full_support_off_center (N z : Nat) (i : Fin (N+1)) :
    support N z (fun _ => true) i = indicator (eligible N z i ∧ i ≠ i.rev) := by
  classical
  unfold support right left indicator
  simp only [Fin.rev_rev,eligible_rev,true_and]
  by_cases e : eligible N z i
  · simp only [e,and_true,true_and]
    rcases Nat.lt_trichotomy i.val i.rev.val with h | h | h
    · have hl : i < i.rev := h
      have hr : ¬i.rev < i := by change ¬ i.rev.val < i.val; omega
      have hn : i ≠ i.rev := fun he => (Nat.ne_of_lt h) (congrArg Fin.val he)
      simp only [hl,hr,ite_eq_left hn,ite_true,ite_false,Rat.add_zero]
    · have hl : ¬i < i.rev := by change ¬ i.val < i.rev.val; omega
      have hr : ¬i.rev < i := by change ¬ i.rev.val < i.val; omega
      have hn : ¬i ≠ i.rev := fun ne => ne (Fin.ext h)
      simp only [hl,hr,ite_eq_right hn,ite_false,Rat.zero_add]
    · have hr : i.rev < i := h
      have hl : ¬i < i.rev := by change ¬ i.val < i.rev.val; omega
      have hn : i ≠ i.rev := fun he => (Nat.ne_of_lt h) (congrArg Fin.val he.symm)
      simp only [hl,hr,ite_eq_left hn,ite_true,ite_false,Rat.zero_add]
  · simp only [e,and_false,false_and,ite_false,Rat.zero_add]

/-- Exact counts for every selection, including the empty selection. Set k equal
    to the mixed convolution; k counts the retained unordered two-point orbits. -/
theorem sparse_counts (N z : Nat) (keep : Fin (N+1) → Bool) :
    let A := left N z keep
    let B := right N z keep
    let R := support N z keep
    conv A A = 0 ∧ conv B B = 0 ∧ conv A R = conv A B ∧
      conv R B = conv A B ∧ conv R R = 2 * conv A B := by
  let A := left N z keep
  let B := right N z keep
  have zeros (i : Fin (N+1)) : A i * A i.rev = 0 := by
    unfold A left
    simp only [Fin.rev_rev]
    by_cases h : i < i.rev
    · have h' : ¬i.rev < i := by have ht : i.val < i.rev.val := h; change ¬ i.rev.val < i.val; omega
      simp only [h',false_and,ite_false,Rat.mul_zero]
    · simp only [h,false_and,ite_false,Rat.zero_mul]
  have za : conv A A = 0 := by simp only [conv,zeros,total_zero]
  have zb : conv B B = 0 := by
    have zz (i : Fin (N+1)) : B i * B i.rev = 0 := zeros i.rev
    simp only [conv,zz,total_zero]
  change conv A A = 0 ∧ conv B B = 0 ∧ _
  refine ⟨za,zb,?_⟩
  change conv A (fun i => A i+B i) = conv A B ∧
    conv (fun i => A i+B i) B = conv A B ∧
    conv (fun i => A i+B i) (fun i => A i+B i) = 2 * conv A B
  simp only [conv_add_left,conv_add_right,conv_comm B A,za,zb,Rat.add_zero,Rat.zero_add]
  grind

/-- One genuine rough orbit {3,5}. The colours are artificial. -/
theorem single_orbit :
    conv (left 8 3 (fun _ => true)) (right 8 3 (fun _ => true)) = 1 := by decide +kernel

theorem single_orbit_genuine_carrier : support 8 3 (fun _ => true) = r 8 3 := by
  have allIndices : ∀ i : Fin 9, (eligible 8 3 i ∧ i ≠ i.rev) ↔ Window 8 3 i.val ∧ Rough 3 i.val := by
    decide +kernel
  funext i
  rw [full_support_off_center]
  exact congrArg indicator (propext (allIndices i))

private theorem term_le_total {n : Nat} {f : Fin n → Rat} (hn : ∀ j, 0 ≤ f j)
    (i : Fin n) : f i ≤ total f := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    have tail := total_nonneg (f := fun j : Fin n => f j.succ) (fun j => hn j.succ)
    have sum : total f = f 0 + total (fun j : Fin n => f j.succ) := by
      simp only [total,List.ofFn_succ,List.sum_cons]
    rw [sum]
    refine Fin.cases (motive := fun k => f k ≤ f 0 + total (fun j : Fin n => f j.succ)) ?_ ?_ i
    · grind
    · intro j
      have := ih (fun j : Fin n => hn j.succ) j
      have := hn 0
      grind

/-- A positive fixed point prevents simultaneous vanishing on the full carrier. -/
theorem midpoint_forces_monochromatic {N : Nat} {A B : Fin (N+1) → Rat} {i : Fin (N+1)}
    (ha : ∀ j, 0 ≤ A j) (hb : ∀ j, 0 ≤ B j) (fixed : i.rev = i) (hit : 0 < A i+B i) :
    0 < conv A A ∨ 0 < conv B B := by
  have at_fixed (C : Fin (N+1) → Rat) (nn : ∀ j, 0 ≤ C j) (pos : 0 < C i) : 0 < conv C C := by
    have h := term_le_total (f := fun j => C j * C j.rev)
      (fun j => Rat.mul_nonneg (nn j) (nn j.rev)) i
    rw [fixed] at h
    have := Rat.mul_pos pos pos
    change 0 < total (fun j => C j * C j.rev)
    grind
  by_cases h : 0 < A i
  · exact .inl (at_fixed A ha h)
  · exact .inr (at_fixed B hb (by grind))

theorem rough_midpoint_example : eligible 10 3 5 ∧ (5 : Fin 11).rev = 5 := by decide +kernel

/-- For I>0 the common mass per count is 2I (equivalently, divide all raw
    counts by W=1/(2I)). The theorem gives the exact rational normalization. -/
theorem exact_sparse_witness (I : Rat) :
    let A := left 8 3 (fun _ => true)
    let B := right 8 3 (fun _ => true)
    let R := r 8 3
    (2*I)*conv A A = 0 ∧ (2*I)*conv B B = 0 ∧ (2*I)*conv A R = 2*I ∧
      (2*I)*conv R B = 2*I ∧ (2*I)*conv R R = 4*I := by
  obtain ⟨aa,bb,ar,rb,rr⟩ := sparse_counts 8 3 (fun _ => true)
  dsimp only
  rw [← single_orbit_genuine_carrier,aa,bb,ar,rb,rr,single_orbit]
  grind

end Antipodal
end BuchstabSwitching1Plus1
