import BuchstabSwitching1Plus1.Factorization

namespace BuchstabSwitching1Plus1

def total {n : Nat} (f : Fin n → Rat) : Rat := (List.ofFn f).sum

private theorem reversed_list {n : Nat} (f : Fin n → Rat) :
    List.ofFn (fun i => f i.rev) = (List.ofFn f).reverse := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ, List.ofFn_succ_last (f := f)]
    simp only [Fin.rev_zero, Fin.rev_succ, List.reverse_append, List.reverse_singleton,
      List.singleton_append]
    rw [← ih (fun i => f i.castSucc)]

theorem total_reflect {n : Nat} (f : Fin n → Rat) : total (fun i => f i.rev) = total f := by
  simp [total, reversed_list]

theorem total_add {n : Nat} (f g : Fin n → Rat) :
    total (fun i => f i + g i) = total f + total g := by
  induction n with
  | zero => simp [total,Rat.zero_add]
  | succ n ih =>
    simp only [total, List.ofFn_succ, List.sum_cons] at ih ⊢
    rw [ih (fun i => f i.succ) (fun i => g i.succ)]
    grind

theorem total_zero (n : Nat) : total (fun _ : Fin n => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simpa [total,Rat.zero_add] using ih

theorem total_nonneg {n : Nat} {f : Fin n → Rat} (h : ∀ i, 0 ≤ f i) : 0 ≤ total f := by
  induction n with
  | zero => simp [total]
  | succ n ih =>
    have t := ih (f := fun i => f i.succ) (fun i => h i.succ)
    simpa only [total,List.ofFn_succ,List.sum_cons] using Rat.add_nonneg (h 0) t

/-- Ordered convolution. On Fin (N+1) the index i.rev has value N-i. -/
def conv {N : Nat} (f g : Fin (N+1) → Rat) : Rat := total fun i => f i * g i.rev

theorem conv_comm {N : Nat} (f g : Fin (N+1) → Rat) : conv f g = conv g f := by
  unfold conv
  rw [← total_reflect (fun i => g i * f i.rev)]
  simp [Rat.mul_comm]

theorem conv_add_right {N : Nat} (f g h : Fin (N+1) → Rat) :
    conv f (fun i => g i + h i) = conv f g + conv f h := by
  simp only [conv,Rat.mul_add,total_add]

theorem conv_add_left {N : Nat} (f g h : Fin (N+1) → Rat) :
    conv (fun i => f i + g i) h = conv f h + conv g h := by
  simp only [conv,Rat.add_mul,total_add]

/-- Additive decomposition for any two colours. The arithmetic application is below. -/
theorem switching_algebra {N : Nat} {a b r : Fin (N+1) → Rat}
    (h : ∀ i, r i = a i + b i) :
    conv a a = conv a r - conv r b + conv b b ∧
    conv a a = conv r r - 2 * conv r b + conv b b := by
  have hr : r = fun i => a i + b i := funext h
  rw [hr]
  simp only [conv_add_left, conv_add_right,conv_comm b a]
  grind

def Window (N z m : Nat) : Prop := z ≤ m ∧ m + z ≤ N

noncomputable def indicator (P : Prop) : Rat := by classical exact if P then 1 else 0

noncomputable def a (N z : Nat) (i : Fin (N+1)) := indicator (Window N z i.val ∧ Prime i.val)
noncomputable def b (N z : Nat) (i : Fin (N+1)) := indicator (Window N z i.val ∧ Semiprime z i.val)
noncomputable def r (N z : Nat) (i : Fin (N+1)) := indicator (Window N z i.val ∧ Rough z i.val)

theorem indicator_nonneg (P : Prop) : 0 ≤ indicator P := by
  unfold indicator
  split <;> decide

theorem rough_indicator_partition {N z : Nat} (hz : 2 ≤ z) (hN : N < z^3) (i : Fin (N+1)) :
    r N z i = a N z i + b N z i := by
  classical
  by_cases hw : Window N z i.val
  · have eqv := rough_dichotomy hz hN hw.1 (by have := i.isLt; omega)
    by_cases hp : Prime i.val
    · have ns : ¬Semiprime z i.val := fun h => semiprime_not_prime h hp
      simp [r,a,b,indicator,hw,hp,ns,eqv,Rat.add_zero]
    · by_cases hs : Semiprime z i.val <;> simp [r,a,b,indicator,hw,hp,hs,eqv,Rat.zero_add]
  · simp [r,a,b,indicator,hw,Rat.zero_add]

theorem Q22_nonneg (N z : Nat) : 0 ≤ conv (b N z) (b N z) :=
  total_nonneg fun _ => Rat.mul_nonneg (indicator_nonneg _) (indicator_nonneg _)

/-- AA4.2, both exact equalities and the rough-pair lower bound. -/
theorem dual_switching_identities {N z : Nat} (hz : 2 ≤ z) (hN : N < z^3) :
    conv (a N z) (a N z) = conv (a N z) (r N z) - conv (r N z) (b N z) + conv (b N z) (b N z) ∧
    conv (a N z) (a N z) = conv (r N z) (r N z) - 2*conv (r N z) (b N z) + conv (b N z) (b N z) ∧
    conv (r N z) (r N z) - 2*conv (r N z) (b N z) ≤ conv (a N z) (a N z) := by
  obtain ⟨h₁,h₂⟩ := switching_algebra (rough_indicator_partition hz hN)
  have := Q22_nonneg N z
  exact ⟨h₁,h₂,by grind⟩

/-- Necessary and sufficient strict thresholds for a prime pair inside the window. -/
theorem positive_switching_tests {N z : Nat} (hz : 2 ≤ z) (hN : N < z^3) :
    (0 < conv (a N z) (a N z) ↔ conv (r N z) (b N z) - conv (a N z) (r N z) < conv (b N z) (b N z)) ∧
    (0 < conv (a N z) (a N z) ↔ 2*conv (r N z) (b N z) < conv (r N z) (r N z) + conv (b N z) (b N z)) := by
  obtain ⟨h₁,h₂,_⟩ := dual_switching_identities hz hN
  grind

/-- The conclusion always names two actual primes. -/
def Goldbach (N : Nat) : Prop := ∃ p q : Nat, Prime p ∧ Prime q ∧ N = p+q

theorem true_primes_of_positive {N z : Nat} (hc : 0 < conv (a N z) (a N z)) : Goldbach N := by
  apply Classical.byContradiction
  intro no
  have zeros (i : Fin (N+1)) : a N z i * a N z i.rev = 0 := by
    by_cases p : Window N z i.val ∧ Prime i.val
    · have q : ¬(Window N z i.rev.val ∧ Prime i.rev.val) := by
        intro q
        exact no ⟨i.val,i.rev.val,p.2,q.2,by simp [Fin.val_rev]; have := i.isLt; omega⟩
      simp only [a,indicator,ite_eq_right q,Rat.mul_zero]
    · simp only [a,indicator,ite_eq_right p,Rat.zero_mul]
  change 0 < total (fun i => a N z i * a N z i.rev) at hc
  simp only [zeros,total_zero] at hc
  exact Rat.lt_irrefl hc

end BuchstabSwitching1Plus1
