import SqrtLogGamma0UncondMoment1Plus1.Transfer

namespace AP5.Scale

/-- k is the base-two iterated logarithm. The first factor tracks sqrt(log N)
within an absolute factor, including on odd dyadic shells. -/
def weight (b n : Nat) : Nat :=
  let k := n.log2.log2
  2^(k/2) * (k+1)^b

def cutoff (a b n : Nat) := 2^(a * weight b n)

private theorem square_le (j : Nat) (hj : 4 ≤ j) : j*j ≤ 2^j := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le hj
  clear hj
  induction i with
  | zero => decide
  | succ i ih =>
    change (4+i+1)*(4+i+1) ≤ 2^(4+i+1)
    rw [Nat.pow_succ]
    have aux : (4+i+1)*(4+i+1) ≤ 2*((4+i)*(4+i)) := by grind only
    omega

private theorem dom {n t : Nat} (h : 2^(2^t) ≤ n) : t ≤ n.log2.log2 := by
  have hn := Nat.lt_of_lt_of_le (Nat.two_pow_pos _) h
  have h₁ := (Nat.le_log2 (by omega : n ≠ 0)).2 h
  have hp := Nat.lt_of_lt_of_le (Nat.two_pow_pos _) h₁
  exact (Nat.le_log2 (by omega)).2 h₁

private theorem poly_bound (a b : Nat) :
    ∃ k₀, ∀ k ≥ k₀, a + (b+1)*((k+1).log2+1)+2 ≤ k/2 := by
  let t := 4*(a+b+5)
  refine ⟨2^t, fun k hk => ?_⟩
  let j := (k+1).log2
  have hj : t ≤ j := (Nat.le_log2 (by omega : k+1 ≠ 0)).2 (by omega)
  have j4 : 4 ≤ j := by dsimp [t] at hj; omega
  have low : j*j ≤ k+1 := Nat.le_trans (square_le j j4) (Nat.log2_self_le (by omega))
  have gap := Nat.sub_add_cancel hj
  generalize hv : j-t = v at gap
  have e : j=v+4*(a+b+5) := by dsimp [t] at gap; omega
  have alg : 2*(a+(b+1)*(j+1)+2)+1 ≤ j*j := by rw [e]; grind only
  change a+(b+1)*(j+1)+2 ≤ k/2
  omega

/-- Every fixed multiple of the new log width is eventually strictly below
the AO5 log width, even after multiplication by an arbitrary fixed constant. -/
theorem below_ao5 (a b : Nat) :
    ∃ n₀, ∀ n ≥ n₀, a * weight b n < AO5.Scale.H n := by
  obtain ⟨t, ht⟩ := poly_bound a b
  refine ⟨2^(2^(max t 4)), fun n hn => ?_⟩
  let k := n.log2.log2
  let j := (k+1).log2
  have hk : max t 4 ≤ k := dom hn
  have h := ht k (by omega)
  change a+(b+1)*(j+1)+2 ≤ k/2 at h
  have hp : k+1 ≤ 2^(j+1) := Nat.le_of_lt (Nat.lt_log2_self)
  have ha : a ≤ 2^a := Nat.le_of_lt (Nat.lt_two_pow_self)
  have base : a*2^(k/2)*(k+1)^(b+1) ≤ 2^(a+k/2+(j+1)*(b+1)) := by
    rw [Nat.pow_add 2 (a+k/2), Nat.pow_add 2 a, Nat.pow_mul 2 (j+1)]
    exact Nat.mul_le_mul (Nat.mul_le_mul_right _ ha) (Nat.pow_le_pow_left hp _)
  have ex : a+k/2+(j+1)*(b+1)+1 ≤ k := by rw [Nat.mul_comm (j+1)]; omega
  have double := Nat.pow_le_pow_right (n := 2) (by decide) ex
  rw [Nat.pow_succ] at double
  have kn : 2^k ≤ n.log2 := Nat.log2_self_le (by
    have h₁ := (Nat.le_log2 (by have := Nat.two_pow_pos (2^(max t 4)); omega : n ≠ 0)).2 hn
    have p := Nat.two_pow_pos (max t 4); omega)
  change a*(2^(k/2)*(k+1)^b) < n.log2/k
  apply Nat.lt_of_succ_le
  apply (Nat.le_div_iff_mul_le (by omega : 0 < k)).2
  rw [Nat.pow_succ] at base
  have large : k ≤ 2^(a+k/2+(j+1)*(b+1)) := by
    have kj := Nat.log2_self_le (n := k+1) (by omega)
    have h2 := Nat.pow_le_pow_right (n := 2) (by decide) (show j+1 ≤ a+k/2+(j+1)*(b+1) by
      have := Nat.le_mul_of_pos_right (j+1) (show 0 < b+1 by omega); omega)
    omega
  have term : a*(2^(k/2)*(k+1)^b)*k ≤ a*2^(k/2)*((k+1)^b*(k+1)) := by
    simp only [← Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (by omega)
  rw [Nat.succ_mul]
  omega

theorem beats_polylog (a b d K : Nat) (ha : 0 < a) :
    ∃ n₀, ∀ n ≥ n₀, 2^K * n.log2^d ≤ cutoff a b n := by
  let start := 4*(K+d+5)
  refine ⟨2^(2^start), fun n hn => ?_⟩
  let k := n.log2.log2
  let j := k/2
  have hk : start ≤ k := dom hn
  have hj : 2*(K+d+5) ≤ j := by dsimp [start] at hk; dsimp [j]; omega
  have sq := square_le j (by omega)
  have hjk : k ≤ 2*j+1 := by dsimp [j]; omega
  have gap := Nat.sub_add_cancel hj
  generalize hv : j-2*(K+d+5) = v at gap
  have e : j = v+2*(K+d+5) := by omega
  have alg : K+(2*j+2)*d ≤ j*j := by rw [e]; grind only
  have into := Nat.mul_le_mul_right d (show k+1 ≤ 2*j+2 by omega)
  have w : 2^j ≤ a*weight b n := by
    change 2^j ≤ a*(2^j*(k+1)^b)
    exact Nat.le_trans (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by omega))) (Nat.le_mul_of_pos_left _ ha)
  have lp := Nat.pow_le_pow_left (Nat.le_of_lt (Nat.lt_log2_self (n := n.log2))) d
  calc
    _ ≤ 2^K * (2^(k+1))^d := Nat.mul_le_mul_left _ lp
    _ = 2^(K+(k+1)*d) := by simp only [Nat.pow_add, Nat.pow_mul]
    _ ≤ cutoff a b n := Nat.pow_le_pow_right (by decide) (by omega)

end AP5.Scale
