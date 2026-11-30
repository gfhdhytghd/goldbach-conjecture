import Std

set_option exponentiation.threshold 8192

namespace AO5.Ledger

abbrev v : Rat := 3/16
abbrev rho : Rat := 1/16
abbrev sigma : Rat := 1/128
abbrev speed : Rat := 5/64
abbrev cap : Rat := 5/16

theorem fixed_gaps :
    1/2-2*v = 1/8 ∧ 0 < sigma ∧ speed-rho-sigma = 1/128 ∧
    rho/2 = 1/32 ∧ v/4 = 3/64 ∧ (v-rho)/2 = 1/16 ∧
    (1/2-v)/4 = 5/64 ∧ v/2-speed = 1/64 ∧
    1/2-rho-cap = 1/8 ∧ 1/2-cap = 3/16 := by decide +kernel

/-- Prices of the nonconstant vector, mean against the prime error,
discarded reduced moduli, and slow overlap. No rate is assigned to an o(main) input. -/
theorem moving_rows {β z α b x : Rat} (nonneg : 0 ≤ β) (cut : β ≤ z)
    (mult : v ≤ α) (omitted : cap ≤ b) :
    1-z/2 ≤ 1-β/2 ∧
    1+min rho (x-z)/2-(α+z)/2 ≤ 15/16-β/2 ∧
    3/2-2*b-(α+z)/2 ≤ 25/32-β/2 ∧ 1+speed-v/2 = 63/64 ∧
    25/32-β/2 ≤ 1-7/32 ∧ (β ≤ 3/16 → cap ≤ 1/2-β) := by
  have h : min rho (x-z) ≤ rho := Std.min_le_left
  unfold v rho cap speed at *
  grind only

theorem high_threshold {A C h : Rat} (pos : 0 < h) :
    C*h-A*h/2 = -(A/2-C)*h ∧ (C*h-A*h/2 < 0 ↔ 2*C < A) := by
  constructor
  · grind only
  · rw [show C*h-A*h/2 = (C-A/2)*h by grind only]
    have o : (C-A/2)*h < 0*h ↔ C-A/2 < 0 := Rat.mul_lt_mul_right pos
    grind only

end AO5.Ledger

namespace AO5.Scale
/-- Integer logarithmic scale with the same asymptotic size as log n/log log n. -/
def H (n : Nat) := n.log2 / n.log2.log2
def cutoff (a n : Nat) := 2^(a*H n)

private theorem cube_le_pow (k : Nat) (h : 12 ≤ k) : k^3 ≤ 2^k := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le h
  clear h
  induction j with
  | zero => decide
  | succ j ih =>
    change (12+j+1)^3 ≤ 2^(12+j+1)
    let k := 12+j
    change (k+1)^3 ≤ 2^(k+1)
    change k^3 ≤ 2^k at ih
    have hk : 12 ≤ k := by dsimp [k]; omega
    rw [Nat.pow_succ 2]
    have step : (k+1)^3 ≤ 2*k^3 := by
      have p : 0 ≤ (k-4)^3 := Nat.zero_le _
      generalize he : k-4 = j at *
      have eq : k = j+4 := by omega
      subst k
      grind only
    omega

private theorem log_domain {n k : Nat} (big : 2^(2^k) ≤ n) :
    k ≤ n.log2.log2 ∧ 0 < n.log2 ∧ 0 < n := by
  have hp : 0 < 2^k := Nat.two_pow_pos _
  have hn : 0 < n := Nat.lt_of_lt_of_le (Nat.two_pow_pos _) big
  have h := (Nat.le_log2 (by omega : n ≠ 0)).2 big
  exact ⟨(Nat.le_log2 (by omega)).2 h, by omega, hn⟩

theorem scale_lower {n : Nat} (big : 2^(2^12) ≤ n) :
    n.log2.log2^2 ≤ H n := by
  obtain ⟨d,pos,_⟩ := log_domain big
  apply (Nat.le_div_iff_mul_le (by omega : 0 < n.log2.log2)).2
  calc
    _ = n.log2.log2^3 := by simp [Nat.pow_succ]
    _ ≤ 2^n.log2.log2 := cube_le_pow _ d
    _ ≤ n.log2 := Nat.log2_self_le (by omega)

/-- Below every positive rational power, eventually, with a strict integer selector. -/
theorem subpolynomial (a b : Nat) : ∃ n₀, ∀ n ≥ n₀, (cutoff a n)^b < n := by
  refine ⟨2^(2^(a*b+12)), fun n big => ?_⟩
  obtain ⟨d,lp,np⟩ := log_domain big
  have more : 2^(2^12) ≤ n := Nat.le_trans
    (Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_right (by decide) (by omega))) big
  have hh := scale_lower more
  have one : 0 < H n := Nat.lt_of_lt_of_le (Nat.pow_pos (by omega)) hh
  have cut := Nat.div_mul_le_self n.log2 n.log2.log2
  change H n * n.log2.log2 ≤ n.log2 at cut
  have less : H n*(a*b) < H n*n.log2.log2 := Nat.mul_lt_mul_of_pos_left (by omega) one
  unfold cutoff
  rw [← Nat.pow_mul, Nat.mul_right_comm a (H n) b, Nat.mul_comm (a*b)]
  exact Nat.lt_of_lt_of_le (Nat.pow_lt_pow_right (by decide) (Nat.lt_of_lt_of_le less cut))
    (Nat.log2_self_le (by omega))

/-- For a fixed positive surplus a-2c, even a logarithmic power and an
arbitrary constant multiplier are absorbed. This is the squared ratio test. -/
theorem beats_logs (a c d K : Nat) (surplus : 2*c < a) :
    ∃ n₀, ∀ n ≥ n₀, 2^K * n.log2^d * (2^(c*H n))^2 ≤ cutoff a n := by
  let start := K+2*d+12
  refine ⟨2^(2^start), fun n big => ?_⟩
  obtain ⟨dom,_,_⟩ := log_domain big
  have more : 2^(2^12) ≤ n := Nat.le_trans
    (Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_right (by decide)
      (show 12 ≤ start by dsimp [start]; omega))) big
  have hh := scale_lower more
  have indices : K+(n.log2.log2+1)*d ≤ H n := by
    apply Nat.le_trans _ hh
    have bound : K+2*d+12 ≤ n.log2.log2 := dom
    generalize he : n.log2.log2-(K+2*d+12) = j
    have eq : n.log2.log2 = j+(K+2*d+12) := by omega
    rw [eq]
    grind only
  have logpow := Nat.pow_le_pow_left (Nat.le_of_lt (Nat.lt_log2_self (n := n.log2))) d
  calc
    _ ≤ 2^K*(2^(n.log2.log2+1))^d*(2^(c*H n))^2 :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ logpow)
    _ = 2^(K+(n.log2.log2+1)*d+(c*H n)*2) := by simp [Nat.pow_add, Nat.pow_mul]
    _ ≤ cutoff a n := by
      apply Nat.pow_le_pow_right (by decide)
      have t := Nat.mul_le_mul_right (H n) (show 2*c+1 ≤ a by omega)
      grind only

end AO5.Scale
