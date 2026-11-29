import RigidityAndVariational.PrimePowers

namespace TrackL.Selberg
open Lean.Grind TrackL.Dirichlet

/-- The classical divisor recurrence for the integer Möbius function. -/
def moebius (n : Nat) : Int :=
  if n = 1 then 1 else
    -sum n fun d => if _h : d < n then
      if 0 < d ∧ d ∣ n then moebius d else 0 else 0
termination_by n

theorem moebius_mul_one {n : Nat} (hn : 0 < n) :
    conv moebius (fun _ => 1) n = unitSeq n := by
  unfold conv divisorSum
  rw [sum]
  simp only [hn, Nat.dvd_refl, and_self, ite_true, Int.mul_one]
  rw [moebius.eq_def n]
  by_cases h : n = 1
  · subst n; decide
  · simp only [h, ite_false, unitSeq]
    have hh := sum_congr (n := n) (f := fun d => if _ : d < n then
        if 0 < d ∧ d ∣ n then moebius d else 0 else 0)
      (g := fun d => if 0 < d ∧ d ∣ n then moebius d else 0)
      (fun d hd => by simp [hd])
    rw [hh]; omega

variable {R : Type}

structure AdditiveLog (R : Type) [CommRing R] where
  L : Nat → R
  one : L 1 = 0
  mul : ∀ m n, 0 < m → 0 < n → L (m*n) = L m + L n
  nonzero : ∀ n, 2 ≤ n → L n ≠ 0

/-- Big Omega, the number of prime factors counted with multiplicity, in ℚ. -/
def bigOmega := factorWeight (fun _ => (1 : Rat))

private theorem omega_positive {n} (hn : 0 < n) : 0 ≤ bigOmega n ∧ (2 ≤ n → 0 < bigOmega n) := by
  apply prime_induction (P := fun n => 0 ≤ bigOmega n ∧ (2 ≤ n → 0 < bigOmega n)) _ _ hn
  · simp [bigOmega, factorWeight_one]
  · intro p k hp hk ih
    simp only [bigOmega, factorWeight_prime_mul _ hp hk] at *
    constructor <;> grind

def omegaLog : AdditiveLog Rat where
  L := bigOmega
  one := factorWeight_one _
  mul := fun _ _ => factorWeight_mul _
  nonzero := fun n h he => by have := (omega_positive (n := n) (by omega)).2 h; grind

section Ring
variable [CommRing R]

attribute [local instance] Ring.intCast

def muR (n : Nat) : R := Int.cast (moebius n)

private theorem cast_sum (k) (f : Nat → Int) :
    Int.cast (R := R) (sum k f) = sum k (fun i => Int.cast (f i)) := by
  induction k with
  | zero => exact Ring.intCast_zero
  | succ k ih => simp only [sum, Ring.intCast_add, ih]

theorem moebius_mul_one_cast {n} (hn : 0 < n) :
    conv (muR (R := R)) (fun _ => 1) n = unitSeq n := by
  have h := congrArg (fun z : Int => Int.cast (R := R) z) (moebius_mul_one hn)
  simp only [conv, divisorSum, Int.mul_one, cast_sum, unitSeq] at h
  unfold conv divisorSum unitSeq
  apply Eq.trans (b := sum (n+1) fun d => Int.cast (R := R) (if 0 < d ∧ d ∣ n then moebius d else 0))
  · apply sum_congr
    intro d _
    split <;> simp [muR, Ring.intCast_zero, Semiring.mul_one]
  · rw [h]
    split <;> simp [Ring.intCast_zero, Ring.intCast_one]

theorem vonMangoldt_mul_one (l : AdditiveLog R) {n} (hn : 0 < n) :
    conv (fun _ => 1) (vonMangoldt l.L) n = l.L n := by
  rw [divisor_vonMangoldt _ hn]
  apply prime_induction (P := fun k => factorWeight l.L k = l.L k) _ _ hn
  · rw [factorWeight_one, l.one]
  · intro p k hp hk ih
    rw [factorWeight_prime_mul _ hp hk, l.mul _ _ (by have := hp.1; omega) hk, ih]

private theorem invert (g : Nat → R) {n} (hn : 0 < n) :
    conv muR (conv (fun _ => 1) g) n = g n := by
  rw [← conv_assoc _ _ _ hn, ← unit_conv g hn]
  apply conv_congr hn
  intro d e hd _ _
  rw [moebius_mul_one_cast hd]

private theorem mu_log (l : AdditiveLog R) {n} (hn : 0 < n) :
    conv muR l.L n = vonMangoldt l.L n := by
  apply Eq.trans _ (invert (vonMangoldt l.L) hn)
  apply conv_congr hn
  intro d e _ he _
  rw [vonMangoldt_mul_one l he]

/-- Differentiate the convolution 1 * Λ coefficient by coefficient. -/
private theorem differentiated (l : AdditiveLog R) {n} (hn : 0 < n) :
    l.L n ^ 2 = conv l.L (vonMangoldt l.L) n +
      conv (fun _ => 1) (fun k => vonMangoldt l.L k * l.L k) n := by
  have h : l.L n ^ 2 = conv (fun _ => 1) (vonMangoldt l.L) n * l.L n := by
    rw [vonMangoldt_mul_one l hn]; grind
  rw [h]
  simp only [conv, divisorSum]
  rw [← sum_scale_right, ← sum_add]
  apply sum_congr
  intro d _
  split <;> rename_i hd
  · have he := Nat.div_pos (Nat.le_of_dvd hn hd.2) hd.1
    have hh := l.mul d (n/d) hd.1 he
    rw [Nat.mul_div_cancel' hd.2] at hh
    grind
  · grind

theorem selberg_symmetry_identity (l : AdditiveLog R) {n} (hn : 0 < n) :
    vonMangoldt l.L n * l.L n + conv (vonMangoldt l.L) (vonMangoldt l.L) n =
      conv muR (fun k => l.L k ^ 2) n := by
  symm
  apply Eq.trans (b := conv muR (fun k => conv l.L (vonMangoldt l.L) k +
    conv (fun _ => 1) (fun j => vonMangoldt l.L j * l.L j) k) n)
  · apply conv_congr hn
    intro d e _ he _
    rw [differentiated l he]
  · rw [conv_add, invert _ hn, ← conv_assoc _ _ _ hn]
    have hh : conv (conv muR l.L) (vonMangoldt l.L) n =
              conv (vonMangoldt l.L) (vonMangoldt l.L) n := by
      apply conv_congr hn
      intro d e hd _ _
      rw [mu_log l hd]
    rw [hh]; grind

end Ring

section Uniqueness
variable [Field R]

theorem selberg_uniqueness (l : AdditiveLog R) (a : Nat → R) (X : Nat)
    (h₁ : a 1 = 0) (test : ∀ n, 2 ≤ n → n < X →
      a n * l.L n + conv a a n = conv muR (fun k => l.L k ^ 2) n) :
    ∀ n, 0 < n → n < X → a n = vonMangoldt l.L n := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hn hx
    by_cases h : n = 1
    · simp [h,h₁,vonMangoldt_one]
    have h₂ : 2 ≤ n := by omega
    have hconv : conv a a n = conv (vonMangoldt l.L) (vonMangoldt l.L) n := by
      apply conv_congr hn
      intro d e hd he hde
      by_cases hd₁ : d = 1
      · simp [hd₁,h₁,vonMangoldt_one,Semiring.zero_mul]
      by_cases he₁ : e = 1
      · simp [he₁,h₁,vonMangoldt_one,Semiring.mul_zero]
      have hdlt : d < n := hde ▸ (Nat.lt_mul_iff_one_lt_right hd).2 (by omega)
      have helt : e < n := by rw [← hde,Nat.mul_comm]; exact (Nat.lt_mul_iff_one_lt_right he).2 (by omega)
      rw [ih d hdlt hd (by omega), ih e helt he (by omega)]
    have H := test n h₂ hx
    have S := selberg_symmetry_identity l hn
    have nz := l.nonzero n h₂
    rw [hconv, ← S] at H
    have he : a n * l.L n = vonMangoldt l.L n * l.L n := by grind
    have he' := congrArg (· * (l.L n)⁻¹) he
    simpa only [Semiring.mul_assoc, Field.mul_inv_cancel nz, Semiring.mul_one] using he'

theorem selberg_uniqueness_nat (l : AdditiveLog R) (a : Nat → R) (X : Nat)
    (h₀ : a 0 = 0) (h₁ : a 1 = 0) (test : ∀ n, 2 ≤ n → n < X →
      a n * l.L n + conv a a n = conv muR (fun k => l.L k ^ 2) n) :
    ∀ n < X, a n = vonMangoldt l.L n := by
  intro n hx
  cases n with
  | zero =>
    rw [h₀, vonMangoldt_off_powers]
    rintro ⟨p,k,hp,h⟩
    have := (power_bounds hp k).2; omega
  | succ n => exact selberg_uniqueness l a X h₁ test _ (by omega) hx
end Uniqueness

variable [CommRing R]

private theorem prime_dvd_mul {p d e} (hp : Prime p) (h : p ∣ d*e) : p ∣ d ∨ p ∣ e := by
  rcases hp.divisors (Nat.gcd_dvd_left p d) with h₁ | h₁
  · exact .inr (Nat.Coprime.dvd_of_dvd_mul_left h₁ h)
  · exact .inl (h₁ ▸ Nat.gcd_dvd_right p d)

private theorem semiprime_divisors {p q d e} (hp : Prime p) (hq : Prime q)
    (h : d*e = p*q) : d = 1 ∨ d = p ∨ d = q ∨ d = p*q := by
  have pd : p ∣ d*e := h ▸ Nat.dvd_mul_right ..
  have hp' : 0 < p := by have := hp.1; omega
  rcases prime_dvd_mul hp pd with ⟨s,hs⟩ | ⟨s,hs⟩
  · rw [hs,Nat.mul_assoc] at h
    have hh := Nat.eq_of_mul_eq_mul_left hp' h
    rcases hq.divisors (hh ▸ Nat.dvd_mul_right s e) with h₁ | h₁ <;> simp [hs,h₁]
  · rw [hs, Nat.mul_left_comm] at h
    have hh := Nat.eq_of_mul_eq_mul_left hp' h
    rcases hq.divisors (hh ▸ Nat.dvd_mul_right d s) with h₁ | h₁ <;> simp [h₁]

private theorem conv_semiprime (a : Nat → R) {p q} (hp : Prime p) (hq : Prime q)
    (hne : p ≠ q) (hz : a (p*q) = 0) : conv a a (p*q) = 2*a p*a q := by
  have hp' : 0 < p := by have := hp.1; omega
  have hq' : 0 < q := by have := hq.1; omega
  have hpn := Nat.le_mul_of_pos_right p hq'
  have hqn := Nat.le_mul_of_pos_left q hp'
  have ss := sum_add (p*q+1) (fun d => if d = p then a p*a q else 0)
    (fun d => if d = q then a q*a p else 0)
  rw [sum_single, sum_single, ite_eq_left (by omega), ite_eq_left (by omega)] at ss
  apply Eq.trans _ (ss.trans (by grind))
  apply sum_congr
  intro d _
  by_cases hd : d = p
  · simp [hd, hne, hp', Semiring.add_zero, Nat.dvd_mul_right]
  by_cases he : d = q
  · simp [he, Ne.symm hne, hq', AddCommMonoid.zero_add, Nat.dvd_mul_left]
  simp only [hd, he, ite_false, Semiring.add_zero]
  split <;> rename_i hf
  · rcases semiprime_divisors hp hq (Nat.mul_div_cancel' hf.2) with h | h | h | h
    · simp [h,hz,Semiring.mul_zero]
    · contradiction
    · contradiction
    · simp [h,hz,Semiring.zero_mul]
  · rfl

private theorem lambda_semiprime (l : AdditiveLog R) {p q} (hp : Prime p) (hq : Prime q)
    (hne : p ≠ q) : vonMangoldt l.L (p*q) = 0 := by
  apply vonMangoldt_off_powers
  rintro ⟨r,k,hr,he⟩
  have root (s) (hs : Prime s) (hd : s ∣ p*q) : s = r := by
    rw [he] at hd
    by_cases h : s = r
    · exact h
    · have h₁ := ((hs.coprime hr h).pow_right (k+1)).eq_one_of_dvd hd
      have := hs.1; omega
  exact hne ((root p hp (Nat.dvd_mul_right ..)).trans (root q hq (Nat.dvd_mul_left ..)).symm)

theorem doubled_semiprime_residual (l : AdditiveLog R) (a : Nat → R) {p q}
    (hp : Prime p) (hq : Prime q) (hne : p ≠ q) (cp cq : R)
    (ap : a p = cp*l.L p) (aq : a q = cq*l.L q) (az : a (p*q) = 0) :
    a (p*q)*l.L (p*q) + conv a a (p*q) - conv muR (fun k => l.L k ^ 2) (p*q) =
      2*(cp*cq-1)*l.L p*l.L q := by
  have hz := lambda_semiprime l hp hq hne
  have vp := vonMangoldt_prime_power l.L hp 0
  have vq := vonMangoldt_prime_power l.L hq 0
  simp only [Nat.zero_add, Nat.pow_one] at vp vq
  rw [← selberg_symmetry_identity l (Nat.mul_pos (by have := hp.1; omega) (by have := hq.1; omega)),
      conv_semiprime _ hp hq hne az, conv_semiprime _ hp hq hne hz, az, hz, vp, vq, ap, aq]
  grind

/-- A concrete instance with no log data as input. -/
theorem omega_selberg_symmetry {n} (hn : 0 < n) :
    vonMangoldt bigOmega n * bigOmega n + conv (vonMangoldt bigOmega) (vonMangoldt bigOmega) n =
      conv muR (fun k => bigOmega k ^ 2) n := selberg_symmetry_identity omegaLog hn

/-- Positive-integer tests, even at all indices, leave the coefficient at zero free. -/
theorem zero_index_counterexample : ∃ a : Nat → Rat, a 1 = 0 ∧
    (∀ n, 2 ≤ n → a n*bigOmega n + conv a a n = conv muR (fun k => bigOmega k^2) n) ∧
    a 0 ≠ vonMangoldt bigOmega 0 := by
  let a := fun n => if n = 0 then 1 else vonMangoldt bigOmega n
  refine ⟨a,by simp [a,vonMangoldt_one],?_,?_⟩
  · intro n hn
    have pos : 0 < n := by omega
    have hc : conv a a n = conv (vonMangoldt bigOmega) (vonMangoldt bigOmega) n :=
      conv_congr pos (fun d e hd he _ => by simp [a,Nat.ne_of_gt hd,Nat.ne_of_gt he])
    rw [hc,← omega_selberg_symmetry pos]
    simp [a,Nat.ne_of_gt pos]
  · decide +kernel

end TrackL.Selberg
