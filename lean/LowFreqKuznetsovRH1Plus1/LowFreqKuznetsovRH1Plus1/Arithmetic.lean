import LowFreqKuznetsovRH1Plus1.Foundation.Squarefree
import LowFreqKuznetsovRH1Plus1.Foundation.Fourier

namespace AB1
open TrackQ TrackQ.Dirichlet
attribute [local instance] Lean.Grind.Semiring.natCast

/-- All three unit conditions, including the one from the definition of g. -/
theorem simultaneous_mask (h : Int) (d b : Nat) {r : Nat} (hr : 0 < r) :
    divisorSum r (fun k _ => if k ∣ h.natAbs*d*b then moebius k else 0) =
      if h.natAbs.Coprime r ∧ d.Coprime r ∧ b.Coprime r then (1 : Int) else 0 := by
  simpa only [muR, Int.cast_eq, Nat.coprime_mul_iff_left, and_assoc] using
    (unit_mask (R := Int) hr (h.natAbs*d*b)).symm

/-- Restoring all completion residues, including zero, with the r-unit mask.
This is the finite geometric recombination used before the trace formula. -/
theorem masked_completion {R : Type} [Lean.Grind.CommRing R] {r : Nat}
    (E : AdditivePhase r R) (h T : Int) (d b : Nat) :
    divisorSum r (fun k _ => if k ∣ h.natAbs*d*b then muR (R := R) k else 0) *
      sum r (fun s => E.e (-(s : Int)*(d*b : Nat)) * kloosterman E s T) =
      if h.natAbs.Coprime r ∧ d.Coprime r ∧ b.Coprime r then
        (r : R)*E.e (T*inverse r (d*b : Nat)) else 0 := by
  rw [← unit_mask E.positive]
  simp only [Nat.coprime_mul_iff_left,and_assoc]
  split
  next good =>
    have hu : UnitAt r (d*b : Nat) := Nat.coprime_mul_iff_left.mpr good.2
    rw [Lean.Grind.Semiring.one_mul]
    exact (kloosterman_completion E _ T hu).symm
  next => exact Lean.Grind.Semiring.zero_mul _

/-- The remaining divisor is imposed on the multiplier, independently of the trace modulus. -/
theorem cancel_gcd_factor {k : Nat} (hk : 0 < k) (a b : Nat) :
    k ∣ a*b ↔ k / k.gcd a ∣ b := by
  let c := k.gcd a
  have hc : 0 < c := Nat.gcd_pos_of_pos_left _ hk
  have he : c*(k/c) = k := Nat.mul_div_cancel' (Nat.gcd_dvd_left ..)
  rw [← Nat.dvd_gcd_mul_iff_dvd_mul]
  change k ∣ c*b ↔ _
  rw [← he, Nat.mul_dvd_mul_iff_left hc]
  rw [he]

theorem multiplier_mask {k g : Nat} (hk : 0 < k) (hg : 0 < g) (H u : Nat) :
    (g ∣ u ∧ k ∣ H*(u/g)) ↔ g*(k/k.gcd H) ∣ u := by
  rw [cancel_gcd_factor hk]
  constructor
  · intro ⟨hu,hj⟩
    simpa only [Nat.mul_div_cancel' hu] using Nat.mul_dvd_mul_left g hj
  · rintro ⟨j, rfl⟩
    rw [Nat.mul_assoc, Nat.mul_div_cancel_left _ hg]
    exact ⟨Nat.dvd_mul_right .., Nat.dvd_mul_right ..⟩

/-- The Möbius factor at a vanishes unless the quotient after removing gcd(a,m)
is coprime to the whole m, including primes dividing both c and m/c. -/
private theorem free_coprime {a m : Nat} (ha : 0 < a) (hn : moebius a ≠ 0) :
    (a/(a.gcd m)).Coprime m := by
  let c := a.gcd m
  have hc : 0 < c := Nat.gcd_pos_of_pos_left _ ha
  have ea : c*(a/c) = a := Nat.mul_div_cancel' (Nat.gcd_dvd_left ..)
  have em : c*(m/c) = m := Nat.mul_div_cancel' (Nat.gcd_dvd_right ..)
  have hf : (a/c).Coprime (m/c) := Nat.coprime_div_gcd_div_gcd hc
  have hfc : (a/c).Coprime c := by
    apply Classical.byContradiction
    intro hh
    have hg : 0 < (a/c).gcd c := Nat.gcd_pos_of_pos_right _ hc
    have h₂ : 2 ≤ (a/c).gcd c := by change ¬ (a/c).gcd c = 1 at hh; omega
    obtain ⟨p,hp,hd⟩ := exists_prime_factor h₂
    have pc := Nat.dvd_trans hd (Nat.gcd_dvd_right ..)
    have pq := Nat.dvd_trans hd (Nat.gcd_dvd_left ..)
    exact hn (moebius_square_factor hp ha (ea ▸ Nat.mul_dvd_mul pc pq))
  have result := hfc.mul_right hf
  rwa [em] at result

/-- On the support of μ the admissible allocation is unique. -/
theorem vaughan_allocation {a m : Nat} (ha : 0 < a) (hm : 0 < m)
    (hn : moebius a ≠ 0) (v c : Nat) :
    (c ∣ a ∧ c ∣ m ∧ (a/c).Coprime m ∧ m/c ∣ v) ↔
      c = a.gcd m ∧ m ∣ a*v := by
  constructor
  · rintro ⟨hca,hcm,hcp,hv⟩
    have he : c*(a/c) = a := Nat.mul_div_cancel' hca
    have eg : a.gcd m = c := by
      conv => lhs; rw [← he]
      rw [hcp.gcd_mul_right_cancel, Nat.gcd_eq_left hcm]
    exact ⟨eg.symm,(cancel_gcd_factor hm a v).2 (by rwa [Nat.gcd_comm,eg])⟩
  · rintro ⟨rfl,h⟩
    exact ⟨Nat.gcd_dvd_left ..,Nat.gcd_dvd_right ..,free_coprime ha hn,
      by simpa only [Nat.gcd_comm m a] using (cancel_gcd_factor hm a v).1 h⟩

theorem vaughan_mobius_value {a m : Nat} (ha : 0 < a) (hn : moebius a ≠ 0) :
    moebius a = moebius (a.gcd m) * moebius (a/(a.gcd m)) := by
  have hc := Nat.gcd_pos_of_pos_left m ha
  have hd := Nat.gcd_dvd_left a m
  have he := Nat.mul_div_cancel' hd
  have hm := moebius_multiplicative hc (Nat.div_pos (Nat.le_of_dvd ha hd) hc)
    (((free_coprime (m := m) ha hn).coprime_dvd_right (Nat.gcd_dvd_right ..)).symm)
  rwa [he] at hm

/-- Pointwise divisor-sum identity, including a with μ(a)=0. -/
theorem vaughan_divisor_sum {m a : Nat} (hm : 0 < m) (ha : 0 < a) (v : Nat) :
    divisorSum m (fun c j =>
      if c ∣ a ∧ (a/c).Coprime m ∧ j ∣ v then moebius c * moebius (a/c) else 0) =
      if m ∣ a*v then moebius a else 0 := by
  by_cases hn : moebius a = 0
  · rw [hn,ite_self]
    apply Eq.trans _ (sum_zero (m+1))
    apply sum_congr
    intro c _
    split
    next h =>
      dsimp only
      split
      next h' =>
        obtain ⟨hca,hcp,_⟩ := h'
        have pos := h.1
        have eqn := moebius_multiplicative pos (Nat.div_pos (Nat.le_of_dvd ha hca) pos)
          ((hcp.coprime_dvd_right h.2).symm)
        rw [Nat.mul_div_cancel' hca,hn] at eqn
        exact eqn.symm
      next => rfl
    next => rfl
  · let c := a.gcd m
    have hcm : c ∣ m := Nat.gcd_dvd_right ..
    have pick := divisor_pick hm hcm (fun _ _ => if m ∣ a*v then moebius a else (0 : Int))
    refine Eq.trans ?_ pick
    apply divisor_congr hm
    intro i j hi _ e
    have him : i ∣ m := e ▸ Nat.dvd_mul_right ..
    have hj : m/i = j := by rw [← e,Nat.mul_div_cancel_left _ hi]
    have hh := vaughan_allocation ha hm hn v i
    simp only [him,true_and,hj] at hh
    simp only [hh]
    by_cases he : i = c
    · subst i
      simp [c, vaughan_mobius_value (m := m) ha hn |>.symm]
    · simp [c] at he
      simp [c,he]

/-- Every divisor of a power of p is a power of that same p (exponent zero allowed). -/
theorem divisor_of_prime_power {p : Nat} (hp : Prime p) (e j : Nat) (h : j ∣ p^e) :
    ∃ i, i ≤ e ∧ j = p^i := by
  induction e generalizing j with
  | zero => exact ⟨0,by decide, Nat.eq_one_of_dvd_one (by simpa using h)⟩
  | succ e ih =>
    rw [Nat.pow_succ] at h
    by_cases hpdiv : p ∣ j
    · obtain ⟨v,rfl⟩ := hpdiv
      rw [Nat.mul_comm (p^e) p] at h
      obtain ⟨i,hi,he⟩ := ih v (Nat.dvd_of_mul_dvd_mul_left (by have := hp.1; omega) h)
      exact ⟨i+1,by omega,by rw [he,Nat.pow_succ,Nat.mul_comm]⟩
    · obtain ⟨i,hi,he⟩ := ih j ((hp.coprime_of_not_dvd hpdiv).symm.dvd_of_dvd_mul_right h)
      exact ⟨i,by omega,he⟩

theorem mangoldt_piece {a m v : Nat} {R : Type} [Lean.Grind.CommRing R] (w : Nat → R)
    (hm : 0 < m) (h : m ∣ a*v) (hv : vonMangoldt w v ≠ 0) :
    ∃ p e i, Prime p ∧ v = p^(e+1) ∧ i ≤ e+1 ∧ m/(a.gcd m) = p^i := by
  have hvp : IsPrimePower v := Classical.byContradiction fun hh => hv (vonMangoldt_off_powers w hh)
  obtain ⟨p,e,hp,he⟩ := hvp
  have hh := (cancel_gcd_factor hm a v).1 h
  rw [Nat.gcd_comm m a,he] at hh
  obtain ⟨i,hi,hi'⟩ := divisor_of_prime_power hp (e+1) _ hh
  exact ⟨p,e,i,hp,he,hi,hi'⟩

end AB1
