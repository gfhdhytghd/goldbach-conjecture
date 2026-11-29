import CenteredTailCancellation1Plus1.Physical

namespace AD2
open Lean.Grind TrackQ TrackQ.Dirichlet Dispersion
attribute [local instance] Semiring.natCast Ring.intCast

theorem long_prime_coprime {p q : Nat} (hp : Prime p) (hq : 0 < q) (long : q < p) :
    q.Coprime p := by
  rcases hp.divisors (Nat.gcd_dvd_right q p) with one | all
  · exact one
  · have := Nat.le_of_dvd hq (Nat.gcd_dvd_left q p)
    omega

private theorem product_dvd {g k n : Nat} (dg : g ∣ n) (dk : k ∣ n/g) : g*k ∣ n := by
  simpa only [Nat.mul_div_cancel' dg] using Nat.mul_dvd_mul_left g dk

theorem retained_long_prime_level {R : Type} {c : Cuts} (row : Row R c)
    (hp : Prime row.v) (long : row.q < row.v) : row.g*row.level ∣ row.a := by
  have dv := product_dvd row.gDvdQ row.levelDivides.1
  have cop := Nat.Coprime.coprime_dvd_left dv (long_prime_coprime hp row.modulus long)
  exact cop.dvd_of_dvd_mul_right (product_dvd row.gDvdU row.levelDivides.2)

theorem expanded_long_prime_level {g k h d a p q : Nat} (hp : Prime p) (hq : 0 < q)
    (long : q < p) (dg : g ∣ q) (dk : k ∣ q/g) (du : g ∣ a*p)
    (level : k ∣ h*d*(a*p/g)) : g*k ∣ h*d*a := by
  have cop := Nat.Coprime.coprime_dvd_left (product_dvd dg dk) (long_prime_coprime hp hq long)
  apply cop.dvd_of_dvd_mul_right
  have dvd := Nat.mul_dvd_mul_left g level
  rwa [Nat.mul_left_comm g (h*d), Nat.mul_div_cancel' du, ← Nat.mul_assoc] at dvd

theorem prime_tail_iff {q : Nat} (c : Cuts) (hp : Prime q) (one : 1 ≤ c.G)
    (big : c.G < q) (u : Nat) : c.sector q u = .tail ↔ q ∣ u := by
  rcases hp.divisors (Nat.gcd_dvd_right u q) with h | h
  · have hq := hp.1
    have no : ¬ q ∣ u := fun dv => by
      have eqn := Nat.gcd_eq_right dv
      omega
    simp [Cuts.sector,h, Nat.not_lt.mpr one,no]
    split <;> decide
  · have dv : q ∣ u := h ▸ Nat.gcd_dvd_left u q
    simp [Cuts.sector,h,big,dv]

variable {R : Type} [Field R] [LE R]

theorem prime_tail_support {q m : Nat} (l : PrimeLog R) (U V : Nat) (c : Cuts)
    (hp : Prime q) (one : 1 ≤ c.G) (big : c.G < q) (notMultiple : ¬ q ∣ m) :
    coefficient l U V c q .tail m = 0 := by
  unfold coefficient maskedII divisorSum
  apply Eq.trans _ (sum_zero (m+1))
  apply sum_congr
  intro a _
  split <;> rename_i ha
  · have inner : sum (m/a+1) (fun v => if 0 < v ∧ v ∣ m/a then
        (if decide (c.sector q (a*v) = .tail) then high V (vonMangoldt l.L) v else 0) else 0) = 0 := by
      apply Eq.trans _ (sum_zero (m/a+1))
      apply sum_congr
      intro v _
      split <;> rename_i hv
      · have hmul := Nat.mul_dvd_mul_left a hv.2
        rw [Nat.mul_div_cancel' ha.2] at hmul
        have no : c.sector q (a*v) ≠ .tail := fun eqn =>
          notMultiple (Nat.dvd_trans ((prime_tail_iff c hp one big _).mp eqn) hmul)
        simp [no]
      · rfl
    dsimp only
    rw [inner,Semiring.mul_zero]
  · rfl

/-- For the genuine masked Vaughan coefficient a prime denominator produces a
constant left polynomial at every sample in the entire large-g part. -/
theorem prime_tail_constant {q : Nat} (E : AdditivePhase q R) (l : PrimeLog R)
    (U V M : Nat) (c : Cuts) (w : Nat → R) (hp : Prime q) (one : 1 ≤ c.G)
    (big : c.G < q) (j : Int) :
    sum M (fun m => coefficient l U V c q .tail m*w m*E.e (j*m)) =
    sum M (fun m => coefficient l U V c q .tail m*w m) := by
  apply sum_congr
  intro m _
  by_cases hm : q ∣ m
  · have he : Cong q (j*m) 0 := by
      apply cong_iff.mpr
      rw [Int.sub_zero]
      exact Int.dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mpr hm)
    rw [E.periodic he,E.zero,Semiring.mul_one]
  · rw [prime_tail_support l U V c hp one big hm]
    grind

end AD2
