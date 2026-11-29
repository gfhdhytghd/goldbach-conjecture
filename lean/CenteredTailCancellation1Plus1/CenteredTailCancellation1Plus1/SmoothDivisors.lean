import CenteredTailCancellation1Plus1.Squarefree

namespace AE3
open TrackQ Dirichlet

/-- Every prime divisor of n divides q. Includes n = 1. -/
def Smooth (q n : Nat) : Prop := ∀ p, Prime p → p ∣ n → p ∣ q

private theorem split_support (q n : Nat) (hn : 0 < n) :
    ∃ s c, n = s*c ∧ c.Coprime q ∧ ∀ d : Nat, d.Coprime q → d.Coprime s := by
  apply prime_induction (P := fun n =>
    ∃ s c, n = s*c ∧ c.Coprime q ∧ ∀ d : Nat, d.Coprime q → d.Coprime s) _ _ hn
  · exact ⟨1,1,rfl,by simp,fun _ _ => by simp⟩
  · intro p n hp _ ih
    obtain ⟨s,c,eqn,hc,hs⟩ := ih
    by_cases h : p ∣ q
    · exact ⟨p*s,c,by rw [eqn,Nat.mul_assoc],hc,
        fun d hd => (hd.coprime_dvd_right h).mul_right (hs d hd)⟩
    · exact ⟨s,p*c,by rw [eqn,Nat.mul_left_comm],(hp.coprime_of_not_dvd h).mul_left hc,hs⟩

open Classical in
theorem restricted_moebius_divisors (q n : Nat) (hn : 0 < n) :
    divisorSum n (fun d _ => if d.Coprime q then moebius d else 0) =
      if Smooth q n then 1 else 0 := by
  obtain ⟨s,c,eqn,hc,hs⟩ := split_support q n hn
  have hcn : c ∣ n := eqn ▸ Nat.dvd_mul_left ..
  have hcp := Nat.pos_of_dvd_of_pos hcn hn
  have allowed (d : Nat) : d ∣ n ∧ d.Coprime q ↔ d ∣ c := by
    constructor
    · rintro ⟨hd,co⟩
      exact (hs d co).dvd_of_dvd_mul_left (eqn ▸ hd)
    · exact fun h => ⟨Nat.dvd_trans h hcn,hc.coprime_dvd_left h⟩
  have smooth : Smooth q n ↔ c = 1 := by
    constructor
    · intro h
      apply Classical.byContradiction
      intro hne
      obtain ⟨p,hp,dvd⟩ := exists_prime_factor (by omega : 2 ≤ c)
      have := (hc.coprime_dvd_left dvd).eq_one_of_dvd (h p hp (Nat.dvd_trans dvd hcn))
      have := hp.1
      omega
    · intro he p hp hd
      apply Classical.byContradiction
      intro h
      have := (allowed p).mp ⟨hd,hp.coprime_of_not_dvd h⟩
      rw [he,Nat.dvd_one] at this
      have := hp.1
      omega
  let f := fun d => if 0 < d ∧ d ∣ c then moebius d else 0
  calc
    _ = sum (n+1) f := by
      apply sum_congr
      intro d _
      have := allowed d
      dsimp only [f]
      split <;> (try split) <;> (try split) <;> grind
    _ = sum (c+1) f := by
      apply sum_extend _ (by have := Nat.le_of_dvd hn hcn; omega)
      intro d lo _
      have h : ¬ d ∣ c := fun dv => by have := Nat.le_of_dvd hcp dv; omega
      simp [f,h]
    _ = unitSeq c := by
      simpa only [f,conv,divisorSum,Int.mul_one] using moebius_mul_one hcp
    _ = _ := by simp [unitSeq,smooth]

open Classical in
theorem restricted_tail (q n u : Nat) (hn : 0 < n) :
    divisorSum n (fun d _ => if d.Coprime q ∧ u < d then moebius d else 0) =
      (if Smooth q n then 1 else 0) -
      divisorSum n (fun d _ => if d.Coprime q ∧ d ≤ u then moebius d else 0) := by
  rw [← restricted_moebius_divisors q n hn]
  unfold divisorSum
  rw [← sum_sub]
  apply sum_congr
  intro d _
  split <;> (try split) <;> (try split) <;> (try split) <;> grind

theorem pieceA_squareful {q b : Nat} (hq : 0 < q) (hb : 0 < b) (hs : ¬ Squarefree q) :
    moebius q = 0 ∧ moebius (q*b) = 0 := by
  exact ⟨moebius_not_squarefree hq hs, moebius_not_squarefree (Nat.mul_pos hq hb)
    (fun h => hs fun p hp dv => h p hp (Nat.dvd_trans dv (Nat.dvd_mul_right ..)))⟩


theorem disjoint_B {a k p : Nat} (hk : 0 < k) (hp : 0 < p) :
    k*p ∣ a*p ∧ ¬ k*p ∣ a ↔ ∃ b, a = k*b ∧ ¬ p ∣ b := by
  constructor
  · rintro ⟨hm,hn⟩
    obtain ⟨b,rfl⟩ := Nat.dvd_of_mul_dvd_mul_right hp hm
    exact ⟨b,rfl,fun h => hn (Nat.mul_dvd_mul_left k h)⟩
  · rintro ⟨b,rfl,hn⟩
    exact ⟨Nat.mul_dvd_mul_right (Nat.dvd_mul_right ..) p,
      fun h => hn (Nat.dvd_of_mul_dvd_mul_left hk h)⟩

private theorem moebius_overlapping {b k : Nat} (hb : 0 < b) (hk : 0 < k) (h : ¬ b.Coprime k) :
    moebius (k*b) = 0 := by
  change ¬ b.gcd k = 1 at h
  have pos := Nat.gcd_pos_of_pos_left k hb
  obtain ⟨p,hp,hd⟩ := exists_prime_factor (by omega : 2 ≤ b.gcd k)
  exact moebius_square_factor hp (Nat.mul_pos hk hb)
    (Nat.mul_dvd_mul (Nat.dvd_trans hd (Nat.gcd_dvd_right ..)) (Nat.dvd_trans hd (Nat.gcd_dvd_left ..)))

open Classical in
/-- Exact coefficient of w(ell/T) in the exceptional branch with q=k*p.
The exclusion of p | b prevents double-counting branch A, also when p | k. -/
theorem pieceB_coefficient {k p ell U : Nat} (hk : 0 < k) (hp : Prime p) (hl : 0 < ell) :
    divisorSum ell (fun b _ => if ¬ p ∣ b ∧ U < k*b then moebius (k*b) else 0) =
    moebius k * ((if Smooth (k*p) ell then 1 else 0) -
      divisorSum ell (fun b _ => if b.Coprime (k*p) ∧ b ≤ U/k then moebius b else 0)) := by
  rw [← restricted_tail (k*p) ell (U/k) hl]
  unfold divisorSum
  rw [← sum_scale]
  apply sum_congr
  intro b _
  split <;> rename_i hb
  · have equiv : b.Coprime p ↔ ¬ p ∣ b := by
      exact ⟨fun co dv => by have := co.symm.eq_one_of_dvd dv; have := hp.1; omega,
        fun h => (hp.coprime_of_not_dvd h).symm⟩
    have size : U/k < b ↔ U < k*b := by
      rw [Nat.div_lt_iff_lt_mul hk,Nat.mul_comm b k]
    dsimp only
    simp only [Nat.coprime_mul_iff_right,equiv,size]
    by_cases co : b.Coprime k
    · rw [moebius_multiplicative hk hb.1 co.symm]
      split <;> split <;> grind
    · rw [moebius_overlapping hb.1 hk co]
      split <;> split <;> grind
  · grind

end AE3
