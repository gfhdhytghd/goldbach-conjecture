import CenteredTailCancellation1Plus1.Upstream.Base.Foundation.RamanujanArithmetic

namespace TrackQ
open Dirichlet

theorem Prime.coprime_of_not_dvd {p n} (hp : Prime p) (h : ¬p ∣ n) : p.Coprime n :=
  (hp.divisors (Nat.gcd_dvd_left p n)).resolve_right (fun he => h (he ▸ Nat.gcd_dvd_right p n))

private theorem prime_part {p n} (hp : Prime p) (hn : 0 < n) :
    ∃ k m, 0 < m ∧ p.Coprime m ∧ n = p^k*m := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    have hbig := hp.1
    by_cases h : p ∣ n
    · have he := Nat.mul_div_cancel' h
      obtain ⟨k,m,hm,hc,hx⟩ := ih (n/p) (Nat.div_lt_self hn hbig)
        (Nat.div_pos (Nat.le_of_dvd hn h) (by omega))
      exact ⟨k+1,m,hm,hc,by rw [Nat.pow_succ]; grind⟩
    · exact ⟨0,n,hn,hp.coprime_of_not_dvd h,by simp⟩

private theorem divisor_hit {q} (hq : 0 < q) (d : Nat) :
    divisorSum q (fun a _ => if a = d then (1 : Int) else 0) = if d ∣ q then 1 else 0 := by
  by_cases h : d ∣ q
  · exact (divisor_pick hq h (fun _ _ => (1 : Int))).trans (ite_eq_left h).symm
  · rw [ite_eq_right h]
    apply Eq.trans _ (sum_zero (q+1))
    apply sum_congr
    intro a _
    split <;> (try split) <;> grind

private theorem moebius_at_power {p} (hp : Prime p) (k : Nat) :
    moebius (p^k) = (if p^k = 1 then 1 else 0) - (if p^k = p then 1 else 0) := by
  let M := fun n : Nat => (if n = 1 then (1 : Int) else 0) - (if n = p then 1 else 0)
  have H (n) (hn : 0 < n) (hd : n ∣ p^k) : moebius n = M n := by
    induction n using Nat.strongRecOn with
    | ind n ih =>
      apply divisor_last_unique hn
      · have he := moebius_mul_one hn
        simp only [conv,Int.mul_one] at he
        rw [he]
        have hsum : divisorSum n (fun d _ => M d) =
            divisorSum n (fun d _ => if d = 1 then (1 : Int) else 0) -
            divisorSum n (fun d _ => if d = p then (1 : Int) else 0) := by
          unfold divisorSum
          rw [← sum_sub]
          apply sum_congr
          intro d _
          split <;> first | rfl | grind
        rw [hsum,divisor_hit hn,divisor_hit hn,ite_eq_left (Nat.one_dvd _)]
        by_cases h : p ∣ n
        · have hne : n ≠ 1 := fun he => by have := Nat.le_of_dvd hn h; have := hp.1; omega
          simp [unitSeq,h,hne]
        · have he := ((hp.coprime_of_not_dvd h).symm.pow_right k).eq_one_of_dvd hd
          rw [ite_eq_right h]; simp [unitSeq,he]
      · intro d hlt hdn
        exact ih d hlt (Nat.pos_of_dvd_of_pos hdn hn) (Nat.dvd_trans hdn hd)
  exact H _ (Nat.pow_pos (by have := hp.1; omega)) (Nat.dvd_refl _)

theorem moebius_square_factor {p q} (hp : Prime p) (hq : 0 < q) (hd : p*p ∣ q) :
    moebius q = 0 := by
  obtain ⟨k,m,hm,hc,hfac⟩ := prime_part hp hq
  rw [hfac,moebius_multiplicative (Nat.pow_pos (by have := hp.1; omega)) hm (hc.pow_left k),moebius_at_power hp]
  have hpp := hc.mul_left hc
  have hpow := hpp.dvd_of_dvd_mul_right (hfac ▸ hd)
  have hb := hp.1
  have hlt : p < p*p := by have := (Nat.lt_mul_iff_one_lt_right (by omega : 0 < p)).mpr hb; omega
  have hle := Nat.le_of_dvd (Nat.pow_pos (by omega : 0 < p)) hpow
  simp [Nat.ne_of_gt (by omega : 1 < p^k),Nat.ne_of_gt (by omega : p < p^k)]

theorem moebius_not_squarefree {q} (hq : 0 < q) (hs : ¬ Squarefree q) : moebius q = 0 := by
  apply Classical.byContradiction
  intro h
  exact hs fun p hp hd => h (moebius_square_factor hp hq hd)

end TrackQ
