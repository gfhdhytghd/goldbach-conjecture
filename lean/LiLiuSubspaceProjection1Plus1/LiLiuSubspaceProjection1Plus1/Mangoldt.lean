import LiLiuSubspaceProjection1Plus1.Primes
namespace Window
private def smallDivisor (n d : Nat) := decide (2≤d) && n%d==0
private def firstDivisor (n : Nat) := (List.range (n.sqrt+1)).find? (smallDivisor n)

/-- First divisor trial, followed by an exact pure-power test. -/
def mangoldtBase (N n : Nat) : Nat :=
  if n<2 ∨ Nat.gcd n N ≠ 1 then 0 else
    match firstDivisor n with
    | none => n
    | some p => if (List.range (n.log2+1)).any (fun e => p^e==n) then p else 0

private theorem first_divisor_prime {n d : Nat} (found : firstDivisor n=some d) :
    Nat.Prime d ∧ d ∣ n := by
  obtain ⟨tested,_,first⟩ := List.find?_range_eq_some.mp found
  have test : 2≤d ∧ n%d=0 := by simpa [smallDivisor] using tested
  have dd := Nat.dvd_of_mod_eq_zero test.2
  refine ⟨⟨test.1,?_⟩,dd⟩
  intro a ad
  by_cases unit : a=1
  · exact .inl unit
  right
  have ap : 0<a := by
    apply Classical.byContradiction
    intro h
    have z : a=0 := by omega
    simp [z] at ad
    omega
  have le := Nat.le_of_dvd (show 0<d by omega) ad
  apply Classical.byContradiction
  intro h
  have early := first a (by omega)
  have a2 : 2≤a := by omega
  have rem := Nat.mod_eq_zero_of_dvd (Nat.dvd_trans ad dd)
  simp [smallDivisor,a2,rem] at early

private theorem no_divisor_prime {n : Nat} (hn : 2≤n) (found : firstDivisor n=none) :
    Nat.Prime n := by
  apply prime_of_trial
  simp only [trialPrime,hn,decide_true,Bool.true_and,List.all_eq_true]
  intro d hd
  have tested := List.find?_range_eq_none.mp found d (List.mem_range.mp hd)
  by_cases h : d<2
  · simp [h]
  · have hd2 : 2≤d := by omega
    simpa [smallDivisor,hd2,h] using tested

theorem prime_divisor_of_power {p q e : Nat} (pp : Nat.Prime p) (pq : Nat.Prime q)
    (d : p ∣ q^e) : p=q := by
  by_cases hd : p ∣ q
  · rcases pq.2 p hd with h | h
    · have := pp.1; omega
    · exact h
  · have cp : Nat.Coprime p q := by
      rcases pp.2 (Nat.gcd p q) (Nat.gcd_dvd_left p q) with h | h
      · exact h
      · have dv := Nat.gcd_dvd_right p q
        exact (hd (h ▸ dv)).elim
    have one := (cp.pow_right e).eq_one_of_dvd d
    have := pp.1; omega

/-- Exact support and base of the arithmetic weights used by the small certificate. -/
theorem mangoldtBase_spec {N n p : Nat} (hp : 0<p) :
    mangoldtBase N n=p ↔ Nat.Coprime n N ∧ Nat.Prime p ∧ ∃ e, 1≤e ∧ n=p^e := by
  constructor
  · intro h
    by_cases bad : n<2 ∨ Nat.gcd n N ≠ 1
    · simp [mangoldtBase,bad] at h; omega
    have hn : 2≤n := by omega
    have cp : Nat.Coprime n N := by change Nat.gcd n N=1; omega
    refine ⟨cp,?_⟩
    cases fd : firstDivisor n with
    | none =>
      have np : n=p := by simpa [mangoldtBase,bad,fd] using h
      rw [← np]
      exact ⟨no_divisor_prime hn fd,1,by decide,by simp⟩
    | some d =>
      by_cases good : (List.range (n.log2+1)).any (fun e => d^e==n)=true
      · have dp : d=p := by simpa [mangoldtBase,bad,fd,good] using h
        rw [← dp]
        obtain ⟨e,_,v⟩ := List.any_eq_true.mp good
        have val : d^e=n := by simpa using v
        cases e with
        | zero => simp at val; omega
        | succ e => exact ⟨(first_divisor_prime fd).1,e+1,by omega,val.symm⟩
      · simp [mangoldtBase,bad,fd,good] at h; omega
  · rintro ⟨cp,pp,e,ep,val⟩
    have pn : p≤n := by
      have t := Nat.pow_le_pow_right (n:=p) hp ep
      simpa [←val] using t
    have p2 := pp.1
    have hn : 2≤n := by omega
    have bad : ¬(n<2 ∨ Nat.gcd n N ≠ 1) := by
      change Nat.gcd n N=1 at cp
      omega
    cases fd : firstDivisor n with
    | none =>
      have pd : p ∣ n := by
        rw [val]; cases e with
        | zero => omega
        | succ e => exact ⟨p^e, by simp [Nat.pow_succ,Nat.mul_comm]⟩
      have np := no_divisor_prime hn fd
      rcases np.2 p pd with h | h
      · omega
      · simpa [mangoldtBase,bad,fd] using h.symm
    | some d =>
      obtain ⟨prim,dv⟩ := first_divisor_prime fd
      have dp := prime_divisor_of_power prim pp (val ▸ dv)
      subst d
      have limit : e≤n.log2 := (Nat.le_log2 (by omega)).mpr (val ▸ Nat.pow_le_pow_left p2 e)
      have good : (List.range (n.log2+1)).any (fun j => p^j==n)=true :=
        List.any_eq_true.mpr ⟨e,List.mem_range.mpr (by omega),by simp [val]⟩
      simp [mangoldtBase,bad,fd,good]
end Window
