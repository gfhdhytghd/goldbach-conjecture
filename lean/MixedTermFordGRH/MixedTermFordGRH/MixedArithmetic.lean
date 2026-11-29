import MixedTermFordGRH.SmoothRoughFactor

namespace MixedTermFordGRH

private def muL (xs : List Nat) : Rat := if xs.Nodup then (-1)^xs.length else 0
private def phiL : List Nat → Rat
  | [] => 1
  | p::ps => (if p ∈ ps then (p : Rat) else (p : Rat)-1) * phiL ps

private theorem phiL_perm {xs ys : List Nat} (hp : xs.Perm ys) : phiL xs = phiL ys := by
  induction hp with
  | nil => rfl
  | cons p hh ih => simp only [phiL,hh.mem_iff,ih]
  | swap p q ps =>
    by_cases e : p = q
    · subst q; rfl
    · have e' := Ne.symm e
      simp only [phiL, List.mem_cons, e, e',false_or]
      grind
  | trans _ _ h g => exact h.trans g

private theorem muL_perm {xs ys : List Nat} (h : xs.Perm ys) : muL xs = muL ys := by
  simp only [muL,h.nodup_iff,h.length_eq]

private theorem phiL_append {xs ys : List Nat} (dis : ∀ p ∈ xs, p ∉ ys) :
    phiL (xs++ys) = phiL xs * phiL ys := by
  induction xs with
  | nil => simp [phiL,Rat.one_mul]
  | cons p ps ih =>
    simp only [List.cons_append,phiL,List.mem_append,dis p (by simp),or_false,
      ih (fun p hp => dis p (by simp [hp])),Rat.mul_assoc]

private theorem muL_append {xs ys : List Nat} (dis : ∀ p ∈ xs, p ∉ ys) :
    muL (xs++ys) = muL xs * muL ys := by
  have nd : (xs++ys).Nodup ↔ xs.Nodup ∧ ys.Nodup := by
    simp only [List.nodup_append]
    grind
  by_cases hx : xs.Nodup <;> by_cases hy : ys.Nodup <;>
    simp [muL,nd,hx,hy,Rat.zero_mul,Rat.mul_zero,Lean.Grind.Semiring.pow_add]

noncomputable def mu (n : Nat) := if n = 0 then 0 else muL (factors n)
noncomputable def phi (n : Nat) := if n = 0 then 0 else phiL (factors n)

@[simp] theorem mu_zero : mu 0 = 0 := rfl
@[simp] theorem phi_zero : phi 0 = 0 := rfl

private theorem mu_pos_input (hn : 0 < n) : mu n = muL (factors n) := by
  simp [mu,Nat.ne_of_gt hn]

private theorem phi_pos_input (hn : 0 < n) : phi n = phiL (factors n) := by
  simp [phi,Nat.ne_of_gt hn]

theorem mu_one : mu 1 = 1 := by
  have e := factors_perm (ps := []) (n := 1) (by simp) (by decide) rfl
  exact (muL_perm e).trans (by decide)
theorem phi_one : phi 1 = 1 :=
  phiL_perm (factors_perm (ps := []) (by simp) (by decide) rfl)

theorem mu_prime (hp : Prime p) : mu p = -1 := by
  have e := factors_perm (n := p) (ps := [p]) (by simpa using hp) (by have := hp.1; omega) (by simp)
  rw [mu_pos_input (by have := hp.1; omega)]
  simpa [muL,List.nodup_cons,Rat.pow_succ,Rat.pow_zero,Rat.one_mul] using muL_perm e

theorem phi_prime (hp : Prime p) : phi p = (p : Rat)-1 := by
  have e := factors_perm (n := p) (ps := [p]) (by simpa using hp) (by have := hp.1; omega) (by simp)
  rw [phi_pos_input (by have := hp.1; omega)]
  simpa [phiL,Rat.mul_one] using phiL_perm e

private theorem phiL_pos {ps : List Nat} (h : ∀ p ∈ ps, Prime p) : 0 < phiL ps := by
  induction ps with
  | nil => decide
  | cons p ps ih =>
    have hp : (1 : Rat) < p := Rat.natCast_lt_natCast.mpr (h p (by simp)).1
    apply Rat.mul_pos _ (ih (fun p hp => h p (by simp [hp])))
    split <;> grind

theorem phi_pos (hn : 0 < n) : 0 < phi n := by
  rw [phi_pos_input hn]
  exact phiL_pos (factors_spec hn).2

private theorem factors_mul (ha : 0 < a) (hb : 0 < b) :
    (factors (a*b)).Perm (factors a ++ factors b) := by
  refine factors_perm ?_ (Nat.mul_pos ha hb) ?_
  · intro p h
    exact (List.mem_append.mp h).elim ((factors_spec ha).2 p) ((factors_spec hb).2 p)
  · simp [(factors_spec ha).1,(factors_spec hb).1]

private theorem dvd_of_mem_factor (hn : 0 < n) (h : p ∈ factors n) : p ∣ n := by
  rw [← (factors_spec hn).1]
  exact (prime_dvd_prod_iff ((factors_spec hn).2 p h) (factors_spec hn).2).mpr h

private theorem disjoint_factors (ha : 0 < a) (hb : 0 < b) (hc : Nat.Coprime a b) :
    ∀ p ∈ factors a, p ∉ factors b := by
  intro p h k
  exact Nat.not_coprime_of_dvd_of_dvd ((factors_spec ha).2 p h).1
    (dvd_of_mem_factor ha h) (dvd_of_mem_factor hb k) hc

theorem mu_mul (ha : 0 < a) (hb : 0 < b) (hc : Nat.Coprime a b) :
    mu (a*b) = mu a*mu b := by
  rw [mu_pos_input (Nat.mul_pos ha hb),mu_pos_input ha,mu_pos_input hb]
  exact (muL_perm (factors_mul ha hb)).trans (muL_append (disjoint_factors ha hb hc))

theorem phi_mul (ha : 0 < a) (hb : 0 < b) (hc : Nat.Coprime a b) :
    phi (a*b) = phi a*phi b := by
  rw [phi_pos_input (Nat.mul_pos ha hb),phi_pos_input ha,phi_pos_input hb]
  exact (phiL_perm (factors_mul ha hb)).trans (phiL_append (disjoint_factors ha hb hc))

theorem mu_zero_of_overlap (ha : 0 < a) (hb : 0 < b) (hc : ¬Nat.Coprime a b) :
    mu (a*b) = 0 := by
  have gpos := Nat.gcd_pos_of_pos_left b ha
  obtain ⟨ps,e,hh⟩ := exists_prime_factor_list (a.gcd b) gpos
  cases ps with
  | nil => exact False.elim (hc (by simpa [Nat.Coprime] using e.symm))
  | cons p ps =>
    have hd : p ∣ a.gcd b := e ▸ Nat.dvd_mul_right p ps.prod
    have hp := hh p (by simp)
    have mem {n : Nat} (hn : 0 < n) (h : p ∣ n) : p ∈ factors n :=
      (prime_dvd_prod_iff hp (factors_spec hn).2).mp (by rwa [(factors_spec hn).1])
    have u := mem ha (Nat.dvd_trans hd (Nat.gcd_dvd_left ..))
    have v := mem hb (Nat.dvd_trans hd (Nat.gcd_dvd_right ..))
    have notND : ¬(factors a ++ factors b).Nodup := by
      intro h
      exact (List.nodup_append.mp h).2.2 p u p v rfl
    rw [mu_pos_input (Nat.mul_pos ha hb),muL_perm (factors_mul ha hb)]
    simp [muL,notND]

theorem divisors_prime (hp : Prime p) : (divisors p).Perm [1,p] := by
  have hn : 1 ≠ p := by have := hp.1; omega
  apply (List.perm_ext_iff_of_nodup (divisors_nodup _) (by simp [List.nodup_cons,hn])).mpr
  intro d
  rw [mem_divisors (by have := hp.1; omega)]
  simp only [List.mem_cons,List.not_mem_nil,or_false]
  exact ⟨hp.2 _, fun h => h.elim (fun e => e ▸ Nat.one_dvd _) (fun e => e ▸ Nat.dvd_refl _)⟩

end MixedTermFordGRH
