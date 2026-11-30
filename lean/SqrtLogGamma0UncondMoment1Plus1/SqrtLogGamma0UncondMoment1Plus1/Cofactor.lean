import SqrtLogGamma0UncondMoment1Plus1.Mean

namespace AN5.Cofactor
open TrackQ TrackQ.Dirichlet Lean.Grind
attribute [local instance] Semiring.natCast Ring.intCast

def density (q : Nat) : Rat := (phi q : Rat)/(q:Rat)

private theorem cast_div {n : Nat} (w : Nat → Nat → Int) :
    ((divisorSum n w : Int):Rat) = divisorSum n (fun j k => (w j k : Rat)) := by
  unfold divisorSum
  rw [cast_sum]
  apply sum_congr
  intro j _
  split <;> simp

theorem density_rows {n L : Nat} (hn : 0 < n) (hL : 0 < L) :
    density (L*n) = divisorSum n (fun j _ =>
      if j.Coprime L then density L*(moebius j:Rat)/(j:Rat) else 0) := by
  let den : Rat := (L:Rat)*(n:Rat)
  have eqn := congrArg (fun i : Int => (i:Rat)/den) (AI2.flat_density hn L).symm
  change (phi (n*L):Rat)/den = ((divisorSum n (fun j t => if j.Coprime L then moebius j*t*phi L else 0):Int):Rat)/den at eqn
  rw [cast_div] at eqn
  unfold density
  rw [Nat.mul_comm L n,show ((n*L:Nat):Rat) = den from by dsimp [den]; grind only]
  rw [eqn,Field.div_eq_mul_inv,divisorSum,← sum_scale_right]
  unfold divisorSum
  apply sum_congr
  intro j _
  by_cases hd : 0 < j ∧ j ∣ n
  · rw [ite_eq_left hd,ite_eq_left hd]
    change ((if j.Coprime L then moebius j*((n/j:Nat):Int)*phi L else 0 : Int):Rat)*den⁻¹ =
      (if j.Coprime L then (phi L:Rat)/(L:Rat)*(moebius j:Rat)/(j:Rat) else 0)
    by_cases hc : j.Coprime L
    · rw [ite_eq_left hc,ite_eq_left hc]
      simp only [Ring.intCast_mul,Ring.intCast_natCast]
      have prod : (j:Rat)*((n/j:Nat):Rat)=(n:Rat) := by exact_mod_cast Nat.mul_div_cancel' hd.2
      have jnz : (j:Rat) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hd.1)
      have lnz : (L:Rat) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hL)
      have nnz : (n:Rat) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hn)
      have dnz : den ≠ 0 := by dsimp [den]; grind only
      have := Field.mul_inv_cancel dnz
      have := Field.mul_inv_cancel jnz
      have := Field.mul_inv_cancel lnz
      unfold den at *
      grind only
    · simp [hc]
  · simp [hd]

def coeff (A L j : Nat) : Rat :=
  (if A.Coprime L ∧ j ∣ A then (moebius j:Rat) else 0) -
  (if j.Coprime L then density L*(moebius j:Rat)/(j:Rat) else 0)

theorem centered {n L : Nat} (hn : 0 < n) (hL : 0 < L) (A : Nat) :
    (if A.Coprime (L*n) then (1:Rat) else 0) - density (L*n) =
      divisorSum n (fun j _ => coeff A L j) := by
  rw [density_rows hn hL]
  simp only [Nat.coprime_mul_iff_right]
  have masked (m : Nat) (f g : Nat → Nat → Rat) :
      divisorSum m f - divisorSum m g = divisorSum m (fun j k => f j k - g j k) := by
    unfold divisorSum
    rw [← sum_sub]
    apply sum_congr
    intro j _
    split <;> grind only
  have h : (if A.Coprime L ∧ A.Coprime n then (1:Rat) else 0) =
      divisorSum n (fun j _ => if A.Coprime L ∧ j ∣ A then (moebius j:Rat) else 0) := by
    by_cases ok : A.Coprime L
    · have h₁ (P : Prop) : (A.Coprime L ∧ P) ↔ P := and_iff_right ok
      simp only [h₁]
      exact (unit_mask (R := Rat) hn A)
    · simp [ok,divisorSum,sum_zero]
  rw [h,masked]
  rfl

def lattice (F : Nat → Rat) (K j : Nat) : Rat := sum (K/j) fun i => F (j*(i+1))

private theorem column (F : Nat → Rat) {j : Nat} (_hj : 0 < j) (K : Nat) :
    sum K (fun i => if j ∣ i+1 then F (i+1) else 0) = lattice F K j := by
  unfold lattice
  induction K with
  | zero => simp [sum]
  | succ k ih =>
    rw [sum,ih]
    by_cases h : j ∣ k+1
    · rw [ite_eq_left h,Nat.succ_div_of_dvd h,sum,← Nat.succ_div_of_dvd h,Nat.mul_div_cancel' h]
    · rw [ite_eq_right h,Nat.succ_div_of_not_dvd h]
      grind only

/-- F may be the samples of either smooth physical kernel. No sign or
differentiability hypothesis is needed for the exact lattice identity. -/
theorem smooth_lattice (F : Nat → Rat) (A K : Nat) {L : Nat} (hL : 0 < L) :
    sum K (fun i => F (i+1)*((if A.Coprime (L*(i+1)) then (1:Rat) else 0)-density (L*(i+1)))) =
    sum (K+1) (fun j => if 0 < j then coeff A L j*lattice F K j else 0) := by
  let f := fun i j => if 0 < j then coeff A L j*(if j ∣ i+1 then F (i+1) else 0) else 0
  calc
    _ = sum K (fun i => sum (K+1) (f i)) := by
      apply sum_congr
      intro i hi
      rw [centered (Nat.succ_pos i) hL,divisorSum,← sum_scale]
      rw [sum_extend (m := i+1+1) (f i) (by omega)]
      · apply sum_congr
        intro j _
        unfold f
        by_cases hp : 0 < j <;> by_cases hd : j ∣ i+1 <;> simp [hp,hd] <;> grind only
      · intro j lower _
        have h : ¬ j ∣ i+1 := fun d => by have := Nat.le_of_dvd (Nat.succ_pos i) d; omega
        simp [f,h]
    _ = sum (K+1) (fun j => sum K fun i => f i j) := sum_swap ..
    _ = _ := by
      apply sum_congr
      intro j _
      by_cases hj : 0 < j
      · simp only [f,hj,ite_true,sum_scale,column F hj]
      · simp [f,hj]

theorem forced_dilation {p : Nat} (hp : Prime p) (e k : Nat) :
    p ∣ e*k ↔ (p/(p.gcd e)) ∣ k := by
  by_cases h : p ∣ e
  · rw [Nat.gcd_eq_left h,Nat.div_self (by have := hp.1; omega)]
    exact ⟨fun _ => Nat.one_dvd _, fun _ => Nat.dvd_mul_right_of_dvd h k⟩
  · have cop : p.Coprime e := (hp.divisors (Nat.gcd_dvd_left p e)).resolve_right
        (fun eqn => h (eqn ▸ Nat.gcd_dvd_right p e))
    rw [show p.gcd e = 1 from cop,Nat.div_one]
    exact ⟨cop.dvd_of_dvd_mul_left, fun d => Nat.dvd_mul_left_of_dvd d e⟩

end AN5.Cofactor
