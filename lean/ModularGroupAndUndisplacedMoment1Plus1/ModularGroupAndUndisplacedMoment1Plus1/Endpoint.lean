prelude
import ModularGroupAndUndisplacedMoment1Plus1.Mean
import ModularGroupAndUndisplacedMoment1Plus1.Input.Fibers

namespace AI2
open Lean.Grind TrackQ TrackQ.Dirichlet
attribute [local instance] Semiring.natCast Ring.intCast
variable {R : Type} [Field R] [IsCharP R 0]

omit [IsCharP R 0] in
private theorem unit_push {l m : Nat} (hl : 0 < l) (hm : 0 < m) (F : Nat → R) :
    (sum (l*m) fun v => if v.Coprime (l*m) then F (rep m v) else 0)*(phi m : R) =
    (phi (l*m) : R)*sum m (fun a => if a.Coprime m then F a else 0) := by
  have sections : (sum (l*m) fun v => if v.Coprime (l*m) then F (rep m v) else 0) =
      sum m (fun a => (AH1.fiber l m a : R)*F a) := by
    calc
      _ = sum (l*m) (fun v => sum m fun a =>
        if v.Coprime (l*m) ∧ Cong m v a then F a else 0) := by
          apply sum_congr
          intro v _
          by_cases co : v.Coprime (l*m)
          · rw [ite_eq_left co]
            symm
            apply Eq.trans _ (sum_pick (rep_lt hm (v:Int)) F)
            apply sum_congr
            intro a ha
            have hh : Cong m (v:Int) a ↔ a = rep m v :=
              ⟨fun h => (cong_small ha (rep_lt hm _)).mp (h.symm.trans (rep_cong hm _).symm),
               fun h => h ▸ (rep_cong hm _).symm⟩
            grind only
          · simp [co]
      _ = _ := by
        rw [sum_swap]
        apply sum_congr
        intro a _
        unfold AH1.fiber
        rw [cast_sum,← sum_scale_right]
        apply sum_congr
        intro v _
        split <;> simp [Ring.intCast_zero,Ring.intCast_one] <;> grind only
  rw [sections,← sum_scale_right,← sum_scale]
  apply sum_congr
  intro a _
  by_cases co : a.Coprime m
  · rw [ite_eq_left co]
    have e := congrArg (Int.cast (R := R)) (AH1.fiber_times_phi hl hm (show UnitAt m a from co))
    rw [Ring.intCast_mul] at e
    grind only
  · have eqn : AH1.fiber l m (a:Int) = 0 := by
      apply Eq.trans _ (sum_zero (l*m))
      apply sum_congr
      intro v _
      exact ite_eq_right (fun ⟨good,congr⟩ => co ((unitAt_congr congr).mp (AH1.unit_reduction good)))
    rw [eqn,Ring.intCast_zero,ite_eq_right co]
    grind only

private theorem phi_ne {m : Nat} (hm : 0 < m) : (phi m : R) ≠ 0 := by
  intro z
  have cast := (IsCharP.intCast_eq_zero_iff (α := R) 0 (phi m)).mp z
  have := phi_pos hm
  have nz : phi m = 0 := by simpa using cast
  omega

/-- The normalized Fourier coefficient of the unit indicator at an unreduced
frequency is mu(q)/phi(q), including the zero frequency q=1. -/
theorem unit_fourier_weight {t : Nat} (E : AdditivePhase t R) (v : Nat) :
    fourier E (fun y => if UnitAt t y then 1 else 0) v =
      (phi t : R)*principalWeight (t/v.gcd t) := by
  let l := v.gcd t
  let m := t/l
  let k := v/l
  have hl : 0 < l := Nat.gcd_pos_of_pos_right _ E.positive
  have fm : l*m = t := Nat.mul_div_cancel' (Nat.gcd_dvd_right ..)
  have fk : l*k = v := Nat.mul_div_cancel' (Nat.gcd_dvd_left ..)
  have hm : 0 < m := Nat.pos_of_mul_pos_left (fm ▸ E.positive : 0 < l*m)
  have co : k.Coprime m := Nat.gcd_div_gcd_div_gcd_of_pos_right E.positive
  let D := E.restrict l m fm
  let F := fun a : Nat => D.e ((a:Int)*k)
  have rewriteSum : fourier E (fun y => if UnitAt t y then 1 else 0) v =
      sum (l*m) (fun a => if a.Coprime (l*m) then F (rep m a) else 0) := by
    unfold fourier
    conv => lhs; arg 1; rw [← fm]
    apply sum_congr
    intro a _
    dsimp only
    by_cases good : a.Coprime t
    · have unit : UnitAt t (a:Int) := good
      rw [ite_eq_left unit,Semiring.one_mul,ite_eq_left (fm ▸ good)]
      have phase := D.periodic ((rep_cong hm (a:Int)).mul (show Cong m (k:Int) k from rfl))
      change E.e ((a:Int)*v) = D.e ((rep m a : Int)*k)
      rw [phase]
      apply congrArg E.e
      have eqn : (l:Int)*k = v := by exact_mod_cast fk
      grind only
    · have off : ¬ UnitAt t (a:Int) := good
      rw [ite_eq_right off,Semiring.zero_mul,ite_eq_right (fm ▸ good)]
  have ram : (sum m fun a => if a.Coprime m then F a else 0) = (moebius m : R) := by
    change ramanujan D k = _
    rw [kluyver_integer]
    have same := AH4.ram_unit_scale hm co.symm 1
    simp only [Int.mul_one] at same
    have both : ramInt m 1 = ramInt m (-1) := by
      apply divisor_congr hm
      intro j b _ _ _
      simp [Int.dvd_neg]
    rw [same,both,ram_at_neg_one hm]
  have lift := unit_push hl hm F
  rw [← rewriteSum,ram,fm] at lift
  have unit := phi_ne (R := R) hm
  have cancel : principalWeight (R := R) m*(phi m : R) = (moebius m:R) := Field.div_mul_cancel unit
  change _ = (phi t:R)*principalWeight m
  have inv := Field.mul_inv_cancel unit
  grind only

omit [IsCharP R 0] in
private theorem cast_phase {q q' : Nat} (h : q = q') (E : AdditivePhase q R) :
    (h ▸ E : AdditivePhase q' R).e = E.e := by cases h; rfl
/-- Every lift is retained, including t>1. The right scalar is the normalized
unit indicator, so there is no decreasing factor from its small period. -/
theorem tiny_endpoint {t : Nat} (E : AdditivePhase t R) (N : Int) :
    (phi t:R)*rightTransform t 1 principalWeight N =
    (t:R)*(if UnitAt t N then 1 else 0) := by
  let E₁ : AdditivePhase (t*1) R := (Nat.mul_one t).symm ▸ E
  have principal := AH4.principal_ramanujan (m := 1) (t := t)
    E₁ (principalWeight (R := R)) N
  have rhs : rightTransform t 1 principalWeight N =
      sum t (fun v => principalWeight (t/v.gcd t)*E.e (v*N)) := by
    simpa [rightTransform,E₁,cast_phase] using principal.symm
  let F := fun y : Int => if UnitAt t y then (1:R) else 0
  have inv := fourier_recover E F (fun h => by
    dsimp only [F]; have eqn := unitAt_congr h; grind only) (-N)
  have negUnit : UnitAt t (-N) ↔ UnitAt t N := by simp [UnitAt,Int.gcd]
  rw [rhs,← sum_scale]
  apply Eq.trans _ (inv.trans (by simp only [F,negUnit]))
  apply sum_congr
  intro v _
  have weight := unit_fourier_weight E v
  change _ = E.e (-(v:Int)*(-N))*fourier E (fun y => if UnitAt t y then 1 else 0) v
  rw [weight,Int.neg_mul_neg]
  grind only

omit [IsCharP R 0] in
theorem coprime_endpoints {m t : Nat} (hm : 0 < m) (ht : 0 < t) (co : t.Coprime m) (N : Int) :
    rightTransform t m (principalWeight (R := R)) N =
      (principalWeight m * (ramInt m N:R)) * rightTransform t 1 principalWeight N := by
  let factor : R := principalWeight m * (ramInt m N:R)
  have distribute : factor * rightTransform t 1 principalWeight N =
      divisorSum t (fun _ b => factor*(principalWeight b * (ramInt b N:R))) := by
    unfold rightTransform divisorSum
    rw [← sum_scale]
    apply sum_congr
    intro j _
    split <;> (try simp) <;> grind only
  change _ = factor * _
  rw [distribute]
  apply divisor_congr ht
  intro w b _ hb wb
  have wc := co.coprime_dvd_left (wb ▸ Nat.dvd_mul_right .. : w ∣ t)
  have bc := co.coprime_dvd_left (wb ▸ Nat.dvd_mul_left .. : b ∣ t)
  rw [ite_eq_left wc,ramInt_mul hb hm bc]
  unfold factor principalWeight
  rw [phi_mul hb hm bc, moebius_multiplicative hb hm bc]
  simp only [Ring.intCast_mul,Field.div_eq_mul_inv,Field.inv_mul]
  grind only

def deviation (t m : Nat) (N db k : Int) : R :=
  rightTransform t m principalWeight (N-t*db*k) -
  rightTransform t m principalWeight N * ((ramInt m (-k):R) / (phi m:R))

omit [IsCharP R 0] in
theorem centered_contraction {t m : Nat} (E : AdditivePhase (t*m) R) (N db k : Int) :
    sum (t*m) (fun v => if v.Coprime m then
      principalWeight ((t/v.gcd t)*m) * E.e (v*N) *
        ((E.restrict t m rfl).e (v*(-db*k)) - (ramInt m (-k):R)/(phi m:R)) else 0) =
      deviation (R := R) t m N db k := by
  unfold deviation rightTransform
  rw [← shifted_principal E,← AH4.principal_ramanujan E,← sum_scale_right,← sum_sub]
  apply sum_congr
  intro v _
  by_cases unit : v.Coprime m <;> grind only

theorem no_deviation_at_one {t : Nat} (E : AdditivePhase t R) (N db k : Int) :
    deviation (R := R) t 1 N db k = 0 := by
  have phase : Cong t (N-t*db*k) N := cong_iff.mpr ⟨-db*k,by grind only⟩
  have a := tiny_endpoint E (N-t*db*k)
  have b := tiny_endpoint E N
  have iffUnit := unitAt_congr phase
  have inv := Field.mul_inv_cancel (phi_ne (R := R) E.positive)
  unfold deviation
  rw [ramInt_one,phi_one,Ring.intCast_one,Field.div_eq_mul_inv,Field.inv_one]
  by_cases co : UnitAt t N <;> grind only

theorem finite_obstructions :
    rightTransform 1 2 (principalWeight (R := Rat)) 572 = -1 ∧
    ramInt 2 2 = 1 ∧
    rightTransform 1 3 (principalWeight (R := Rat)) (20806-10403) -
      rightTransform 1 3 principalWeight 20806 * (ramInt 3 1:Rat)/(phi 3:Rat) = 3/4 ∧
    rightTransform 3 1 (principalWeight (R := Rat)) 4 = 3/2 ∧
    rightTransform 3 1 (principalWeight (R := Rat)) 6 = 0 := by decide +kernel

end AI2
