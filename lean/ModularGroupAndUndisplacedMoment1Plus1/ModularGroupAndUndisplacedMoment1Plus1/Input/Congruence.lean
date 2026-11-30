prelude
import ModularGroupAndUndisplacedMoment1Plus1.Input.Levels
import ModularGroupAndUndisplacedMoment1Plus1.Input.Fibers

namespace AH4
open Lean.Grind TrackQ TrackQ.Dirichlet
attribute [local instance] Semiring.natCast Ring.intCast
variable {R : Type} [CommRing R]

/-- The external mask in the single outer-level trace. -/
theorem true_level_open {r : Nat} (hr : 0 < r) (h : Int) (d : Nat) :
    (if (h.natAbs*d).Coprime r then (1 : R) else 0) =
      divisorSum r (fun ell _ => if ell ∣ h.natAbs*d then muR ell else 0) :=
  unit_mask hr _

theorem mode_divisor {ell d H : Nat} (he : 0 < ell) (hit : ell ∣ H*d) :
    ell / ell.gcd d ∣ H := by
  let e := ell.gcd d
  have ep : 0 < e := Nat.gcd_pos_of_pos_left _ he
  have co := Nat.coprime_div_gcd_div_gcd ep
  have ha : e*(ell/e) = ell := Nat.mul_div_cancel' (Nat.gcd_dvd_left ..)
  have hb : e*(d/e) = d := Nat.mul_div_cancel' (Nat.gcd_dvd_right ..)
  apply co.dvd_of_dvd_mul_right (m := H)
  apply (Nat.mul_dvd_mul_iff_left ep).mp
  rwa [ha, Nat.mul_left_comm, hb]

theorem in_both {ell r d : Nat} (he : 0 < ell) (h : Int)
    (hr : ell ∣ r) (hit : ell ∣ h.natAbs*d) :
    ell / ell.gcd d ∣ h.natAbs.gcd r := by
  apply Nat.dvd_gcd (mode_divisor he hit)
  exact Nat.dvd_trans (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left ..)) hr

theorem no_mode {ell d H : Nat} (he : 0 < ell) (cut : H < ell / ell.gcd d)
    (h : Int) (nonzero : h ≠ 0) (active : h.natAbs ≤ H) : ¬ ell ∣ h.natAbs*d := by
  intro hit
  have := Nat.le_of_dvd (Int.natAbs_pos.mpr nonzero) (mode_divisor he hit)
  omega

theorem support_bound {ell d g H : Nat} (h : Int) (nonzero : h ≠ 0)
    (hit : ell ∣ h.natAbs*d) (dg : d ≤ g) (dp : 0 < d) (active : h.natAbs ≤ H) :
    ell ≤ H*g := Nat.le_trans (Nat.le_of_dvd (Nat.mul_pos (Int.natAbs_pos.mpr nonzero) dp) hit)
      (Nat.mul_le_mul active dg)

/-- Every lifted target denominator divides t*m. True level times t*m is at most q. -/
theorem target_denominator_cut {ell d l m t : Nat} (dp : 0 < d)
    (lp : 0 < l) (fdiv : ell / ell.gcd d ∣ l) :
    ell ∣ d*l ∧ ell*(t*m) ≤ (t*d)*(l*m) := by
  let e := ell.gcd d
  have hd : e ∣ d := Nat.gcd_dvd_right ..
  have heq : e*(ell/e) = ell := Nat.mul_div_cancel' (Nat.gcd_dvd_left ..)
  have div := Nat.mul_dvd_mul hd fdiv
  rw [heq] at div
  have bound := Nat.mul_le_mul_right (t*m) (Nat.le_of_dvd (Nat.mul_pos dp lp) div)
  exact ⟨div,by simpa only [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using bound⟩

theorem prime_allocation {p c : Nat} (hp : Prime p) (divides : c ∣ p) :
    c = 1 ∨ (c = p ∧ p/c = 1) := by
  rcases hp.divisors divides with h | h
  · exact Or.inl h
  · exact Or.inr ⟨h,by rw [h,Nat.div_self (by have := hp.1; omega)]⟩

/-- Unnormalized unit fiber. The class and the frequency are signed. -/
def fiber {l m : Nat} (E : AdditivePhase (l*m) R) (u s : Int) :=
  sum (l*m) fun v => if v.Coprime (l*m) ∧ Cong m v u then E.e (v*s) else 0

theorem nonunit_class {l m : Nat} (E : AdditivePhase (l*m) R) {u : Int}
    (bad : ¬ UnitAt m u) (s : Int) : fiber E u s = 0 := by
  apply Eq.trans _ (sum_zero (l*m))
  apply sum_congr
  intro v _
  exact ite_eq_right (fun ⟨hv,hc⟩ => bad ((unitAt_congr hc).mp (AH1.unit_reduction hv)))

/-- The inverse character is constant on all unit lifts, also at reduced modulus one. -/
theorem inverse_phase_descends {l m : Nat} (E : AdditivePhase (l*m) R)
    {v u : Int} (hv : UnitAt (l*m) v) (hc : Cong m v u) (T : Int) :
    E.e ((l : Int)*T*inverse (l*m) v) =
      (E.restrict l m rfl).e (T*inverse m u) := by
  have uunit := (unitAt_congr hc).mp ((unitAt_product.mp hv).2)
  have hmul := (inverse_spec hv).reduce (Nat.dvd_mul_left m l)
  have hinv := inverse_unique uunit ((Cong.mul (q := m) hc.symm
    (show Cong m (inverse (l*m) v) (inverse (l*m) v) from rfl)).trans hmul)
  rw [Int.mul_assoc]
  exact (E.restrict l m rfl).periodic ((show Cong m T T from rfl).mul hinv)

private theorem divisible_lifts {l m j t : Nat} (E : AdditivePhase (l*m) R)
    (hjt : j*t = l) (u s : Int) (hu : UnitAt m u) :
    sum (t*m) (fun x => if Cong m (j*x : Nat) u then E.e ((j*x : Nat)*s) else 0) =
      if j.Coprime m ∧ (t : Int) ∣ s then
        (t : R)*(E.restrict l m rfl).e ((inverse m j*u)*(s/t)) else 0 := by
  have hm : 0 < m := Nat.pos_of_mul_pos_left E.positive
  by_cases hj : j.Coprime m
  · have eqclass (x : Nat) : Cong m (j*x : Nat) u ↔ Cong m x (inverse m j*u) := by
      simpa only [Int.natCast_mul] using solve_unit (x := (x : Int)) (c := u) (show UnitAt m j from hj)
    simp only [eqclass]
    rw [Nat.mul_comm t m, sum_class hm]
    let c := inverse m j*u
    have hsum := E.orthogonal (j*m) t (by rw [← hjt]; ac_rfl) s
    calc
      _ = sum t (fun x => E.e ((j*m : Nat)*(x : Int)*s) * E.e ((j : Int)*rep m c*s)) := by
        apply sum_congr
        intro x _
        rw [← E.add]
        congr 1
        simp only [Int.natCast_mul,Int.natCast_add,c]
        grind
      _ = _ := by
        rw [sum_scale_right,hsum]
        by_cases ht : (t : Int) ∣ s
        · rw [ite_eq_left ht,ite_eq_left (And.intro hj ht)]
          congr 1
          have hs := Int.mul_ediv_cancel' ht
          have hjti : (j : Int)*t = l := by exact_mod_cast hjt
          have eqn : (j : Int)*rep m c*s = l*((rep m c : Int)*(s/t)) := by grind only
          rw [eqn]
          exact (E.restrict l m rfl).periodic ((rep_cong hm c).mul (show Cong m (s/t) (s/t) from rfl))
        · rw [ite_eq_right ht,ite_eq_right (fun h => ht h.2)]
          grind
  · have empty (x : Nat) : ¬ Cong m (j*x : Nat) u := fun hx =>
      hj (unitAt_of_cong_mul (a := (j : Int)) (b := (x : Int)) hu (by simpa using hx))
    rw [ite_eq_right (fun h => hj h.1)]
    simp only [empty,ite_false,sum_zero]

/-- The normalized contribution of a divisor j is obtained by dividing by l*m.
Thus its surviving coefficient is mu(j)/(j*m), with the condition t=l/j divides s. -/
theorem fiber_divisors {l m : Nat} (E : AdditivePhase (l*m) R) (u s : Int) (hu : UnitAt m u) :
    fiber E u s = divisorSum l (fun j t =>
      if j.Coprime m ∧ (t : Int) ∣ s then
        muR j * ((t : R)*(E.restrict l m rfl).e ((inverse m j*u)*(s/t))) else 0) := by
  have hl : 0 < l := Nat.pos_of_mul_pos_right E.positive
  have first : fiber E u s = sum (l*m) (fun v => if v.Coprime l then
      (if Cong m v u then E.e (v*s) else 0) else 0) := by
    apply sum_congr
    intro v _
    by_cases hc : Cong m v u
    · have hv : v.Coprime m := (unitAt_congr hc).mpr hu
      have eqv : v.Coprime (l*m) ↔ v.Coprime l :=
        ⟨fun h => (Nat.coprime_mul_iff_right.mp h).1,
          fun h => Nat.coprime_mul_iff_right.mpr ⟨h,hv⟩⟩
      by_cases h : v.Coprime l <;> grind only
    · simp [hc]
  rw [first,sieve_lifts hl]
  apply divisor_congr hl
  intro j t _ _ hjt
  rw [divisible_lifts E hjt u s hu]
  split <;> grind

/-- A CRT split can be certified by b dividing a power of m. -/
structure PrimeSplit (l m a b : Nat) : Prop where
  product : a*b = l
  away : a.Coprime m
  shared : ∃ n, b ∣ m^n

theorem prime_split_exists {l : Nat} (hl : 0 < l) (m : Nat) :
    ∃ a b, PrimeSplit l m a b := by
  apply prime_induction (P := fun n => ∃ a b, PrimeSplit n m a b) _ _ hl
  · exact ⟨1,1,by constructor <;> simp⟩
  · intro p n hp _ ⟨a,b,sp⟩
    obtain ⟨k,hk⟩ := sp.shared
    by_cases hit : p ∣ m
    · refine ⟨a,b*p,⟨by rw [← sp.product]; ac_rfl,sp.away,k+1,?_⟩⟩
      simpa only [Nat.pow_succ] using Nat.mul_dvd_mul hk hit
    · have co : p.Coprime m := (hp.divisors (Nat.gcd_dvd_left p m)).resolve_right
          (fun he => hit (he ▸ Nat.gcd_dvd_right p m))
      exact ⟨p*a,b,⟨by rw [Nat.mul_assoc,sp.product],co.mul_left sp.away,k,hk⟩⟩

private theorem coprime_shared {l m a b j : Nat} (sp : PrimeSplit l m a b)
    (hc : j.Coprime m) : j.Coprime b := by
  obtain ⟨n,hn⟩ := sp.shared
  exact (hc.pow_right n).coprime_dvd_right hn

private theorem ram_sum {a : Nat} (ha : 0 < a) (k : Int) :
    (ramInt a k : R) = divisorSum a (fun j t =>
      if (t : Int) ∣ k then muR j * (t : R) else 0) := by
  rw [ramInt,divisor_flip ha,divisorSum,cast_sum]
  apply sum_congr
  intro j _
  change ((if 0 < j ∧ j ∣ a then
      (if ((a/j : Nat) : Int) ∣ k then ((a/j : Nat) : Int)*moebius j else 0) else 0 : Int) : R) = _
  generalize a/j = t
  have castNat : Int.cast (R := R) (t : Int) = (t : R) := Ring.intCast_natCast t
  have castMul := Ring.intCast_mul (α := R) (t : Int) (moebius j)
  by_cases hd : 0 < j ∧ j ∣ a <;> by_cases hk : (t : Int) ∣ k <;>
    simp only [hd,hk,ite_true,ite_false,muR,Ring.intCast_zero] <;> grind only

/-- Shared-prime lifts enforce b | s. The coprime part contributes c_a(s/b).
Since a and b are coprime this Ramanujan sum also equals c_a(s). -/
theorem fiber_crt {l m a b : Nat} (E : AdditivePhase (l*m) R) (sp : PrimeSplit l m a b)
    (u s : Int) (hu : UnitAt m u) :
    fiber E u s = if (b : Int) ∣ s then
      (b : R)*(ramInt a (s/b) : R)*(E.restrict l m rfl).e ((inverse m a*u)*(s/b)) else 0 := by
  have hl := Nat.pos_of_mul_pos_right E.positive
  have hab := sp.product
  have ha : 0 < a := Nat.pos_of_mul_pos_right (hab ▸ hl : 0 < a*b)
  have hb : 0 < b := Nat.pos_of_mul_pos_left (hab ▸ hl : 0 < a*b)
  rw [fiber_divisors E u s hu]
  conv => lhs; arg 1; rw [← hab]
  rw [divisor_product ha hb (coprime_shared sp sp.away)]
  let Em := E.restrict l m rfl
  let term := fun (j t : Nat) => if ((t*b : Nat) : Int) ∣ s then
    muR j * (((t*b : Nat) : R)*Em.e ((inverse m j*u)*(s/(t*b : Nat)))) else 0
  apply Eq.trans (b := divisorSum a term)
  ·
    apply divisor_congr ha
    intro j t _ _ hjt
    have hj := sp.away.coprime_dvd_left (hjt ▸ Nat.dvd_mul_right .. : j ∣ a)
    apply Eq.trans _ (divisor_pick hb (Nat.one_dvd b) (fun _ _ => term j t))
    apply divisor_congr hb
    intro v w _ _ hvw
    by_cases hv : v = 1
    · subst v
      simp only [Nat.one_mul] at hvw
      subst w
      simp [term,Em]
      grind only
    · have bad : ¬ (j*v).Coprime m := by
        intro co
        have h := coprime_shared sp (Nat.coprime_mul_iff_left.mp co).2
        have hdiv : v ∣ b := hvw ▸ Nat.dvd_mul_right ..
        exact hv ((Nat.gcd_eq_left hdiv).symm.trans h)
      simp [bad,hv]
  by_cases hs : (b : Int) ∣ s
  · rw [ite_eq_left hs,ram_sum ha]
    let c := Em.e ((inverse m a*u)*(s/b))
    have ext : (b : R)*divisorSum a (fun j t => if (t : Int) ∣ s/b then muR j*(t:R) else 0)*c =
        divisorSum a (fun j t => (b:R)*(if (t : Int) ∣ s/b then muR j*(t:R) else 0)*c) := by
      unfold divisorSum
      rw [← sum_scale,← sum_scale_right]
      apply sum_congr
      intro _ _
      split <;> grind
    change _ = _*_*c
    rw [ext]
    apply divisor_congr ha
    intro j t _ ht hjt
    have hs' := Int.mul_ediv_cancel' hs
    have hbi : (0 : Int) < b := by omega
    have cancel : ((t*b : Nat) : Int) ∣ s ↔ (t : Int) ∣ s/b := by
      rw [Int.natCast_mul,Int.mul_comm (t : Int),← hs',Int.mul_dvd_mul_iff_left (by omega : (b:Int) ≠ 0)]
      simp [Int.mul_ediv_cancel_left _ (by omega : (b:Int) ≠ 0)]
    unfold term
    by_cases h : (t : Int) ∣ s/b
    · rw [ite_eq_left (cancel.mpr h),ite_eq_left h]
      have hts := Int.mul_ediv_cancel' (cancel.mpr h)
      have hjti : (j : Int)*t = a := by exact_mod_cast hjt
      let k := s/(t*b : Nat)
      have heq : (t : Int)*k = s/b := by
        dsimp [k]
        simp only [Int.natCast_mul] at hts ⊢
        apply Int.eq_of_mul_eq_mul_left (by omega : (b:Int) ≠ 0)
        grind only
      have huj := sp.away.coprime_dvd_left (hjt ▸ Nat.dvd_mul_right .. : j ∣ a)
      have phase : Em.e ((inverse m j*u)*k) = c := by
        apply Em.periodic
        apply (cong_cancel_unit (show UnitAt m (a : Int) from sp.away)).mp
        have left := (inverse_spec (show UnitAt m (j:Int) from huj)).mul
          (show Cong m ((t:Int)*u*k) ((t:Int)*u*k) from rfl)
        have right := (inverse_spec (show UnitAt m (a:Int) from sp.away)).mul
          (show Cong m (u*(s/b)) (u*(s/b)) from rfl)
        have hleft : (a:Int)*((inverse m j*u)*k) = (j*inverse m j)*(t*u*k) := by grind only
        have hmid : (1:Int)*(t*u*k) = 1*(u*(s/b)) := by grind only
        have hright : (a:Int)*((inverse m a*u)*(s/b)) = (a*inverse m a)*(u*(s/b)) := by grind only
        rw [hleft,hright]
        exact left.trans (hmid ▸ right.symm)
      change _ * (_ * Em.e ((inverse m j*u)*k)) = _
      rw [phase,Semiring.natCast_mul]
      grind
    · rw [ite_eq_right (fun hh => h (cancel.mp hh)),ite_eq_right h]
      grind
  · rw [ite_eq_right hs]
    unfold divisorSum
    apply Eq.trans _ (sum_zero (a+1))
    apply sum_congr
    intro j _
    split
    · apply ite_eq_right
      intro h
      exact hs (Int.dvd_trans (by simp : (b:Int) ∣ ((a/j*b : Nat) : Int)) h)
    · rfl

/-- Scaling the frequency by a unit leaves the Ramanujan sum unchanged. -/
theorem ram_unit_scale {a b : Nat} (ha : 0 < a) (unit : a.Coprime b) (k : Int) :
    ramInt a (b*k) = ramInt a k := by
  apply divisor_congr ha
  intro t j _ _ htj
  have co := unit.coprime_dvd_left (htj ▸ Nat.dvd_mul_right .. : t ∣ a)
  have iffD : (t : Int) ∣ (b:Int)*k ↔ (t:Int) ∣ k := by
    simp only [← Int.natAbs_dvd_natAbs,Int.natAbs_mul,Int.natAbs_natCast]
    exact ⟨co.dvd_of_dvd_mul_left,fun h => Nat.dvd_mul_left_of_dvd h b⟩
  simp only [iffD]

theorem fiber_crt_ramanujan {l m a b : Nat} (E : AdditivePhase (l*m) R)
    (sp : PrimeSplit l m a b) (u s : Int) (hu : UnitAt m u) :
    fiber E u s = if (b : Int) ∣ s then
      (b : R)*(ramInt a s : R)*(E.restrict l m rfl).e ((inverse m a*u)*(s/b)) else 0 := by
  rw [fiber_crt E sp u s hu]
  by_cases ds : (b : Int) ∣ s
  · have hl := Nat.pos_of_mul_pos_right E.positive
    have ha := Nat.pos_of_mul_pos_right (sp.product ▸ hl : 0 < a*b)
    have eqn := ram_unit_scale ha (coprime_shared sp sp.away) (s/b)
    rw [Int.mul_ediv_cancel' ds] at eqn
    rw [eqn]
  · rw [ite_eq_right ds,ite_eq_right ds]

/-- The Kloosterman sum itself, decomposed on reduced-residue fibers. -/
theorem kloosterman_fibers {l m : Nat} (E : AdditivePhase (l*m) R) (s T : Int) :
    kloosterman E s (l*T) = sum m (fun u =>
      fiber E (u : Int) s * (E.restrict l m rfl).e (T*inverse m u)) := by
  have hm := Nat.pos_of_mul_pos_left E.positive
  have distribute (u : Nat) : fiber E u s * (E.restrict l m rfl).e (T*inverse m u) =
      sum (l*m) (fun v => (if v.Coprime (l*m) ∧ Cong m v u then E.e (v*s) else 0) *
                            (E.restrict l m rfl).e (T*inverse m u)) := (sum_scale_right ..).symm
  rw [sum_congr (fun u _ => distribute u),sum_swap]
  apply sum_congr
  intro v _
  by_cases hv : v.Coprime (l*m)
  · rw [ite_eq_left hv]
    let a := rep m (v : Int)
    have ha : a < m := rep_lt hm _
    have single := sum_pick ha (fun _ => E.e (s*v+(l:Int)*T*inverse (l*m) v))
    apply Eq.trans single.symm
    apply sum_congr
    intro u hu
    by_cases hc : Cong m (v : Int) u
    · have eqn : a = u := (cong_rep_eq hc).trans (rep_small hu)
      rw [ite_eq_left eqn.symm,ite_eq_left ⟨hv,hc⟩,E.add,
        inverse_phase_descends E (show UnitAt (l*m) v from hv) hc T,Int.mul_comm s]
    · have ne : u ≠ a := fun eq => hc (eq ▸ (rep_cong hm _).symm)
      rw [ite_eq_right ne,ite_eq_right (fun h => hc h.2)]
      grind
  · rw [ite_eq_right hv]
    apply Eq.trans (sum_zero m).symm
    apply sum_congr
    intro u _
    rw [ite_eq_right (fun h => hv h.1)]
    grind

/-- The full s1-period selects j | db and db = v (mod m) for a unit fiber,
including the zero-frequency subtraction used by the analytic estimate. -/
theorem collapsed_selector {j m : Nat} (E : AdditivePhase (j*m) R)
    (hj : j.Coprime m) (db v : Int) :
    sum (j*m) (fun s => E.e (s*((j : Int)*inverse m j*v-db))) =
      (if (j : Int) ∣ db ∧ Cong m db v then ((j*m : Nat) : R) else 0) := by
  rw [E.full]
  have hphase := (inverse_spec (show UnitAt m j from hj)).mul (show Cong m v v from rfl)
  rw [Int.one_mul] at hphase
  have test : ((j*m : Nat) : Int) ∣ (j:Int)*inverse m j*v-db ↔
      (j:Int) ∣ db ∧ Cong m db v := by
    rw [← cong_iff]
    constructor
    · intro h
      have h₁ := cong_iff.mp (h.reduce (Nat.dvd_mul_right j m))
      have h₂ := h.reduce (Nat.dvd_mul_left m j)
      obtain ⟨k,hk⟩ := h₁
      exact ⟨⟨inverse m j*v-k,by grind only⟩,h₂.symm.trans hphase⟩
    · intro ⟨⟨k,hk⟩,h⟩
      apply Cong.crt hj _ (hphase.trans h.symm)
      apply cong_iff.mpr
      exact ⟨inverse m j*v-k,by grind only⟩
  by_cases h : (j:Int) ∣ db ∧ Cong m db v
  · rw [ite_eq_left h,ite_eq_left (test.mpr h)]
  · rw [ite_eq_right h,ite_eq_right (fun hh => h (test.mp hh))]

end AH4
