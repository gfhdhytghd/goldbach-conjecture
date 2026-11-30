prelude
import ModularGroupAndUndisplacedMoment1Plus1.Poisson

namespace AI2
open Lean.Grind TrackQ TrackQ.Dirichlet
attribute [local instance] Semiring.natCast Ring.intCast

/-- Count the solutions db*a = h on the units. Clearing the unit a from
db = h/a gives this same congruence, including for m=1. -/
theorem numerator_count {m : Nat} (hm : 0 < m) {h : Int} (hu : UnitAt m h) (db : Int) :
    sum m (fun a => if a.Coprime m ∧ Cong m (db*a) h then (1:Int) else 0) =
      if UnitAt m db then 1 else 0 := by
  by_cases good : UnitAt m db
  · rw [ite_eq_left good]
    let y := inverse m db * h
    let a₀ := rep m y
    have hy : Cong m (db*(a₀:Int)) h := (solve_unit good).mpr (rep_cong hm y)
    have ha₀ : a₀.Coprime m := (unitAt_mul.mp ((unitAt_congr hy).mpr hu)).2
    apply Eq.trans _ ((sum_single m a₀ (1:Int)).trans (ite_eq_left (rep_lt hm y)))
    apply sum_congr
    intro a ha
    have iffHit : a.Coprime m ∧ Cong m (db*a) h ↔ a = a₀ := by
      constructor
      · intro ⟨_,eqn⟩
        exact (cong_small ha (rep_lt hm y)).mp ((cong_cancel_unit good).mp (eqn.trans hy.symm))
      · rintro rfl
        exact ⟨ha₀,hy⟩
    simp only [iffHit]
  · rw [ite_eq_right good]
    apply Eq.trans _ (sum_zero m)
    apply sum_congr
    intro a _
    exact ite_eq_right (fun h' => good (unitAt_of_cong_mul hu h'.2))

/-- Delete from n all prime powers supported on base. The PrimeSplit
certificate exists at every positive n, even when base shares prime powers. -/
theorem away_divisors {n base a b : Nat} (hn : 0 < n) (sp : AH4.PrimeSplit n base a b)
    {R : Type} [CommRing R] (weight : Nat → R) :
    divisorSum n (fun j _ => if j.Coprime base then weight j else 0) =
    divisorSum a (fun j _ => weight j) := by
  obtain ⟨k,hk⟩ := sp.shared
  have prod := sp.product
  have ha : 0 < a := Nat.pos_of_mul_pos_right (prod ▸ hn : 0 < a*b)
  have an : a ∣ n := prod ▸ Nat.dvd_mul_right ..
  have mask (j : Nat) : j ∣ n ∧ j.Coprime base ↔ j ∣ a := by
    refine ⟨fun ⟨dj,co⟩ => ?_,fun dj => ⟨Nat.dvd_trans dj an,sp.away.coprime_dvd_left dj⟩⟩
    exact ((co.pow_right k).coprime_dvd_right hk).dvd_of_dvd_mul_right (prod ▸ dj)
  unfold divisorSum
  rw [sum_extend (m := a+1) _ (by have := Nat.le_of_dvd hn an; omega)]
  · apply sum_congr
    intro j _
    have := mask j
    by_cases pos : 0 < j <;> by_cases dj : j ∣ n <;>
      by_cases co : j.Coprime base <;> grind only
  · intro j lower _
    have nj : ¬ j ∣ a := fun hd => by have := Nat.le_of_dvd ha hd; omega
    have := mask j
    split <;> (try split) <;> grind only

theorem phi_divisors {a : Nat} (ha : 0 < a) :
    divisorSum a (fun j t => moebius j*(t:Int)) = phi a := by
  rw [phi_eq_ramInt ha,ramInt,divisor_flip ha]
  apply divisor_congr ha
  intro j t _ _ _
  simp [Int.mul_comm]

/-- The actual j_n sum, cleared by j_f*m*a, where a is the part of n₀
coprime to f*m. 'hit' is the unit congruence (or an integer selector).
The density subtraction is outside the j_f divisibility guard. -/
theorem closed_selector {n base a b : Nat} (hn : 0 < n) (sp : AH4.PrimeSplit n base a b)
    {jf : Nat} (hj : 0 < jf) (m db : Nat) (hit : Int) :
    divisorSum n (fun j _ => if j.Coprime base then
      moebius j * ((if jf*j ∣ db then (jf*m*a:Int)*hit else 0) - (a/j:Nat)) else 0) =
    (if jf ∣ db ∧ a.Coprime (db/jf) then (jf*m*a:Int)*hit else 0) - phi a := by
  rw [away_divisors hn sp]
  have ha := Nat.pos_of_mul_pos_right (sp.product ▸ hn : 0 < a*b)
  let main := fun j => if j ∣ db/jf then moebius j else 0
  let scale : Int := jf*m*a*hit
  let sig : Int := if jf ∣ db then scale else 0
  have split : divisorSum a (fun j _ => moebius j *
        ((if jf*j ∣ db then (jf*m*a:Int)*hit else 0) - (a/j:Nat))) =
      sig*divisorSum a (fun j _ => main j) - divisorSum a (fun j t => moebius j*t) := by
    unfold divisorSum
    rw [← sum_scale,← sum_sub]
    apply sum_congr
    intro j _
    have ic : jf*j ∣ db ↔ jf ∣ db ∧ j ∣ db/jf := by
      constructor
      · rintro ⟨v,hv⟩
        have eqn : db = jf*(j*v) := by rw [hv,Nat.mul_assoc]
        exact ⟨⟨_,eqn⟩,⟨v,by rw [eqn,Nat.mul_div_cancel_left _ hj]⟩⟩
      · rintro ⟨dj,⟨v,hv⟩⟩
        exact ⟨v,by rw [Nat.mul_assoc,← hv,Nat.mul_div_cancel' dj]⟩
    unfold main sig scale
    by_cases dj : jf ∣ db <;> by_cases dn : j ∣ db/jf <;>
      by_cases ok : 0 < j ∧ j ∣ a <;> simp [ic,dj,dn,ok] <;> grind only
  rw [split,phi_divisors ha]
  have mask := unit_mask (R := Int) ha (db/jf)
  change (if (db/jf).Coprime a then (1:Int) else 0) = divisorSum a (fun j _ => main j) at mask
  rw [← mask]
  unfold sig scale
  have symmCo : (db/jf).Coprime a ↔ a.Coprime (db/jf) := Nat.coprime_comm
  by_cases dj : jf ∣ db <;> by_cases co : a.Coprime (db/jf) <;> grind only

def levelTail (n L : Nat) : Int := divisorSum n fun j _ => if L ≤ j then moebius j else 0
def levelPrefix (n L : Nat) : Int := divisorSum n fun j _ => if j < L then moebius j else 0

theorem level_complement {n : Nat} (hn : 1 < n) (L : Nat) :
    levelTail n L = -levelPrefix n L := by
  have total := moebius_mul_one (show 0 < n by omega)
  have off : n ≠ 1 := by omega
  simp only [conv,unitSeq,off,ite_false,Int.mul_one] at total
  have split : levelTail n L + levelPrefix n L = divisorSum n (fun j _ => moebius j) := by
    unfold levelTail levelPrefix divisorSum
    rw [← sum_add]
    apply sum_congr
    intro j _
    by_cases ok : 0 < j ∧ j ∣ n <;> by_cases lo : j < L <;> grind only
  omega

/-- The right principal weight can be any function of the reduced denominator.
Specialize to mu/phi and shift by the actual physical product t*db*k. -/
theorem shifted_principal {R : Type} [CommRing R] {t m : Nat} (E : AdditivePhase (t*m) R)
    (weight : Nat → R) (N db k : Int) :
    sum (t*m) (fun v => if v.Coprime m then
      weight ((t / v.gcd t)*m) * E.e (v*N) * (E.restrict t m rfl).e (v*(-db*k))
      else 0) =
    divisorSum t (fun w b => if w.Coprime m then
      weight (b*m) * (ramInt (b*m) (N-t*db*k) : R) else 0) := by
  rw [← AH4.principal_ramanujan E]
  apply sum_congr
  intro v _
  by_cases co : v.Coprime m
  · simp only [AdditivePhase.restrict]
    rw [Semiring.mul_assoc,← E.add]
    congr 2
    grind only
  · simp [co]

theorem tiny_denominator {t w : Nat} (hw : w ∣ t) :
    (t/w)*1 ∣ t ∧ (t/w)*1 ≤ t := by
  simp only [Nat.mul_one]
  exact ⟨⟨w,(Nat.div_mul_cancel hw).symm⟩,Nat.div_le_self ..⟩

end AI2
