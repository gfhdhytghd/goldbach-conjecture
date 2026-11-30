prelude
import ModularGroupAndUndisplacedMoment1Plus1.Selectors

namespace AI2
open Lean.Grind TrackQ TrackQ.Dirichlet
attribute [local instance] Semiring.natCast Ring.intCast

private theorem periodic_units (m t : Nat) :
    sum (t*m) (fun v => if v.Coprime m then (1:Int) else 0) = t*phi m := by
  rw [Nat.mul_comm t m,sum_blocks,← sum_const t (phi m)]
  apply sum_congr
  intro x _
  unfold phi
  apply sum_congr
  intro y _
  have eqn : (m*x+y).Coprime m ↔ y.Coprime m := by
    simp [Nat.Coprime,Nat.add_comm (m*x) y]
  simp only [eqn]

theorem flat_density {l : Nat} (hl : 0 < l) (m : Nat) :
    divisorSum l (fun j t => if j.Coprime m then moebius j*t*phi m else 0) = phi (l*m) := by
  have id : phi (l*m) = sum (l*m) (fun v => if v.Coprime l then
    (if v.Coprime m then (1:Int) else 0) else 0) := by
    unfold phi
    apply sum_congr
    intro v _
    simp only [Nat.coprime_mul_iff_right]
    split <;> (try split) <;> (try split) <;> grind only
  rw [id,sieve_lifts hl]
  apply divisor_congr hl
  intro j t _ _ _
  by_cases unit : j.Coprime m
  · rw [ite_eq_left unit]
    have iffUnit (x : Nat) : (j*x).Coprime m ↔ x.Coprime m :=
      ⟨fun h => (Nat.coprime_mul_iff_left.mp h).2, fun h => unit.mul_left h⟩
    simp only [iffUnit,periodic_units]
    change moebius j*t*phi m = moebius j*(t*phi m)
    grind only
  · simp only [Nat.coprime_mul_iff_left,unit,false_and,ite_false,sum_zero,Int.mul_zero]

/-- Full sum over j, after averaging the unit numerator and clearing r*phi(m).
The raw entries retain both the exact divisibility and the flat subtraction. -/
theorem mean_all_divisors {l : Nat} (hl : 0 < l) (m db : Nat) :
    divisorSum l (fun j t => if j.Coprime m then moebius j *
        ((if j ∣ db ∧ db.Coprime m then (l*m:Int) else 0) - (t:Int)*phi m) else 0) =
      (if db.Coprime (l*m) then (l*m:Int) else 0) - phi (l*m) := by
  have split : divisorSum l (fun j t => if j.Coprime m then moebius j *
        ((if j ∣ db ∧ db.Coprime m then (l*m:Int) else 0) - (t:Int)*phi m) else 0) =
      (if db.Coprime m then (l*m:Int) else 0) *
          divisorSum l (fun j _ => if j ∣ db then muR (R := Int) j else 0) -
          divisorSum l (fun j t => if j.Coprime m then moebius j*t*phi m else 0) := by
    unfold divisorSum
    rw [← sum_scale,← sum_sub]
    apply sum_congr
    intro j _
    have implication : db.Coprime m → j ∣ db → j.Coprime m := fun h d => h.coprime_dvd_left d
    by_cases ok : 0 < j ∧ j ∣ l <;> by_cases unit : db.Coprime m <;>
      by_cases d : j ∣ db <;> by_cases jUnit : j.Coprime m <;>
        simp [ok,unit,d,jUnit,muR] <;> grind only
  rw [split,flat_density hl,← unit_mask hl]
  by_cases a : db.Coprime l <;> by_cases b : db.Coprime m <;> grind only [Nat.coprime_mul_iff_right]

/-- Denominator-resolved conductor-one transform. In applications the field is
the ordered field of amplitudes and weight is the rational mu/phi weight. -/
def rightTransform {R : Type} [CommRing R] (t m : Nat) (weight : Nat → R) (v : Int) :=
  divisorSum t fun w b => if w.Coprime m then weight (b*m)*(ramInt (b*m) v : R) else 0

def principalWeight {R : Type} [Field R] (q : Nat) : R := (moebius q : R)/(phi q : R)

structure MeanPacket (R : Type) where
  g : Nat
  d : Nat
  l : Nat
  m : Nat
  b : Nat
  gPos : 0 < g
  divisor : d ∣ g
  lPos : 0 < l
  mPos : 0 < m
  cut : Nat
  K : Nat
  k : Nat → Int
  sample : Nat → R
  zeroMode : R
  exterior : R

def MeanPacket.scale {R : Type} [Field R] (p : MeanPacket R) (N : Nat) : R :=
  let r := p.l*p.m
  let db := p.d*p.b
  let density := ((if db.Coprime r then (r:R) else 0) - (phi r:R))/((r:R)*(phi p.m:R))
  p.exterior*(levelTail (p.l*(p.d.gcd p.m)) p.cut : R)*density*
    rightTransform (p.g/p.d) p.m principalWeight (N:Int)

def MeanPacket.value {R : Type} [Field R] (p : MeanPacket R) (N : Nat) : R :=
  p.scale N * puncture p.m (sum p.K fun i => p.sample i*(ramInt p.m (-p.k i) : R)) p.zeroMode

theorem MeanPacket.fromFourier {R : Type} [Field R] (p : MeanPacket R) (N : Nat)
    (E : AdditivePhase p.m R) :
    p.scale N * sum p.m (fun h => if h.Coprime p.m then
      bin E p.K p.sample p.k h - (if h = 0 then p.zeroMode else 0) else 0) = p.value N := by
  rw [punctured_projection]
  rfl

/-- The constant and tiny-denominator parts can carry energy on every target. -/
theorem constant_energy (I : Nat) (w : Rat) :
    sum I (fun _ => w^2) = (I:Rat)*w^2 := sum_const I (w^2)

end AI2
