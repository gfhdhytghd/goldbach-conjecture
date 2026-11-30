import SubThirdTowerFreeCenteredGRH1Plus1.Data
import SubThirdTowerFreeCenteredGRH1Plus1.Primes
import SubThirdTowerFreeCenteredGRH1Plus1.Blocks
import SubThirdTowerFreeCenteredGRH1Plus1.Pencil
import SubThirdTowerFreeCenteredGRH1Plus1.Determinant

namespace SubThird.Bench
open Std Lean.Grind SubThird.Pencil
inductive Target | n22028 | n30030 | n32768 | n33646 | n65536 | n100000 | n131072 | n210000 | n262144

abbrev Info := Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat
def info : Target → Info
  | .n22028 => Data.info22028 | .n30030 => Data.info30030 | .n32768 => Data.info32768
  | .n33646 => Data.info33646 | .n65536 => Data.info65536
  | .n100000 => Data.info100000 | .n131072 => Data.info131072
  | .n210000 => Data.info210000 | .n262144 => Data.info262144
def N (t : Target) := (info t).1
def p (t : Target) := (info t).2.1
def q (t : Target) := (info t).2.2.1
def ground (t : Target) := (info t).2.2.2.1
def upper (t : Target) := (info t).2.2.2.2.1
def lower (t : Target) := (info t).2.2.2.2.2.1
def segment (t : Target) := (info t).2.2.2.2.2.2.1
def disc (t : Target) := (info t).2.2.2.2.2.2.2

private def radix : Nat := 2^64
def rowsChunk : Nat → Nat → Rows
  | 0, _ => []
  | n+1, w =>
    let t := w/radix
    ((w%radix : Nat), -((t%radix : Nat):Rat)) :: rowsChunk n (t/radix)

def packed (t : Target) (negative : Bool) := match t, negative with
  | .n22028,false => Data.upper22028 | .n22028,true => Data.lower22028
  | .n30030,false => Data.upper30030 | .n30030,true => Data.lower30030
  | .n32768,false => Data.upper32768 | .n32768,true => Data.lower32768
  | .n33646,false => Data.upper33646 | .n33646,true => Data.lower33646
  | .n65536,false => Data.upper65536 | .n65536,true => Data.lower65536
  | .n100000,false => Data.upper100000 | .n100000,true => Data.lower100000
  | .n131072,false => Data.upper131072 | .n131072,true => Data.lower131072
  | .n210000,false => Data.upper210000 | .n210000,true => Data.lower210000
  | .n262144,false => Data.upper262144 | .n262144,true => Data.lower262144

def rows (t : Target) (negative : Bool) := (packed t negative).flatMap fun (n,w) => rowsChunk n w

abbrev Sample := Nat × Nat × Nat
def samplesChunk : Nat → Nat → List Sample
  | 0, _ => []
  | n+1, w =>
    let t := w/radix
    let u := t/radix
    (w%radix,t%radix,u%radix) :: samplesChunk n (u/radix)

def samples (t : Target) : List Sample :=
  let cs := match t with
    | .n22028 => Data.ground22028 | .n30030 => Data.ground30030 | .n32768 => Data.ground32768
    | .n33646 => Data.ground33646 | .n65536 => Data.ground65536
    | .n100000 => Data.ground100000 | .n131072 => Data.ground131072
    | .n210000 => Data.ground210000 | .n262144 => Data.ground262144
  cs.flatMap fun (n,w) => samplesChunk n w

def sampleRows (s : List Sample) : Rows := s.map fun (d,b,_) => ((d:Rat), -(b:Rat))
def vector : List Sample → Nat → Rat
  | [], _ => 0
  | (_,_,v)::_, 0 => v
  | _::xs, i+1 => vector xs i

def energy : List Sample → Rat
  | [] => 0
  | (d,b,v)::xs => (d:Rat)*(v:Rat)^2 - 2*(b:Rat)*v*(vector xs 0) + energy xs

theorem energy_interp (s : List Sample) : energy s = form (sampleRows s) (vector s) := by
  induction s with
  | nil => rfl
  | cons r s ih =>
    obtain ⟨d,b,v⟩ := r
    simp only [energy, sampleRows, List.map_cons, form, vector]
    change (d:Rat)*(v:Rat)^2-2*(b:Rat)*v*vector s 0+energy s =
      (d:Rat)*(v:Rat)^2+2*(-(b:Rat))*v*vector s 0+form (sampleRows s) (vector s)
    rw [← ih]
    grind

set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem pair (t : Target) : Nat.Prime (p t) ∧ Nat.Prime (q t) ∧ p t+q t=N t ∧
    p t<q t ∧ 3*p t>N t ∧ 3*q t<2*N t ∧
    Blocks.Inside (N t) 173 (p t) ∧ Blocks.Inside (N t) 173 (q t) := by
  cases t <;> refine ⟨prime_of_trial ?_,prime_of_trial ?_,?_⟩ <;> decide +kernel

theorem power_sixteen : Nat.Prime 32693 ∧ Nat.Prime 32843 ∧
    32693+32843=2^16 ∧ Blocks.Inside 65536 75 32693 ∧ Blocks.Inside 65536 75 32843 := by
  exact ⟨(pair .n65536).1,(pair .n65536).2.1,by decide +kernel⟩

theorem no_radius_one_at_32768 {p : Nat} (hp : Nat.Prime p) :
    ¬Blocks.Inside 32768 1 p := by
  intro ⟨lo,hi⟩
  have cases' : p=16383 ∨ p=16384 ∨ p=16385 := by omega
  rcases cases' with rfl|rfl|rfl
  · have := hp.2 3 ⟨5461,rfl⟩; omega
  · have := hp.2 2 ⟨8192,rfl⟩; omega
  · have := hp.2 5 ⟨3277,rfl⟩; omega

theorem both_pencils (t : Target) (neg : Bool) (x : Nat→Rat) : 0≤form (rows t neg) x := by
  have hc : check (rows t neg) 0 = true := by cases t <;> cases neg <;> decide +kernel
  simpa using check_sound _ _ hc x

theorem ground_pencil (t : Target) : ∃ x, form (sampleRows (samples t)) x < 0 := by
  have eh : energy (samples t) < 0 := by cases t <;> decide +kernel
  exact ⟨_,(energy_interp _) ▸ eh⟩

theorem strict_ticks (t : Target) :
    100*upper t < 9*ground t ∧ 1000 < disc t ∧ 11111 < segment t ∧
    segment t*upper t < 1000*ground t ∧ disc t*upper t < 1000*ground t ∧
    disc t*lower t < 1000*ground t := by cases t <;> decide +kernel

attribute [local instance] Semiring.natCast

abbrev SchurInfo := Nat × Nat × Nat × Nat
def schurInfo : Target → SchurInfo
  | .n22028 => Data.schur22028 | .n30030 => Data.schur30030 | .n32768 => Data.schur32768
  | .n33646 => Data.schur33646 | .n65536 => Data.schur65536
  | .n100000 => Data.schur100000 | .n131072 => Data.schur131072
  | .n210000 => Data.schur210000 | .n262144 => Data.schur262144
def headRank (t : Target) := (schurInfo t).1
def cut (t : Target) := (schurInfo t).2.1
def left (t : Target) := (schurInfo t).2.2.1
def right (t : Target) := (schurInfo t).2.2.2

theorem schur_ticks (t : Target) :
    0<headRank t ∧ left t=1000 ∧ upper t+left t=cut t ∧
    cut t+lower t=right t := by cases t <;> decide +kernel

/-- Order enclosure for the all-mode Schur form, in spectral ticks.
The signed global estimates apply before minimizing over the tail. -/
theorem schur_bounds (t : Target) {U V R : Type} [Field R] [LE R] [LT R]
    [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
    (pencil : U→V→R) (schur norm : U→R) (atMin : U→V) (zero : V)
    (low : ∀ x y, ((cut t:R)-(upper t:R))*norm x ≤ pencil x y)
    (high : ∀ x, pencil x zero ≤ ((cut t:R)+(lower t:R))*norm x)
    (attain : ∀ x, pencil x (atMin x)=schur x)
    (minimal : ∀ x y, schur x≤pencil x y) (x : U) :
    (left t:R)*norm x ≤ schur x ∧ schur x ≤ (right t:R)*norm x := by
  have h := Fredholm.schur_enclosure pencil schur norm atMin zero low high attain minimal x
  have identities : (cut t:R)-(upper t:R)=(left t:R) ∧
      (cut t:R)+(lower t:R)=(right t:R) := by
    cases t <;> simp only [cut,upper,lower,left,right,schurInfo,info,Data.info22028,
      Data.info30030,Data.info32768,Data.info33646,Data.info65536,Data.info100000,Data.info131072,Data.info210000,Data.info262144,Data.schur22028,
      Data.schur30030,Data.schur32768,Data.schur33646,Data.schur65536,Data.schur100000,Data.schur131072,Data.schur210000,Data.schur262144,
      Semiring.natCast_eq_ofNat] <;> grind only
  simpa only [identities.1,identities.2] using h

/-- The interpretation of the rounded pencils is proved by cell comparison
in the manuscript. All three finite quadratic-form premises are discharged
here for every target. Eigenvalue variables are measured in ticks. -/
theorem transfer (t : Target) {R : Type} [Field R] [LE R] [LT R]
    [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] {a hi lo : R}
    (positive : (∀ x, 0 ≤ form (rows t false) x) → hi ≤ (upper t : R))
    (negative : (∀ x, 0 ≤ form (rows t true) x) → lo ≤ (lower t : R))
    (spline : (∃ x, form (sampleRows (samples t)) x < 0) → (ground t : R) < a) :
    100*hi < 9*a ∧ (segment t : R)*hi < 1000*a ∧
    (disc t : R)*hi < 1000*a ∧ (disc t : R)*lo < 1000*a := by
  have hp := positive (both_pencils t false)
  have hn := negative (both_pencils t true)
  have hg := spline (ground_pencil t)
  cases t <;> simp only [upper,lower,ground,segment,disc,info,Data.info22028,Data.info30030,
    Data.info32768,Data.info33646,Data.info65536,Data.info100000,Data.info131072,Data.info210000,Data.info262144, Semiring.natCast_eq_ofNat] at hp hn hg ⊢ <;> grind only

end SubThird.Bench

namespace SubThird.Bench
def axisBudget : Target → Nat × Nat × Nat
  | .n22028 => Data.safety22028 | .n30030 => Data.safety30030
  | .n32768 => Data.safety32768 | .n33646 => Data.safety33646
  | .n65536 => Data.safety65536 | .n100000 => Data.safety100000
  | .n131072 => Data.safety131072
  | .n210000 => Data.safety210000 | .n262144 => Data.safety262144

theorem negative_axis_and_budget (t : Target) :
    (axisBudget t).1*lower t<1000*ground t ∧ (axisBudget t).2.1<(axisBudget t).2.2 ∧
    disc t=min (segment t) (axisBudget t).1 := by cases t <;> decide +kernel

end SubThird.Bench
