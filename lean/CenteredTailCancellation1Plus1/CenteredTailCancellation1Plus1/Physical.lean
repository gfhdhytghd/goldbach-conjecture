import CenteredTailCancellation1Plus1.Energy
import CenteredTailCancellation1Plus1.Units
import CenteredTailCancellation1Plus1.Upstream.Base.Goldbach

namespace AD2
open Std Lean.Grind TrackQ TrackQ.Dirichlet Dispersion AB1
attribute [local instance] Semiring.natCast Ring.intCast
variable {R : Type} [Field R] [LE R]

inductive Sector | tail | short | active deriving DecidableEq

/-- Geometric indices of a retained-unit level. In a single expanded term
g is a candidate divisor; the complete level sum enforces the exact gcd. -/
structure BandKey where
  q : Nat
  a : Nat
  v : Nat
  g : Nat
  d : Nat
  h : Nat
  s : Nat
  level : Nat

structure Cuts where
  G : Nat
  /-- Integer threshold for b=u/g on the modulus block containing q. -/
  bCut : Nat → Nat
  D : Nat → Nat
  /-- Numerator of the speed cutoff, which can depend on the actual factor dyads. -/
  speedNum : Nat → Nat → Nat → Nat
  /-- Extra complete dyadic bands charged to the effective lower estimate. -/
  pricedBand : BandKey → Bool
  speedDen : Nat
  speedDenPos : 0 < speedDen

def Cuts.sector (c : Cuts) (q u : Nat) : Sector :=
  let g := u.gcd q
  if c.G < g then .tail else if u ≤ g*c.bCut q then .short else .active

/-- Each term uses the actual divisors a*v*z=m, with Möbius on a and Mangoldt on v. -/
def maskedII (l : PrimeLog R) (U V : Nat) (select : Nat → Nat → Nat → Bool) (m : Nat) : R :=
  divisorSum m fun a vz => high U muR a * divisorSum vz (fun v z =>
    if select a v z then high V (vonMangoldt l.L) v else 0)

def coefficient (l : PrimeLog R) (U V : Nat) (c : Cuts) (q : Nat) (s : Sector) :=
  maskedII l U V fun a v _ => decide (c.sector q (a*v) = s)

omit [LE R] in
private theorem divisor_plus (n : Nat) (F H : Nat → Nat → R) :
    divisorSum n (fun d t => F d t+H d t) = divisorSum n F + divisorSum n H := by
  unfold divisorSum
  rw [← sum_add]
  apply sum_congr
  intro i _
  split <;> grind

theorem maskedII_prime_partition (l : PrimeLog R) (U V : Nat)
    (keep : Nat → Nat → Nat → Bool) (m : Nat) :
    maskedII l U V keep m =
      maskedII l U V (fun a v z => keep a v z && decide (Prime v)) m +
      maskedII l U V (fun a v z => keep a v z && !decide (Prime v)) m := by
  unfold maskedII
  rw [← divisor_plus]
  unfold divisorSum
  apply sum_congr
  intro a _
  by_cases allowed : 0 < a ∧ a ∣ m
  · simp only [ite_eq_left allowed, ← Semiring.left_distrib, ← sum_add]
    apply congrArg (fun x : R => high U muR a*x)
    apply sum_congr
    intro v _
    by_cases ok : 0 < v ∧ v ∣ m/a
    · by_cases hp : Prime v <;> simp [ok,hp] <;> grind
    · simp [ok]; grind
  · simp [allowed]

theorem three_factor_split (l : PrimeLog R) (U V : Nat) (c : Cuts) (q m : Nat) :
    typeII l U V m = coefficient l U V c q .tail m +
      coefficient l U V c q .short m + coefficient l U V c q .active m := by
  unfold typeII coefficient maskedII conv
  simp only [← divisor_plus]
  unfold divisorSum
  apply sum_congr
  intro a _
  by_cases allowed : 0 < a ∧ a ∣ m
  · simp only [ite_eq_left allowed,← Semiring.left_distrib,← sum_add]
    apply congrArg (fun x : R => high U muR a*x)
    apply sum_congr
    intro v _
    by_cases allowed' : 0 < v ∧ v ∣ m/a
    · have parts (s : Sector) : s = .tail ∨ s = .short ∨ s = .active := by cases s <;> simp
      rcases parts (c.sector q (a*v)) with h | h | h <;> simp [allowed',h] <;> grind
    · simp [allowed']; grind
  · simp [allowed]


def geometric {N} (l : PrimeLog R) (d : Target R N) (c : Cuts) (s : Sector) : R :=
  sum (N+1) fun q => (1-d.small q) *
    physical d.profile l d.w (coefficient l d.cutoff d.cutoff c q s) N q

theorem physical_partition {N} (l : PrimeLog R) (d : Target R N) (c : Cuts) :
    critical l d (typeII l d.cutoff d.cutoff) =
    geometric l d c .tail + geometric l d c .short + geometric l d c .active := by
  unfold critical geometric physical
  simp only [← sum_add]
  apply sum_congr
  intro q _
  simp only [← Semiring.left_distrib, ← sum_add]
  congr 1
  apply sum_congr
  intro m _
  apply sum_congr
  intro n _
  rw [three_factor_split l _ _ c q m]
  grind

/-- A real physical synthesis at the prime endpoint. The delta kernel, signed
Möbius coefficients and the actual gcd mask stay in the finite array. -/
def tailColumn {N} (l : PrimeLog R) (d : Target R N) (c : Cuts) (n : Nat) : R :=
  sum (N+1) fun q => sum (N+1) fun m =>
    ((1-d.small q) * coefficient l d.cutoff d.cutoff c q .tail m * d.w m) *
      deltaAt d.profile N q (shiftSize m n N)

def primeColumn {N} (l : PrimeLog R) (d : Target R N) (n : Nat) : R :=
  vonMangoldt l.L n * d.w n

theorem tail_pairing {N} (l : PrimeLog R) (d : Target R N) (c : Cuts) :
    geometric l d c .tail = pairing (N+1) (primeColumn l d) (tailColumn l d c) := by
  unfold geometric physical pairing primeColumn tailColumn
  simp only [← sum_scale]
  conv => rhs; rw [sum_swap]
  apply sum_congr
  intro q _
  conv => rhs; rw [sum_swap]
  apply sum_congr
  intro m _
  apply sum_congr
  intro n _
  grind

/-- Signed rows after Poisson in the free z variable. At retained-unit level k
the candidate need only divide u and q: Möbius inversion restores (u/g,q/g)=1. -/
structure Row (R : Type) (c : Cuts) extends BandKey where
  squarefreeWeight : moebius a ≠ 0
  primePower : ∃ p e : Nat, Prime p ∧ 0 < e ∧ v = p^e
  small : g ≤ c.G
  active : g*c.bCut q < a*v
  modulus : 0 < q
  smallG : c.G < q
  gDvdU : g ∣ a*v
  gDvdQ : g ∣ q
  dPos : 0 < d
  divisor : d ∣ g
  unitD : d.Coprime (q/g)
  primitive : h.Coprime (q/g)
  levelDivides : level ∣ q/g ∧ level ∣ (a*v)/g
  mass : R

omit [Field R] [LE R] in
theorem row_nonzero {c : Cuts} (r : Row R c) : r.h ≠ 0 := by
  intro hz
  have h := r.primitive
  rw [hz,poisson_zero_iff] at h
  have eqn := Nat.div_mul_cancel r.gDvdQ
  rw [h,Nat.one_mul] at eqn
  have := r.small
  have := r.smallG
  omega

omit [LE R] in
theorem retained_level_mask {r : Nat} (hr : 0 < r) (h d b : Nat) :
    (if (h*d).Coprime r then divisorSum r (fun k _ => if k ∣ b then muR k else (0:R)) else 0)
    = if (h*d*b).Coprime r then 1 else 0 := by
  rw [← unit_mask hr]
  have equiv := Nat.coprime_mul_iff_left (k := r) (n := h*d) (m := b)
  by_cases x : (h*d).Coprime r <;> by_cases y : b.Coprime r <;> grind

theorem exact_candidate (g b r : Nat) (hb : b.Coprime r) : (g*b).gcd (g*r) = g := by
  rw [Nat.gcd_mul_left,show b.gcd r = 1 from hb,Nat.mul_one]

inductive Frequency | zero | lower | upper deriving DecidableEq

def Row.frequency {c} (r : Row R c) : Frequency :=
  if r.s = 0 then .zero
  else if r.s*r.d*(r.a*r.v)*c.speedDen ≤ c.D r.q*c.speedNum r.q r.a r.v ∨
      c.pricedBand r.toBandKey = true then .lower else .upper

def freqMass {c : Cuts} (n : Nat) (rows : Fin n → Row R c) (kind : Frequency) : R :=
  sum n fun i => if hi : i < n then
    if (rows ⟨i,hi⟩).frequency = kind then (rows ⟨i,hi⟩).mass else 0 else 0

def rowTotal {c : Cuts} (n : Nat) (rows : Fin n → Row R c) : R :=
  sum n fun i => if hi : i < n then (rows ⟨i,hi⟩).mass else 0

omit [LE R] in
theorem frequency_partition {c : Cuts} (n : Nat) (rows : Fin n → Row R c) :
    rowTotal n rows = freqMass n rows .zero + freqMass n rows .lower + freqMass n rows .upper := by
  unfold rowTotal freqMass
  simp only [← sum_add]
  apply sum_congr
  intro i hi
  simp only [dite_eq_left hi]
  cases (rows ⟨i,hi⟩).frequency <;> simp <;> grind

end AD2
