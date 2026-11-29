import RigidityAndVariational.RitzData
import RigidityAndVariational.FiniteSum

namespace TrackL.Ritz
open Data

def fact : Nat → Nat
  | 0 => 1
  | n+1 => (n+1)*fact n

def monomials := ((List.range 13).flatMap fun d =>
  (List.range (d+1)).map fun a => (a, d-a)).toArray

def mono (i : Nat) := monomials.getD i (0,0)
def index (a b : Nat) := (a+b)*(a+b+1)/2 + a

theorem monomial_basis_complete {a b : Nat} (h : a+b ≤ 12) :
    index a b < 91 ∧ mono (index a b) = (a,b) := by
  have check : ∀ i j : Fin 13, i.val+j.val ≤ 12 →
      index i j < 91 ∧ mono (index i j) = (i.val,j.val) := by decide +kernel
  exact check ⟨a,by omega⟩ ⟨b,by omega⟩ h

/-- The numerator and denominator from the simplex and marginal Beta moments (19). -/
structure FractionN where
  num : Nat
  den : Nat
deriving Inhabited

def FractionN.val (s : FractionN) : Rat := (s.num : Rat) / (s.den : Rat)

def massMoment (a b c d : Nat) : FractionN :=
  ⟨fact (a+c)*fact (b+d), fact (a+b+c+d+2)⟩

def marginalMoment (a b c d : Nat) : FractionN :=
  ⟨fact (b+d)*fact (a+c+2), (a+1)*(c+1)*fact (a+b+c+d+3)⟩

def massEntry (i j : Nat) : Rat :=
  let (a,b) := mono i
  let (c,d) := mono j
  (massMoment a b c d).val

def energyEntry (i j : Nat) : Rat :=
  let (a,b) := mono i
  let (c,d) := mono j
  (marginalMoment a b c d).val + (marginalMoment b a d c).val

def feature (i : Nat) := features.getD i []
def basisPoly (k : Nat) := basis.getD k []

/-- Trilinear contraction with zero padding. Early exit skips trailing zero coordinates. -/
def weightedDot : List Int → List Int → List Int → Int
  | w::ws, x::xs, y::ys => w*x*y + weightedDot ws xs ys
  | _, _, _ => 0

def zmass (i j) := weightedDot massDiag (feature i) (feature j)

def zenergy (i j) :=
  let x := feature i
  let y := feature j
  weightedDot energyDiag x y + weightedDot energyOff x y.tail + weightedDot energyOff x.tail y

def entryOK (i j : Nat) : Bool :=
  let (a,b) := mono i
  let (c,d) := mono j
  let m := massMoment a b c d
  let h := marginalMoment a b c d
  let k := marginalMoment b a d c
  zmass i j * (m.den : Int) == (scale*m.num : Nat) &&
    zenergy i j * (h.den*k.den : Nat) == (scale*(h.num*k.den+k.num*h.den) : Nat)

def allBelow : Nat → (Nat → Bool) → Bool
  | 0, _ => true
  | n+1, p => allBelow n p && p n

theorem of_allBelow {n : Nat} {p : Nat → Bool} (h : allBelow n p = true) :
    ∀ i < n, p i = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [allBelow, Bool.and_eq_true] at h
    intro i hi
    by_cases he : i = n
    · simpa [he] using h.2
    · exact ih h.1 i (by omega)

/-- Each row is checked separately to bound the kernel's reduction cache. -/
private def GoodRows (n : Nat) := ∀ i < n, allBelow 91 (entryOK i) = true

private theorem addRow {n} (prev : GoodRows n) (last : allBelow 91 (entryOK n) = true) :
    GoodRows (n+1) := by
  intro i hi
  by_cases he : i = n
  · simpa [he] using last
  · exact prev i (by omega)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem moment_certificate : ∀ i < 91, ∀ j < 91, entryOK i j = true := by
  have rows : GoodRows 91 := by
    iterate 91 (refine addRow ?_ (by decide +kernel))
    intro i hi; omega
  exact fun i hi => of_allBelow (rows i hi)

end TrackL.Ritz
