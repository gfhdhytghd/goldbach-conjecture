import CenteredTailCancellation1Plus1.Upstream.Base.Exponents
import CenteredTailCancellation1Plus1.Upstream.Base.Foundation.FiniteSum

namespace AB1
open Std Lean.Grind TrackQ

/-- Nonzero completion rows in M19. The sign of the product selects the kernel.
The positive trace level divides |h| d b. The lift tests the physical endpoint n. -/
structure Index (N : Nat) where
  g : Nat
  d : Nat
  b : Nat
  h : Nat
  s : Nat
  level : Nat
  endpoint : Nat
  sameSign : Bool
  positive : 0 < g ∧ 0 < d ∧ 0 < b ∧ 0 < h ∧ 0 < s ∧ 0 < level
  lift : d ∣ g ∧ g/d ∣ N-endpoint
  inSupport : endpoint < N
  levelDivides : level ∣ h*d*b

def Index.second {N : Nat} (i : Index N) : Nat := i.h*((N-i.endpoint)/(i.g/i.d))

inductive Band | largeG | lowHighLevel | lowSmallLevel | highFrequency deriving DecidableEq

def Index.band {N : Nat} (i : Index N) : Band :=
  if N < i.g^256 then .largeG
  else if (i.s*i.d*i.b)^256 ≤ N^129 then
    if N^59 ≤ i.level^256 then .lowHighLevel else .lowSmallLevel
  else .highFrequency

variable {R : Type} [Field R]
attribute [local instance] Semiring.natCast

/-- window lo hi is the signed regular Maaß plus continuous spectral contribution
restricted to lo ≤ t_f² ≤ hi. allSpectrum also includes the exceptional and
applicable holomorphic transforms. Integrals can be assigned as a whole. -/
structure Packet (R : Type) (N : Nat) where
  index : Index N
  modulusScale : R
  allSpectrum : R
  window : R → R → R

def speedSquare {N : Nat} (i : Index N) : R :=
  let a := ((i.s*i.d*i.b : Nat) : R)^2
  let b := ((4*i.s*i.second : Nat) : R)
  if i.sameSign then a-b else a+b

/-- y=D/(gr) lies in [1/2,2] on our smooth blocks. A padded window uses
[1/4,4] so integration by parts has a fixed margin outside the window. -/
def ridgeMass {N : Nat} (pi : R) (p : Packet R N) : R :=
  let A := (pi*(p.index.g:R)/p.modulusScale)^2*speedSquare p.index
  p.window (A/16) (16*A)

inductive Part | highLevel | smallLevel | ridge | offRidge | largeG

def contribution {N : Nat} (pi : R) (p : Packet R N) (kind : Part) : R :=
  match p.index.band, kind with
  | .lowHighLevel, .highLevel | .lowSmallLevel, .smallLevel | .largeG, .largeG => p.allSpectrum
  | .highFrequency, .ridge => ridgeMass pi p
  | .highFrequency, .offRidge => p.allSpectrum - ridgeMass pi p
  | _, _ => 0

theorem packet_partition {N : Nat} (pi : R) (p : Packet R N) :
    p.allSpectrum = contribution pi p .highLevel + contribution pi p .smallLevel +
      contribution pi p .ridge + contribution pi p .offRidge + contribution pi p .largeG := by
  cases h : p.index.band <;> simp only [contribution,h] <;> grind

structure Packets (R : Type) (N : Nat) where
  count : Nat
  row : Fin count → Packet R N

def Packets.total {N : Nat} (p : Packets R N) : R :=
  sum p.count fun j => if hj : j < p.count then (p.row ⟨j,hj⟩).allSpectrum else 0

def Packets.part {N : Nat} (p : Packets R N) (pi : R) (k : Part) : R :=
  sum p.count fun j => if hj : j < p.count then contribution pi (p.row ⟨j,hj⟩) k else 0

theorem partition {N : Nat} (p : Packets R N) (pi : R) :
    p.total = p.part pi .highLevel + p.part pi .smallLevel + p.part pi .ridge +
      p.part pi .offRidge + p.part pi .largeG := by
  unfold Packets.part Packets.total
  simp only [← sum_add]
  apply sum_congr
  intro j hj
  simpa only [dite_eq_left hj] using packet_partition pi (p.row ⟨j,hj⟩)

section Saddle
variable [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

theorem maass_ridge_square (height y slope Z : R) :
    ((2*height)^2 + (y*Z)^2 = (y*slope)^2 ↔ (2*height)^2 = y^2*(slope^2-Z^2)) ∧
    ((2*height)^2 - (y*Z)^2 = (y*slope)^2 ↔ (2*height)^2 = y^2*(slope^2+Z^2)) := by
  grind

theorem no_holomorphic_saddle (order y slope Z : R) (hy : 0 < y)
    (gap : Z^2 < slope^2) : order^2 + y^2*slope^2 ≠ y^2*Z^2 := by
  have h := OrderedRing.mul_pos (OrderedRing.mul_pos hy hy)
    (show 0 < slope^2-Z^2 by grind)
  have ho := OrderedRing.sq_nonneg (a := order)
  grind

end Saddle
end AB1
