prelude
import ModularGroupAndUndisplacedMoment1Plus1.Input.Foundation.Physical
import ModularGroupAndUndisplacedMoment1Plus1.Input.Foundation.Singular
import ModularGroupAndUndisplacedMoment1Plus1.Input.Splice

namespace AH1.Ledger
open Std Lean.Grind TrackQ TrackQ.Dirichlet Dispersion
attribute [local instance] Semiring.natCast Ring.intCast

inductive Sector | tail | power | short | active deriving DecidableEq

structure Geometry where
  U : Nat
  V : Nat
  G : Nat
  shortCut : Nat → Nat

def Geometry.sector (c : Geometry) (q a p : Nat) : Sector :=
  let g := (a*p).gcd q
  if c.G < g then .tail
  else if ¬ Prime p then .power
  else if a*p ≤ g*c.shortCut q then .short else .active

variable {R : Type} [Field R] [LE R]

/-- A vanishing Mangoldt weight handles all nonpowers in the power sector. -/
def coefficient (l : PrimeLog R) (c : Geometry) (q : Nat) (s : Sector) (m : Nat) : R :=
  divisorSum m fun a vz => high c.U muR a * divisorSum vz (fun p _ =>
    if c.sector q a p = s then high c.V (vonMangoldt l.L) p else 0)

theorem four_sectors (l : PrimeLog R) (c : Geometry) (q m : Nat) :
    typeII l c.U c.V m = coefficient l c q .tail m + coefficient l c q .power m +
        coefficient l c q .short m + coefficient l c q .active m := by
  unfold typeII coefficient conv divisorSum
  simp only [← sum_add]
  apply sum_congr
  intro a _
  by_cases ha : 0 < a ∧ a ∣ m
  · simp only [ite_eq_left ha, ← Semiring.left_distrib, ← sum_add]
    congr 1
    apply sum_congr
    intro p _
    by_cases hp : 0 < p ∧ p ∣ m/a
    · cases h : c.sector q a p <;> simp [hp] <;> grind
    · simp [hp]; grind
  · simp [ha]; grind

inductive Family | cusp | eisenstein | holomorphic | exceptional deriving DecidableEq
inductive Slice | zero | slow | off | high | ridge deriving DecidableEq

/-- D labels the smooth modulus block. A spectral packet already sums over its moduli.
The candidate g becomes the exact gcd only after restoring the unit masks. -/
structure Packet (R : Type) (N : Nat) (c : Geometry) where
  a : Nat
  p : Nat
  g : Nat
  d : Nat
  n : Nat
  h : Nat                  -- |h|
  s : Nat                  -- |s|
  level : Nat
  D : Nat
  aCut : c.U < a
  primeCut : c.V < p
  prime : Prime p
  gPos : 0 < g
  smallG : g ≤ c.G
  gDiv : g ∣ a*p
  dPos : 0 < d
  dDiv : d ∣ g
  lifted : (g/d) ∣ N-n
  nLt : n < N
  hPos : 0 < h
  blockPos : 0 < D
  levelPos : 0 < level
  levelMask : level ∣ a*p/g
  levelUnit : (h*d).Coprime level
  sameSign : Bool
  family : Family
  height : R
  mass : R

structure Windows (R : Type) where
  pi : R
  oldLimit : R             -- Q*N^sigma
  speedLimit : R           -- N^p_*
  levelLimit : Nat         -- ceil(N^beta_*)

/-- (2 pi P)^2 minus/plus the square of the Bessel scale. -/
def saddleSq {N c} (w : Windows R) (r : Packet R N c) : R :=
  let p : R := ((r.s*r.d*(r.a*r.p) : Nat) : R)/(r.D : R)
  let z2 : R := (4*w.pi*(r.g:R)/(r.D:R))^2 *
      ((r.s*r.h*((N-r.n)/(r.g/r.d)) : Nat) : R)
  (2*w.pi*p)^2 + (if r.sameSign then -z2 else z2)

noncomputable def Packet.slice {N c} (r : Packet R N c) (w : Windows R) : Slice := by
  classical
  exact if r.s = 0 then .zero
    else if ((r.s*r.d*(r.a*r.p/r.g) : Nat) : R) ≤ w.oldLimit ∨
            ((r.s*r.d*(r.a*r.p) : Nat) : R) ≤ (r.D:R)*w.speedLimit then .slow
    else if (r.family = .cusp ∨ r.family = .eisenstein) ∧
            0 ≤ saddleSq w r ∧ saddleSq w r ≤ 64*r.height^2 ∧
            r.height^2 ≤ 4*saddleSq w r then
      if w.levelLimit ≤ r.level then .high else .ridge
    else .off

/-- A narrow ridge packet has both speed cuts strict, a low retained divisor, and a
real cuspidal or continuous spectral parameter in the padded stationary window. -/
theorem Packet.ridge_support {N c} (r : Packet R N c) (w : Windows R)
    (h : r.slice w = .ridge) :
    r.s ≠ 0 ∧ ¬ ((r.s*r.d*(r.a*r.p/r.g) : Nat) : R) ≤ w.oldLimit ∧
    ¬ ((r.s*r.d*(r.a*r.p) : Nat) : R) ≤ (r.D:R)*w.speedLimit ∧
    r.level < w.levelLimit ∧ (r.family = .cusp ∨ r.family = .eisenstein) ∧
    0 ≤ saddleSq w r ∧ saddleSq w r ≤ 64*r.height^2 ∧ r.height^2 ≤ 4*saddleSq w r := by
  classical
  unfold Packet.slice at h
  grind

noncomputable def sliceMass {N c} (w : Windows R) (rows : List (Packet R N c)) (s : Slice) : R :=
  (rows.map fun r => if r.slice w = s then r.mass else 0).sum

theorem packet_partition {N c} (w : Windows R) (rows : List (Packet R N c)) :
    (rows.map Packet.mass).sum = sliceMass w rows .zero + sliceMass w rows .slow +
      sliceMass w rows .off + sliceMass w rows .high + sliceMass w rows .ridge := by
  induction rows with
  | nil => simp [sliceMass]; grind
  | cons r rs ih =>
    simp only [List.map_cons, List.sum_cons]
    unfold sliceMass at *
    cases e : r.slice w <;> simp [e] at * <;> grind

structure Target (R : Type) [Field R] (N : Nat) where
  profile : DeltaProfile R
  w : Nat → R
  W : R
  integral : R
  geom : Geometry
  small : Nat → R          -- reported small mask, possibly sharp
  smoothSmall : Nat → R    -- equals small for a single smooth split
  polePair : Nat → R
  onePole : Nat → R        -- left continuous pole, right physical endpoint
  z1 : Nat → R             -- Track E's positive-residue convention [P,Z]
  z2 : Nat → R             -- [Z,Z]
  windows : Windows R
  rows : List (Packet R N geom)
  truncation : R

/-- Eleven priced rows of the all-level reduction. The twelfth row of the narrow
reduction is the fast high-level part, given its own one-sided hypothesis below. -/
structure Common (R : Type) where
  localError : R
  mixedFull : R
  mixedSmall : R
  doubleSmall : R
  directI : R
  centered : R
  powers : R
  short : R
  zero : R
  slow : R
  off : R

def Common.total (x : Common R) := x.localError+x.mixedFull+x.mixedSmall+x.doubleSmall+
  x.directI+x.centered+x.powers+x.short+x.zero+x.slow+x.off

def mainTerm {N} (C : TwinProduct R) (d : Target R N) :=
  (N:R)*d.integral*singularSeries C N

def physicalAt {N} (l : PrimeLog R) (d : Target R N) (q : Nat) (f : Nat → R) :=
  physical d.profile l d.w f N q

def critical {N} (d : Target R N) (f : Nat → R) : R :=
  sum (N+1) fun q => (1-d.smoothSmall q)*f q

def sectorAt {N} (l : PrimeLog R) (d : Target R N) (s : Sector) (q : Nat) :=
  physicalAt l d q (coefficient l d.geom q s)

theorem modulus_vaughan {N} (l : PrimeLog R) (d : Target R N) (q : Nat) :
    physicalAt l d q (vonMangoldt l.L) = physicalAt l d q (typeI l d.geom.U d.geom.V) +
      sectorAt l d .tail q + sectorAt l d .power q + sectorAt l d .short q + sectorAt l d .active q := by
  unfold physicalAt sectorAt physicalAt physical
  simp only [← sum_add]
  apply sum_congr
  intro m _
  apply sum_congr
  intro n _
  have := split_lambda l d.geom.U d.geom.V m
  have := four_sectors l d.geom q m
  grind

/-- This is the input at the boundary between the physical convolution and the analytic trace.
The matching error is explicit and is charged to the off-ridge/truncation budget. -/
def Matching {N} (l : PrimeLog R) (d : Target R N) : Prop :=
  critical d (sectorAt l d .active) = (d.rows.map Packet.mass).sum + d.truncation

noncomputable def common {N} (l : PrimeLog R) (C : TwinProduct R) (d : Target R N) : Common R where
  localError := sum (N+1) d.polePair - mainTerm C d +
    sum (N+1) (fun q => (1+d.small q)*(d.onePole q-d.polePair q+d.z1 q) +
      d.small q*(physicalAt l d q (vonMangoldt l.L)-2*d.onePole q+d.polePair q-d.z2 q) +
      (d.smoothSmall q-d.small q)*(physicalAt l d q (vonMangoldt l.L)-d.onePole q))
  mixedFull := -(sum (N+1) d.z1)
  mixedSmall := -(sum (N+1) fun q => d.small q*d.z1 q)
  doubleSmall := sum (N+1) fun q => d.small q*d.z2 q
  directI := critical d (fun q => physicalAt l d q (typeI l d.geom.U d.geom.V))
  centered := critical d (fun q => sectorAt l d .tail q - d.onePole q)
  powers := critical d (sectorAt l d .power)
  short := critical d (sectorAt l d .short)
  zero := sliceMass d.windows d.rows .zero
  slow := sliceMass d.windows d.rows .slow
  off := sliceMass d.windows d.rows .off + d.truncation

noncomputable def highFast {N} (d : Target R N) := sliceMass d.windows d.rows .high
noncomputable def narrowRidge {N} (d : Target R N) := sliceMass d.windows d.rows .ridge
noncomputable def allLevelRidge {N} (d : Target R N) := highFast d + narrowRidge d

/-- Exact before any estimates, for the actual finite delta and Vaughan divisor sums.
Mixed columns can equally be oriented at the other endpoint for symmetric tests. -/
theorem physical_ledger [IsCharP R 0] {N} (l : PrimeLog R) (C : TwinProduct R)
    (d : Target R N) (hn : normal d.profile N ≠ 0) (hm : Matching l d) :
    representation l d.w N = mainTerm C d + (common l C d).total + highFast d + narrowRidge d := by
  let f := fun q => physicalAt l d q (vonMangoldt l.L)
  have atom (q : Nat) : f q =
      d.polePair q + ((1+d.small q)*(d.onePole q-d.polePair q+d.z1 q) +
        d.small q*(f q-2*d.onePole q+d.polePair q-d.z2 q) +
        (d.smoothSmall q-d.small q)*(f q-d.onePole q)) -
      d.z1 q - d.small q*d.z1 q + d.small q*d.z2 q +
      (1-d.smoothSmall q)*physicalAt l d q (typeI l d.geom.U d.geom.V) +
      (1-d.smoothSmall q)*(sectorAt l d .tail q-d.onePole q) +
      (1-d.smoothSmall q)*sectorAt l d .power q + (1-d.smoothSmall q)*sectorAt l d .short q +
      (1-d.smoothSmall q)*sectorAt l d .active q := by
    have eqn : f q = _ := modulus_vaughan l d q
    grind
  have sums := sum_congr (n := N+1) (fun q _ => atom q)
  simp only [sum_add,sum_sub] at sums
  have rep : sum (N+1) f = representation l d.w N := delta_representation d.profile l d.w N hn
  have matchRows := hm.trans (congrArg (· + d.truncation) (packet_partition d.windows d.rows))
  unfold critical at matchRows
  unfold common Common.total highFast narrowRidge
  simp only [sum_add, critical]
  dsimp only [f] at sums rep
  grind only

end AH1.Ledger
