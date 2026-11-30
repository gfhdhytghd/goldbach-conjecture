prelude
import ModularGroupAndUndisplacedMoment1Plus1.Input.Principal
import ModularGroupAndUndisplacedMoment1Plus1.Input.Goldbach

namespace AH4
open Std Lean.Grind TrackQ Dispersion AH1 AH1.Ledger
attribute [local instance] Semiring.natCast Ring.intCast

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R]
  [OrderedRing R] [IsCharP R 0]

omit [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] [IsCharP R 0] in
theorem only_outer_one {N c} (w : Windows R) (r : Packet R N c)
    (cut : w.levelLimit = 2) (tag : r.slice w = .ridge) : r.level = 1 := by
  have h := (Packet.ridge_support r w tag).2.2.2.1
  have := r.levelPos
  omega

/-- The true level survives as an external label after the modulus sum in Kuznetsov.
The mass is signed and includes the level's arithmetic weight. -/
structure InnerPacket (R : Type) where
  ell : Nat
  mode : Int
  divisor : Nat
  levelPos : 0 < ell
  modeNe : mode ≠ 0
  support : ell ∣ mode.natAbs*divisor
  logH : Rat
  logA : Rat
  logL : Rat
  mass : R

/-- Fourier values live in a separate ring. The real ledger only requires
the additive projection of the completed geometric masses. -/
structure ProjectedBand (S R : Type) [CommRing S] [Field R] (z b f : R) where
  band : HighBand S
  realPart : S → R
  mapAdd : ∀ x y, realPart (x+y) = realPart x + realPart y
  mapZero : realPart 0 = 0
  zeroMatch : realPart (band.mass band.zero) = z
  slowMatch : realPart (band.mass band.slow) = b
  fastMatch : realPart (band.mass band.fast) = f

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] [IsCharP R 0] in
theorem ProjectedBand.conservation {S : Type} [CommRing S] {z b f : R}
    (p : ProjectedBand S R z b f) : f+z+b = 0 := by
  have eqn : p.band.mass p.band.fast + p.band.mass p.band.zero + p.band.mass p.band.slow = 0 :=
    band_completion _ _ _ _ _ _ _ _ _ _ _ p.band.high p.band.modulus p.band.multiplier p.band.partition
  have projected := congrArg p.realPart eqn
  rwa [p.mapAdd,p.mapAdd,p.fastMatch,p.zeroMatch,p.slowMatch,p.mapZero] at projected

/-- All large-target input allowances refer to signed masses of the same partition. -/
structure Matched {N : Nat} (x : Target R N) where
  zeroMass : R
  slowMass : R
  geometricFast : R
  realization : ∃ (S : Type) (ring : CommRing S),
    Nonempty (@ProjectedBand S R ring _ zeroMass slowMass geometricFast)
  inner : List (InnerPacket R)
  cut : x.windows.levelLimit = 2
  traceMatch : narrowRidge x = (inner.map InnerPacket.mass).sum

noncomputable def Matched.prefixCost {N : Nat} {x : Target R N} (a : Matched x) :=
  a.zeroMass + a.slowMass + (a.geometricFast - highFast x)

omit [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] [IsCharP R 0] in
theorem complete_outer_collapse {N : Nat} {x : Target R N} (a : Matched x) :
    highFast x = -a.prefixCost ∧
    (∀ p : Packet R N x.geom, p.slice x.windows = .ridge → p.level = 1) :=
  by
    obtain ⟨S,ring,⟨p⟩⟩ := a.realization
    have id := @ProjectedBand.conservation R _ S ring _ _ _ p
    exact ⟨by unfold Matched.prefixCost; grind only,fun p => only_outer_one _ p a.cut⟩

end AH4
