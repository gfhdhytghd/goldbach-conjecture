import SqrtLogGamma0UncondMoment1Plus1.Input.Principal
import SqrtLogGamma0UncondMoment1Plus1.Input.Regions
import SqrtLogGamma0UncondMoment1Plus1.Input.Goldbach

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

def innerPrice (cut gap : Rat) (p : InnerPacket R) : Bool :=
  decide (cut ≤ p.logL ∧ Regions.point p.logH p.logA p.logL ≤ 1-gap)

def bothPrices (cut gap : Rat) (p : InnerPacket R) : Bool :=
  innerPrice cut gap p && decide (Regions.rms p.logH p.logA p.logL ≤ 3/4-gap)

def innerSum (rows : List (InnerPacket R)) (keep : InnerPacket R → Bool) :=
  (rows.map (fun p => if keep p then p.mass else 0)).sum

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] [IsCharP R 0] in
theorem split_inner (rows : List (InnerPacket R)) (keep : InnerPacket R → Bool) :
    (rows.map InnerPacket.mass).sum = innerSum rows keep + innerSum rows (fun p => !keep p) := by
  induction rows with
  | nil => simp [innerSum]; grind
  | cons p rows ih =>
    unfold innerSum at *
    simp only [List.map_cons,List.sum_cons]
    by_cases h : keep p = true
    · simp only [h,ite_true,Bool.not_true,Bool.false_eq_true,ite_false]
      grind only
    · have hh : keep p = false := Bool.eq_false_iff.mpr h
      simp only [hh,Bool.false_eq_true,ite_false,Bool.not_false,ite_true]
      grind only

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

theorem strong_binary_goldbach_of_one_tag (N₀ : Nat) (start : 4 ≤ N₀)
    (l : PrimeLog R) (C : TwinProduct R) (x : (n : Nat) → Target R n)
    (a : (n : Nat) → Matched (x n)) (cost prefixPrice : Nat → R) (κ : R)
    (finite : ∀ n, 4 ≤ n → n ≤ N₀ → 2 ∣ n → PrimePair n)
    (physical : ∀ n, N₀ < n → 2 ∣ n → PhysicalInput l C (x n) (cost n))
    (prefixBound : ∀ n, N₀ < n → 2 ∣ n → (a n).prefixCost ≤ prefixPrice n)
    (reserve : ∀ n, N₀ < n → 2 ∣ n →
      stripCap l (x n).W n + cost n + prefixPrice n < κ*mainTerm C (x n))
    (one : ∀ n, N₀ < n → 2 ∣ n → -(1-κ)*mainTerm C (x n) ≤ ((a n).inner.map InnerPacket.mass).sum) :
    ∀ n, 4 ≤ n → 2 ∣ n → PrimePair n := by
  apply strong_binary_goldbach_of_low_retained_ridge N₀ start l C x cost
    (fun n => (a n).prefixCost) prefixPrice κ finite physical
    (fun n _ _ => (complete_outer_collapse (a n)).1) prefixBound reserve
  intro n big even
  rw [(a n).traceMatch]
  exact one n big even

theorem pair_of_inner_margin {N : Nat} {l : PrimeLog R} {C : TwinProduct R} {x : Target R N}
    (a : Matched x) (keep : InnerPacket R → Bool) {cost outerCost innerCost κ : R}
    (hn : 6 ≤ N) (even : 2 ∣ N) (physical : PhysicalInput l C x cost)
    (outerBound : a.prefixCost ≤ outerCost)
    (innerBound : -innerCost ≤ innerSum a.inner keep)
    (reserve : stripCap l x.W N + cost + (outerCost+innerCost) < κ*mainTerm C x)
    (margin : -(1-κ)*mainTerm C x ≤ innerSum a.inner (fun p => !keep p)) : PrimePair N := by
  have outer := (complete_outer_collapse a).1
  have split := a.traceMatch.trans (split_inner a.inner keep)
  apply pair_of_signed_split hn even physical
    (omitted := highFast x + innerSum a.inner keep) (allowance := outerCost+innerCost)
    _ _ margin reserve <;> grind only

theorem strong_binary_goldbach_of_congruence_region (N₀ : Nat) (start : 4 ≤ N₀)
    (l : PrimeLog R) (C : TwinProduct R) (x : (n : Nat) → Target R n)
    (a : (n : Nat) → Matched (x n)) (cost outerCost innerCost : Nat → R) (κ : R)
    (cut gap : Rat) (finite : ∀ n, 4 ≤ n → n ≤ N₀ → 2 ∣ n → PrimePair n)
    (physical : ∀ n, N₀ < n → 2 ∣ n → PhysicalInput l C (x n) (cost n))
    (bounds : ∀ n, N₀ < n → 2 ∣ n → (a n).prefixCost ≤ outerCost n ∧
      -innerCost n ≤ innerSum (a n).inner (innerPrice cut gap))
    (reserve : ∀ n, N₀ < n → 2 ∣ n →
      stripCap l (x n).W n + cost n + (outerCost n+innerCost n) < κ*mainTerm C (x n))
    (margin : ∀ n, N₀ < n → 2 ∣ n → -(1-κ)*mainTerm C (x n) ≤
      innerSum (a n).inner (fun p => !innerPrice cut gap p)) :
    ∀ n, 4 ≤ n → 2 ∣ n → PrimePair n := by
  intro n four even
  by_cases small : n ≤ N₀
  · exact finite n four small even
  · have big : N₀ < n := by omega
    have h := bounds n big even
    exact pair_of_inner_margin (a n) _ (by omega) even (physical n big even)
      h.1 h.2 (reserve n big even) (margin n big even)

omit [IsCharP R 0] in
/-- Compare three actual target arrays. This permits destructive interference. -/
theorem residual_energy {I J K L : Nat} (all one high pref priced residual : Nat → R)
    (whole : Frame I J all) (outer : Frame I K pref) (inner : Frame I L priced)
    (h₁ : ∀ i < I, all i = one i + high i) (h₂ : ∀ i < I, high i = -pref i)
    (h₃ : ∀ i < I, one i = residual i + priced i) :
    energy I one ≤ 2*(whole.budget+outer.budget) ∧
    energy I residual ≤ 4*(whole.budget+outer.budget)+2*inner.budget := by
  have h := (decoupled_bessel h₁ h₂ whole outer).2
  have e := low_energy h₃
  have p := inner.bound
  constructor <;> grind only

/-- Count missing prime pairs using the separate frame of the exact doubly priced rows. -/
theorem exceptional_genuine_pairs (first I J K L : Nat) (start : 3 ≤ first)
    (l : PrimeLog R) (C : TwinProduct R) (x : (n : Nat) → Target R n)
    (a : (n : Nat) → Matched (x n)) (cost oc ic : Nat → R)
    (κ threshold : R) (pos : 0 ≤ threshold) (cut gap : Rat)
    (full : Nat → R) (whole : Frame I J full)
    (outer : Frame I K (fun i => (a (2*(first+i))).prefixCost))
    (inner : Frame I L (fun i => innerSum (a (2*(first+i))).inner (bothPrices cut gap)))
    (matchFull : ∀ i < I, let y := x (2*(first+i)); full i = narrowRidge y + highFast y)
    (physical : ∀ i < I, let n := 2*(first+i); PhysicalInput l C (x n) (cost n))
    (bounds : ∀ i < I, let n := 2*(first+i); (a n).prefixCost ≤ oc n ∧
      -ic n ≤ innerSum (a n).inner (bothPrices cut gap))
    (reserve : ∀ i < I, let n := 2*(first+i)
      stripCap l (x n).W n + cost n + (oc n+ic n) < κ*mainTerm C (x n))
    (thresholdBound : ∀ i < I, threshold ≤ (1-κ)*mainTerm C (x (2*(first+i)))) :
    (countWhere I (fun i => ¬ PrimePair (2*(first+i))) : R)*threshold^2 ≤
      4*(whole.budget+outer.budget)+2*inner.budget := by
  let remn := fun i => innerSum (a (2*(first+i))).inner (fun p => !bothPrices cut gap p)
  have energyBound := (residual_energy full _ _ _ _ remn whole outer inner matchFull
    (fun i _ => (complete_outer_collapse (a (2*(first+i)))).1)
    (fun i _ => (a (2*(first+i))).traceMatch.trans
      ((split_inner _ _).trans (Lean.Grind.AddCommMonoid.add_comm ..)))).2
  apply Std.le_trans _ energyBound
  apply count_negative I remn _ threshold pos
  intro i hi missing
  have b := bounds i hi
  have avoid : ¬ (-(1-κ)*mainTerm C (x (2*(first+i))) ≤ remn i) := by
    intro margin
    exact missing (pair_of_inner_margin _ _ (by omega) (Nat.dvd_mul_right ..) (physical i hi)
      b.1 b.2 (reserve i hi) margin)
  have th := thresholdBound i hi
  grind only

/-- One real, numerator-summed term of the double principal correction.
weight includes the integrated mean multiplier coefficient. -/
structure MeanRow (R : Type) where
  ell : Nat
  q : Nat
  m : Nat
  t : Nat
  w : Nat
  wDiv : w ∣ t
  wUnit : w.Coprime m
  modulusPos : 0 < m ∧ 0 < t
  conductorCut : ell*(t*m) ≤ q
  weight : R

def MeanRow.den (r : MeanRow R) := (r.t/r.w)*r.m

omit [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] [IsCharP R 0] in
theorem MeanRow.den_bound (r : MeanRow R) : r.ell*r.den ≤ r.q :=
  Nat.le_trans (Nat.mul_le_mul_left r.ell (Nat.mul_le_mul_right r.m (Nat.div_le_self ..))) r.conductorCut

def doublePrincipal (N : Nat) (rows : List (MeanRow R)) : R :=
  (rows.map fun r => r.weight * muR r.den * (ramInt r.den (N : Int) : R) / (phi r.den : R)).sum

/-- With a matched effective error budget, only the low true-level spectral sum
appears in the margin together with an explicitly evaluated arithmetic sum. -/
theorem strong_binary_goldbach_of_low_conductor (N₀ : Nat) (start : 4 ≤ N₀)
    (l : PrimeLog R) (C : TwinProduct R) (x : (n : Nat) → Target R n)
    (a : (n : Nat) → Matched (x n)) (arith : Nat → List (MeanRow R))
    (cut : Nat → Nat) (cost oc ic : Nat → R) (κ : R)
    (finite : ∀ n, 4 ≤ n → n ≤ N₀ → 2 ∣ n → PrimePair n)
    (physical : ∀ n, N₀ < n → 2 ∣ n → PhysicalInput l C (x n) (cost n))
    (bounds : ∀ n, N₀ < n → 2 ∣ n → (a n).prefixCost ≤ oc n ∧
      -ic n ≤ innerSum (a n).inner (fun p => decide (cut n ≤ p.ell)) - doublePrincipal n (arith n))
    (reserve : ∀ n, N₀ < n → 2 ∣ n →
      stripCap l (x n).W n + cost n + (oc n+ic n) < κ*mainTerm C (x n))
    (margin : ∀ n, N₀ < n → 2 ∣ n → -(1-κ)*mainTerm C (x n) ≤
      innerSum (a n).inner (fun p => !decide (cut n ≤ p.ell)) + doublePrincipal n (arith n)) :
    ∀ n, 4 ≤ n → 2 ∣ n → PrimePair n := by
  intro n four even
  by_cases small : n ≤ N₀
  · exact finite n four small even
  · have big : N₀ < n := by omega
    have outer := (complete_outer_collapse (a n)).1
    have ab := bounds n big even
    let keep := fun (p : InnerPacket R) => decide (cut n ≤ p.ell)
    have split := (a n).traceMatch.trans (split_inner (a n).inner keep)
    apply pair_of_signed_split (by omega) even (physical n big even)
      (omitted := highFast (x n) + innerSum (a n).inner keep - doublePrincipal n (arith n))
      _ _ (margin n big even) (reserve n big even) <;> grind only

end AH4
