import LogLevelGamma0Moment1Plus1.Goldbach
import LogLevelGamma0Moment1Plus1.Endpoint
import LogLevelGamma0Moment1Plus1.Moments

/-- Standard divisor definition, supplied locally for this Init/Std package. -/
def Nat.Prime (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ d : Nat, d ∣ p → d = 1 ∨ d = p

namespace AN5
open Std Lean.Grind TrackQ TrackQ.Dirichlet Dispersion AH1 AH1.Ledger AH4 AI2
attribute [local instance] Semiring.natCast Ring.intCast

theorem prime_iff (p : Nat) : Nat.Prime p ↔ TrackQ.Prime p := by
  constructor
  · rintro ⟨size,h⟩
    refine ⟨size,fun d hd => ?_⟩
    rcases h d.val hd with one | eqn
    · exact one
    · have := d.isLt
      omega
  · intro h
    exact ⟨h.1,fun _ => h.divisors⟩

structure Cuts where
  levelNum : Nat
  levelDen : Nat
  modNum : Nat
  modDen : Nat

def sixteenth : Cuts := ⟨1, 16, 25, 128⟩
def thirtySecond : Cuts := ⟨1, 32, 53, 256⟩

variable (c : Cuts)

def high (N : Nat) (p : InnerPacket R) : Bool := decide (N^c.levelNum ≤ p.ell^c.levelDen)

def signedHigh (N n : Nat) : Int :=
  divisorSum n fun ell _ => if N^c.levelNum ≤ ell^c.levelDen then moebius ell else 0

def signedLow (N n : Nat) : Int :=
  divisorSum n fun ell _ => if ell^c.levelDen < N^c.levelNum then moebius ell else 0

theorem signed_partition (N : Nat) {n : Nat} (hn : 0 < n) :
    signedHigh c N n + signedLow c N n = unitSeq n := by
  rw [← moebius_mul_one hn]
  unfold signedHigh signedLow conv divisorSum
  rw [← sum_add]
  apply sum_congr
  intro ell _
  by_cases h : 0 < ell ∧ ell ∣ n <;> by_cases cut : N^c.levelNum ≤ ell^c.levelDen <;> grind only

/-- The cutoff is evaluated on every divisor in the row. No pre-tag or rounded
root supplied by the caller changes the retained true level or reduced modulus. -/
def packetScale {R : Type} [Field R] (weight : Nat → Int) (N : Nat) (p : MeanPacket R) : R :=
  let r := p.l*p.m
  let db := p.d*p.b
  let density := ((if db.Coprime r then (r:R) else 0) - (phi r:R))/((r:R)*(phi p.m:R))
  p.exterior*(weight (p.l*(p.d.gcd p.m)) : R)*density*
    rightTransform (p.g/p.d) p.m principalWeight (N:Int)

abbrev meanScale {R : Type} [Field R] (N : Nat) (p : MeanPacket R) : R :=
  packetScale (signedHigh c N) N p

def term {R : Type} [Field R] (N : Nat) (p : MeanPacket R) : R :=
  meanScale c N p * puncture p.m (sum p.K fun i => p.sample i*(ramInt p.m (-p.k i) : R)) p.zeroMode

theorem fourier_term {R : Type} [Field R] (N : Nat) (p : MeanPacket R)
    (E : AdditivePhase p.m R) :
    meanScale c N p * sum p.m (fun h => if h.Coprime p.m then
      bin E p.K p.sample p.k h - (if h = 0 then p.zeroMode else 0) else 0) = term c N p := by
  rw [punctured_projection]
  rfl

def truncated {R : Type} [Field R] (N : Nat) (rows : List (MeanPacket R)) : R :=
  (rows.map fun p => if p.m^c.modDen ≤ N^c.modNum then term c N p else 0).sum

def doubleMean {R : Type} [Field R] (N : Nat) (rows : List (MeanPacket R)) : R :=
  (rows.map (term c N)).sum

def lowTerm {R : Type} [Field R] (N : Nat) (p : MeanPacket R) : R :=
  packetScale (signedLow c N) N p *
    puncture p.m (sum p.K fun i => p.sample i*(ramInt p.m (-p.k i) : R)) p.zeroMode

def lowTruncated {R : Type} [Field R] (N : Nat) (rows : List (MeanPacket R)) : R :=
  (rows.map fun p => if p.m^c.modDen ≤ N^c.modNum then lowTerm c N p else 0).sum

theorem opposite_small_moduli {R : Type} [Field R] (N : Nat) (rows : List (MeanPacket R))
    (support : ∀ p ∈ rows, p.m^c.modDen ≤ N^c.modNum → 1 < p.l) :
    truncated c N rows = -lowTruncated c N rows := by
  induction rows with
  | nil => simp [truncated,lowTruncated]; grind only
  | cons p rows ih =>
    specialize ih (fun q h => support q (List.mem_cons_of_mem _ h))
    unfold truncated lowTruncated at *
    simp only [List.map_cons,List.sum_cons]
    by_cases keep : p.m^c.modDen ≤ N^c.modNum
    · have hl := support p (List.mem_cons_self ..) keep
      have hg : 0 < p.d.gcd p.m := Nat.gcd_pos_of_pos_right _ p.mPos
      have large : 1 < p.l*(p.d.gcd p.m) := by
        have := Nat.le_mul_of_pos_right p.l hg
        omega
      have h := signed_partition c N (by omega : 0 < p.l*(p.d.gcd p.m))
      rw [unitSeq,ite_eq_right (by omega)] at h
      have op : signedHigh c N (p.l*(p.d.gcd p.m)) = -signedLow c N (p.l*(p.d.gcd p.m)) := by omega
      have val : term c N p = -lowTerm c N p := by
        simp only [term,meanScale,lowTerm,packetScale,op,Ring.intCast_neg,Ring.mul_neg,Ring.neg_mul]
      simp only [keep,ite_true,val,ih]
      grind only
    · simp only [keep,ite_false]
      grind only

def targetAt (Y i : Nat) := 2*((Y+1)/2+i)
def targetCount (Y : Nat) := Y+1-(Y+1)/2

theorem target_index (Y N : Nat) :
    (Y ≤ N ∧ N ≤ 2*Y ∧ 2 ∣ N) ↔ ∃ i < targetCount Y, N = targetAt Y i := by
  unfold targetAt targetCount
  constructor
  · rintro ⟨_,_,j,h⟩
    exact ⟨j-(Y+1)/2,by omega,by omega⟩
  · rintro ⟨i,_,rfl⟩
    omega

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R]
  [OrderedRing R] [IsCharP R 0]

omit [IsCharP R 0] in
/-- Two independently priced arrays in the matched ledger imply a two-way
energy transfer for the actual low packets and their full double mean. -/
theorem packet_moment_iff (x : (n : Nat) → Target R n) (a : (n : Nat) → Matched (x n))
    (rows : Nat → List (MeanPacket R)) (budget : Nat → R)
    (one : AM5.Moments.Within targetCount budget (fun Y i => narrowRidge (x (targetAt Y i))))
    (err : AM5.Moments.Within targetCount budget (fun Y i => let n := targetAt Y i
      innerSum (a n).inner (high c n) - doubleMean c n (rows n))) :
    AM5.Moments.Within targetCount budget (fun Y i => let n := targetAt Y i
      innerSum (a n).inner (fun r => !high c n r)) ↔
    AM5.Moments.Within targetCount budget (fun Y i => let n := targetAt Y i
      doubleMean c n (rows n)) := by
  apply AM5.Moments.matched_coupling _ one err
  intro Y i _
  let n := targetAt Y i
  have split := (a n).traceMatch.trans (split_inner (a n).inner (high c n))
  dsimp only
  grind only

/-- Effective one-target implication using the physical twelve-row ledger,
a rational true-level cut and a rational reduced-modulus cap. -/
theorem pair_at_cut {N : Nat} {l : PrimeLog R} {C : TwinProduct R} {x : Target R N}
    (a : Matched x) (rows : List (MeanPacket R)) {cost oc ic κ : R}
    (size : 6 ≤ N) (even : 2 ∣ N) (physical : PhysicalInput l C x cost)
    (outer : a.prefixCost ≤ oc)
    (inner : -ic ≤ innerSum a.inner (high c N) - truncated c N rows)
    (reserve : stripCap l x.W N + cost + (oc+ic) < κ*mainTerm C x)
    (margin : -(1-κ)*mainTerm C x ≤ innerSum a.inner (fun p => !high c N p) + truncated c N rows) :
    ∃ p q : Nat, Nat.Prime p ∧ Nat.Prime q ∧ p+q = N := by
  have identity := a.traceMatch.trans (split_inner a.inner (high c N))
  have collapse := (complete_outer_collapse a).1
  obtain ⟨p,q,_,_,hp,hq,h⟩ := pair_of_signed_split size even physical
    (omitted := highFast x + innerSum a.inner (high c N) - truncated c N rows)
    (allowance := oc+ic) (by grind only) (by grind only) margin reserve
  exact ⟨p,q,(prime_iff p).mpr hp,(prime_iff q).mpr hq,h.symm⟩

theorem pair_from_low_level_arithmetic {N : Nat} {l : PrimeLog R} {C : TwinProduct R}
    {x : Target R N} (a : Matched x) (rows : List (MeanPacket R)) {cost oc ic κ : R}
    (size : 6 ≤ N) (even : 2 ∣ N) (physical : PhysicalInput l C x cost)
    (support : ∀ p ∈ rows, p.m^c.modDen ≤ N^c.modNum → 1 < p.l)
    (outer : a.prefixCost ≤ oc)
    (inner : -ic ≤ innerSum a.inner (high c N) - truncated c N rows)
    (reserve : stripCap l x.W N + cost + (oc+ic) < κ*mainTerm C x)
    (margin : -(1-κ)*mainTerm C x ≤ innerSum a.inner (fun p => !high c N p) -
      lowTruncated c N rows) :
    ∃ p q : Nat, Nat.Prime p ∧ Nat.Prime q ∧ p+q = N := by
  apply pair_at_cut c a rows size even physical outer inner reserve
  rw [opposite_small_moduli c N rows support]
  grind only

theorem eventual_two_primes (threshold : Nat) (start : 6 ≤ threshold)
    (l : PrimeLog R) (C : TwinProduct R) (x : (n : Nat) → Target R n)
    (a : (n : Nat) → Matched (x n)) (rows : Nat → List (MeanPacket R))
    (cost oc ic : Nat → R) (κ : R)
    (physical : ∀ n, threshold ≤ n → 2 ∣ n → PhysicalInput l C (x n) (cost n))
    (priced : ∀ n, threshold ≤ n → 2 ∣ n → (a n).prefixCost ≤ oc n ∧
      -ic n ≤ innerSum (a n).inner (high c n) - truncated c n (rows n))
    (reserve : ∀ n, threshold ≤ n → 2 ∣ n →
      stripCap l (x n).W n + cost n + (oc n+ic n) < κ*mainTerm C (x n))
    (margin : ∀ n, threshold ≤ n → 2 ∣ n → -(1-κ)*mainTerm C (x n) ≤
      innerSum (a n).inner (fun p => !high c n p) + truncated c n (rows n)) :
    ∀ n, threshold ≤ n → 2 ∣ n → ∃ p q : Nat, Nat.Prime p ∧ Nat.Prime q ∧ p+q = n := by
  intro n hn he
  obtain ⟨ho,hi⟩ := priced n hn he
  exact pair_at_cut c (a n) (rows n) (by omega) he (physical n hn he)
    ho hi (reserve n hn he) (margin n hn he)

theorem sixteenth_selectors {R : Type} (p : InnerPacket R) (N : Nat) :
    high sixteenth N p = decide (N ≤ p.ell^16) := by simp [high,sixteenth]

theorem eventual_low (threshold : Nat) (start : 6 ≤ threshold)
    (l : PrimeLog R) (C : TwinProduct R) (x : (n : Nat) → Target R n)
    (a : (n : Nat) → Matched (x n)) (rows : Nat → List (MeanPacket R))
    (cost oc ic : Nat → R) (κ : R)
    (physical : ∀ n, threshold ≤ n → 2 ∣ n → PhysicalInput l C (x n) (cost n))
    (support : ∀ n, threshold ≤ n → 2 ∣ n → ∀ q ∈ rows n, q.m^c.modDen ≤ n^c.modNum → 1 < q.l)
    (priced : ∀ n, threshold ≤ n → 2 ∣ n → (a n).prefixCost ≤ oc n ∧
      -ic n ≤ innerSum (a n).inner (high c n) - truncated c n (rows n))
    (reserve : ∀ n, threshold ≤ n → 2 ∣ n →
      stripCap l (x n).W n + cost n + (oc n+ic n) < κ*mainTerm C (x n))
    (margin : ∀ n, threshold ≤ n → 2 ∣ n → -(1-κ)*mainTerm C (x n) ≤
      innerSum (a n).inner (fun q => !high c n q) - lowTruncated c n (rows n)) :
    ∀ n, threshold ≤ n → 2 ∣ n → ∃ p q : Nat, Nat.Prime p ∧ Nat.Prime q ∧ p+q = n := by
  intro n hn he
  obtain ⟨ho,hi⟩ := priced n hn he
  exact pair_from_low_level_arithmetic c (a n) (rows n) (by omega) he (physical n hn he)
    (support n hn he) ho hi (reserve n hn he) (margin n hn he)

/-- The complete pointwise implication at ell^16 < N and m^128 ≤ N^25. -/
abbrev eventual_sixteenth := eventual_low (R := R) sixteenth
/-- A strictly smaller power, ell^32 < N and m^256 ≤ N^53. -/
abbrev eventual_thirtySecond := eventual_low (R := R) thirtySecond

theorem thirtySecond_selectors {S : Type} (r : InnerPacket S) (N : Nat) :
    high thirtySecond N r = decide (N ≤ r.ell^32) := by simp [high,thirtySecond]

end AN5
