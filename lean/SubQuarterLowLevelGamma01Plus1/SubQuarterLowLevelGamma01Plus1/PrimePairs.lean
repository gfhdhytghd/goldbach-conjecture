import SubQuarterLowLevelGamma01Plus1.Goldbach
import SubQuarterLowLevelGamma01Plus1.Endpoint
import SubQuarterLowLevelGamma01Plus1.Moments

/-- Standard divisor definition, supplied locally for this Init/Std package. -/
def Nat.Prime (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ d : Nat, d ∣ p → d = 1 ∨ d = p

namespace AM5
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

def high (N : Nat) (p : InnerPacket R) : Bool := decide (N^3 ≤ p.ell^16)

def signedHigh (N n : Nat) : Int :=
  divisorSum n fun ell _ => if N^3 ≤ ell^16 then moebius ell else 0

def signedLow (N n : Nat) : Int :=
  divisorSum n fun ell _ => if ell^16 < N^3 then moebius ell else 0

theorem signed_partition (N : Nat) {n : Nat} (hn : 0 < n) :
    signedHigh N n + signedLow N n = unitSeq n := by
  rw [← moebius_mul_one hn]
  unfold signedHigh signedLow conv divisorSum
  rw [← sum_add]
  apply sum_congr
  intro ell _
  by_cases h : 0 < ell ∧ ell ∣ n <;> by_cases cut : N^3 ≤ ell^16 <;> grind only

/-- The cutoff is evaluated on every divisor in the row. No pre-tag or rounded
root supplied by the caller changes the retained true level or reduced modulus. -/
def packetScale {R : Type} [Field R] (weight : Nat → Int) (N : Nat) (p : MeanPacket R) : R :=
  let r := p.l*p.m
  let db := p.d*p.b
  let density := ((if db.Coprime r then (r:R) else 0) - (phi r:R))/((r:R)*(phi p.m:R))
  p.exterior*(weight (p.l*(p.d.gcd p.m)) : R)*density*
    rightTransform (p.g/p.d) p.m principalWeight (N:Int)

abbrev meanScale {R : Type} [Field R] (N : Nat) (p : MeanPacket R) : R :=
  packetScale (signedHigh N) N p

def term {R : Type} [Field R] (N : Nat) (p : MeanPacket R) : R :=
  meanScale N p * puncture p.m (sum p.K fun i => p.sample i*(ramInt p.m (-p.k i) : R)) p.zeroMode

theorem fourier_term {R : Type} [Field R] (N : Nat) (p : MeanPacket R)
    (E : AdditivePhase p.m R) :
    meanScale N p * sum p.m (fun h => if h.Coprime p.m then
      bin E p.K p.sample p.k h - (if h = 0 then p.zeroMode else 0) else 0) = term N p := by
  rw [punctured_projection]
  rfl

def truncated {R : Type} [Field R] (N : Nat) (rows : List (MeanPacket R)) : R :=
  (rows.map fun p => if p.m^256 ≤ N^49 then term N p else 0).sum

def doubleMean {R : Type} [Field R] (N : Nat) (rows : List (MeanPacket R)) : R :=
  (rows.map (term N)).sum

def lowTerm {R : Type} [Field R] (N : Nat) (p : MeanPacket R) : R :=
  packetScale (signedLow N) N p *
    puncture p.m (sum p.K fun i => p.sample i*(ramInt p.m (-p.k i) : R)) p.zeroMode

def lowTruncated {R : Type} [Field R] (N : Nat) (rows : List (MeanPacket R)) : R :=
  (rows.map fun p => if p.m^256 ≤ N^49 then lowTerm N p else 0).sum

theorem opposite_small_moduli {R : Type} [Field R] (N : Nat) (rows : List (MeanPacket R))
    (support : ∀ p ∈ rows, p.m^256 ≤ N^49 → 1 < p.l) :
    truncated N rows = -lowTruncated N rows := by
  induction rows with
  | nil => simp [truncated,lowTruncated]; grind only
  | cons p rows ih =>
    specialize ih (fun q h => support q (List.mem_cons_of_mem _ h))
    unfold truncated lowTruncated at *
    simp only [List.map_cons,List.sum_cons]
    by_cases keep : p.m^256 ≤ N^49
    · have hl := support p (List.mem_cons_self ..) keep
      have hg : 0 < p.d.gcd p.m := Nat.gcd_pos_of_pos_right _ p.mPos
      have large : 1 < p.l*(p.d.gcd p.m) := by
        have := Nat.le_mul_of_pos_right p.l hg
        omega
      have h := signed_partition N (by omega : 0 < p.l*(p.d.gcd p.m))
      rw [unitSeq,ite_eq_right (by omega)] at h
      have op : signedHigh N (p.l*(p.d.gcd p.m)) = -signedLow N (p.l*(p.d.gcd p.m)) := by omega
      have val : term N p = -lowTerm N p := by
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
    (one : Moments.Within targetCount budget (fun Y i => narrowRidge (x (targetAt Y i))))
    (err : Moments.Within targetCount budget (fun Y i => let n := targetAt Y i
      innerSum (a n).inner (high n) - doubleMean n (rows n))) :
    Moments.Within targetCount budget (fun Y i => let n := targetAt Y i
      innerSum (a n).inner (fun r => !high n r)) ↔
    Moments.Within targetCount budget (fun Y i => let n := targetAt Y i
      doubleMean n (rows n)) := by
  apply Moments.matched_coupling _ one err
  intro Y i _
  let n := targetAt Y i
  have split := (a n).traceMatch.trans (split_inner (a n).inner (high n))
  dsimp only
  grind only

/-- Effective one-target implication using the physical twelve-row ledger,
the level 3/16 and reduced modulus 49/256. -/
theorem pair_at_benchmark {N : Nat} {l : PrimeLog R} {C : TwinProduct R} {x : Target R N}
    (a : Matched x) (rows : List (MeanPacket R)) {cost oc ic κ : R}
    (size : 6 ≤ N) (even : 2 ∣ N) (physical : PhysicalInput l C x cost)
    (outer : a.prefixCost ≤ oc)
    (inner : -ic ≤ innerSum a.inner (high N) - truncated N rows)
    (reserve : stripCap l x.W N + cost + (oc+ic) < κ*mainTerm C x)
    (margin : -(1-κ)*mainTerm C x ≤ innerSum a.inner (fun p => !high N p) + truncated N rows) :
    ∃ p q : Nat, Nat.Prime p ∧ Nat.Prime q ∧ p+q = N := by
  have identity := a.traceMatch.trans (split_inner a.inner (high N))
  have collapse := (complete_outer_collapse a).1
  obtain ⟨p,q,_,_,hp,hq,h⟩ := pair_of_signed_split size even physical
    (omitted := highFast x + innerSum a.inner (high N) - truncated N rows)
    (allowance := oc+ic) (by grind only) (by grind only) margin reserve
  exact ⟨p,q,(prime_iff p).mpr hp,(prime_iff q).mpr hq,h.symm⟩

theorem pair_from_low_level_arithmetic {N : Nat} {l : PrimeLog R} {C : TwinProduct R}
    {x : Target R N} (a : Matched x) (rows : List (MeanPacket R)) {cost oc ic κ : R}
    (size : 6 ≤ N) (even : 2 ∣ N) (physical : PhysicalInput l C x cost)
    (support : ∀ p ∈ rows, p.m^256 ≤ N^49 → 1 < p.l)
    (outer : a.prefixCost ≤ oc)
    (inner : -ic ≤ innerSum a.inner (high N) - truncated N rows)
    (reserve : stripCap l x.W N + cost + (oc+ic) < κ*mainTerm C x)
    (margin : -(1-κ)*mainTerm C x ≤ innerSum a.inner (fun p => !high N p) -
      lowTruncated N rows) :
    ∃ p q : Nat, Nat.Prime p ∧ Nat.Prime q ∧ p+q = N := by
  apply pair_at_benchmark a rows size even physical outer inner reserve
  rw [opposite_small_moduli N rows support]
  grind only

theorem eventual_two_primes (threshold : Nat) (start : 6 ≤ threshold)
    (l : PrimeLog R) (C : TwinProduct R) (x : (n : Nat) → Target R n)
    (a : (n : Nat) → Matched (x n)) (rows : Nat → List (MeanPacket R))
    (cost oc ic : Nat → R) (κ : R)
    (physical : ∀ n, threshold ≤ n → 2 ∣ n → PhysicalInput l C (x n) (cost n))
    (priced : ∀ n, threshold ≤ n → 2 ∣ n → (a n).prefixCost ≤ oc n ∧
      -ic n ≤ innerSum (a n).inner (high n) - truncated n (rows n))
    (reserve : ∀ n, threshold ≤ n → 2 ∣ n →
      stripCap l (x n).W n + cost n + (oc n+ic n) < κ*mainTerm C (x n))
    (margin : ∀ n, threshold ≤ n → 2 ∣ n → -(1-κ)*mainTerm C (x n) ≤
      innerSum (a n).inner (fun p => !high n p) + truncated n (rows n)) :
    ∀ n, threshold ≤ n → 2 ∣ n → ∃ p q : Nat, Nat.Prime p ∧ Nat.Prime q ∧ p+q = n := by
  intro n hn he
  obtain ⟨ho,hi⟩ := priced n hn he
  exact pair_at_benchmark (a n) (rows n) (by omega) he (physical n hn he)
    ho hi (reserve n hn he) (margin n hn he)

end AM5
