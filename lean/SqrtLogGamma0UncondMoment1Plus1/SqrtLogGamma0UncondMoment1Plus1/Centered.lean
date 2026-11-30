import SqrtLogGamma0UncondMoment1Plus1.Input.Reduction
import SqrtLogGamma0UncondMoment1Plus1.Endpoint

/-- Divisor definition of primality for this standalone standard-library package. -/
def Nat.Prime (p : Nat) : Prop := 2 ≤ p ∧ ∀ d : Nat, d ∣ p → d = 1 ∨ d = p

namespace AO5
open Std Lean.Grind TrackQ TrackQ.Dirichlet Dispersion AH1 AH1.Ledger AH4 AI2
attribute [local instance] Semiring.natCast Ring.intCast

theorem prime_iff (p : Nat) : Nat.Prime p ↔ TrackQ.Prime p := by
  constructor
  · rintro ⟨hp,h⟩
    refine ⟨hp,fun d hd => ?_⟩
    rcases h d.val hd with unit | eqn
    · exact unit
    · have := d.isLt
      omega
  · intro h
    exact ⟨h.1, fun _ => h.divisors⟩

section Fiber
variable {R : Type} [Field R]

/-- Real masks include smooth partitions. The spectral mass already contains mu(ell). -/
def trace (rows : List (InnerPacket R)) (w : Nat → R) : R :=
  (rows.map fun p => w p.ell * p.mass).sum

def selector (q : Nat) (w : Nat → R) : R :=
  divisorSum q fun e _ => muR e * w e

def densityScale (N : Nat) (p : MeanPacket R) : R :=
  let r := p.l*p.m
  let db := p.d*p.b
  p.exterior * (((if db.Coprime r then (r:R) else 0)-(phi r:R))/((r:R)*(phi p.m:R))) *
    rightTransform (p.g/p.d) p.m principalWeight (N:Int)

def baseMean (N : Nat) (p : MeanPacket R) : R :=
  densityScale N p * puncture p.m (sum p.K fun i => p.sample i*(ramInt p.m (-p.k i):R)) p.zeroMode

theorem projected_comb (N : Nat) (p : MeanPacket R) (E : AdditivePhase p.m R) :
    densityScale N p * sum p.m (fun h => if h.Coprime p.m then
      bin E p.K p.sample p.k h - (if h = 0 then p.zeroMode else 0) else 0) = baseMean N p := by
  rw [punctured_projection]
  rfl

def mean (N : Nat) (rows : List (MeanPacket R)) (w : Nat → R) : R :=
  (rows.map fun p => if p.m^16 ≤ N^5 then
    selector (p.l*(p.d.gcd p.m)) w * baseMean N p else 0).sum

def centered (N : Nat) (spec : List (InnerPacket R)) (rows : List (MeanPacket R))
    (w : Nat → R) : R := trace spec w - mean N rows w

theorem selector_split {f g h : Nat → R} (split : ∀ e, f e = g e+h e) (q : Nat) :
    selector q f = selector q g + selector q h := by
  unfold selector divisorSum
  rw [← sum_add]
  apply sum_congr
  intro i _
  by_cases take : 0 < i ∧ i ∣ q <;> simp only [take,ite_false] <;> grind only [split i]

theorem selector_all {q : Nat} (hq : 0 < q) :
    selector (R := R) q (fun _ => 1) = unitSeq q := moebius_mul_one_cast hq

theorem mean_split {f g h : Nat → R} (split : ∀ e, f e = g e+h e)
    (N : Nat) (rows : List (MeanPacket R)) :
    mean N rows f = mean N rows g+mean N rows h := by
  induction rows with
  | nil => simp [mean]; grind only
  | cons p rows ih =>
    unfold mean at *
    simp only [List.map_cons,List.sum_cons]
    by_cases keep : p.m^16 ≤ N^5 <;> simp only [keep,ite_false,ite_true] <;>
      grind only [selector_split split (p.l*(p.d.gcd p.m))]

theorem trace_split {f g h : Nat → R} (split : ∀ e, f e = g e+h e)
    (rows : List (InnerPacket R)) : trace rows f = trace rows g+trace rows h := by
  induction rows with
  | nil => simp [trace]; grind only
  | cons p rows ih =>
    unfold trace at *
    simp only [List.map_cons,List.sum_cons]
    grind only [split p.ell]

theorem full_mean_zero {N : Nat} (rows : List (MeanPacket R))
    (support : ∀ p ∈ rows, p.m^16 ≤ N^5 → 1 < p.l) : mean N rows (fun _ => 1) = 0 := by
  induction rows with
  | nil => rfl
  | cons p rows ih =>
    have tail := ih (fun q h => support q (List.mem_cons_of_mem _ h))
    change (if _ then _ else _) + mean N rows _ = 0
    rw [tail]
    by_cases keep : p.m^16 ≤ N^5
    · have hl := support p (List.mem_cons_self ..) keep
      have large := Nat.le_mul_of_pos_right p.l (Nat.gcd_pos_of_pos_right p.d p.mPos)
      rw [ite_eq_left keep,selector_all (by omega), unitSeq, ite_eq_right (by omega)]
      grind only
    · rw [ite_eq_right keep]; grind only

theorem complement {N : Nat} (rows : List (MeanPacket R)) (w : Nat → R)
    (support : ∀ p ∈ rows, p.m^16 ≤ N^5 → 1 < p.l) :
    mean N rows (fun e => 1-w e) = -mean N rows w := by
  have split := mean_split (f := fun _ => 1) (g := w) (h := fun e => 1-w e)
    (fun _ => by grind only) N rows
  rw [full_mean_zero rows support] at split
  grind only

theorem centered_add {f g h : Nat → R} (split : ∀ e, f e = g e+h e)
    (N : Nat) (spec : List (InnerPacket R)) (rows : List (MeanPacket R)) :
    centered N spec rows f = centered N spec rows g + centered N spec rows h := by
  unfold centered
  rw [trace_split split, mean_split split]
  grind only

def low (B e : Nat) : R := if 0 < e ∧ e < B then 1 else 0

/-- Isolate the full modular group from the other low true levels. -/
theorem level_one {B : Nat} (hB : 1 < B) (N : Nat) (spec : List (InnerPacket R))
    (rows : List (MeanPacket R)) :
    centered N spec rows (low B) = centered N spec rows (fun e => if e = 1 then 1 else 0) +
      centered N spec rows (fun e => if 2 ≤ e ∧ e < B then 1 else 0) := by
  apply centered_add
  intro e
  unfold low
  split <;> split <;> split <;> grind

theorem trace_all (spec : List (InnerPacket R)) :
    trace spec (fun _ => 1) = (spec.map InnerPacket.mass).sum := by
  simp [trace,Semiring.one_mul]

theorem trace_recovery {N : Nat} (spec : List (InnerPacket R)) (rows : List (MeanPacket R))
    (w : Nat → R) (support : ∀ p ∈ rows, p.m^16 ≤ N^5 → 1 < p.l) :
    (spec.map InnerPacket.mass).sum = centered N spec rows w +
      centered N spec rows (fun e => 1-w e) := by
  rw [← centered_add (f := fun _ => 1) (fun e => by grind only)]
  rw [centered,trace_all,full_mean_zero rows support]
  grind only

end Fiber

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R]
  [OrderedRing R] [IsCharP R 0]

/-- The supplied integer B is ceil(L). All selectors, including the denominator
cap, are evaluated on the actual packets. Both endpoint primes are stripped. -/
theorem pair_of_centered {N : Nat} (w : Nat → R) {l : PrimeLog R} {C : TwinProduct R} {x : Target R N}
    (a : Matched x) (rows : List (MeanPacket R)) {cost oc ic ξ : R}
    (size : 6 ≤ N) (even : 2 ∣ N) (physical : PhysicalInput l C x cost)
    (support : ∀ p ∈ rows, p.m^16 ≤ N^5 → 1 < p.l)
    (outer : a.prefixCost ≤ oc) (inner : -ic ≤ centered N a.inner rows (fun e => 1-w e))
    (reserve : stripCap l x.W N + cost + (oc+ic) < ξ*mainTerm C x)
    (margin : -(1-ξ)*mainTerm C x ≤ centered N a.inner rows w) :
    ∃ p₁ p₂ : Nat, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ p₁+p₂=N := by
  have identity := a.traceMatch.trans (trace_recovery a.inner rows w support)
  have collapse := (complete_outer_collapse a).1
  obtain ⟨p,q,_,_,hp,hq,h⟩ := pair_of_signed_split size even physical
    (omitted := highFast x + centered N a.inner rows (fun e => 1-w e))
    (allowance := oc+ic) (by grind only) (by grind only) margin reserve
  exact ⟨p,q,(prime_iff p).2 hp,(prime_iff q).2 hq,h.symm⟩

end AO5
