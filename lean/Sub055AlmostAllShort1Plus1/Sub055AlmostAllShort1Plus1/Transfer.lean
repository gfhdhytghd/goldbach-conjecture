import Sub055AlmostAllShort1Plus1.Reflection
import Sub055AlmostAllShort1Plus1.Buchstab
import Sub055AlmostAllShort1Plus1.Wheel.Transfer
import Sub055AlmostAllShort1Plus1.Wheel.LocalDensity

namespace Sub055AlmostAllShort1Plus1
open Wheel

def convOn (xs : List Nat) (n : Nat) (f g : Nat → Rat) : Rat :=
  sumOn xs fun p => if p ≤ n then f (n-p)*g p else 0

def conv (Y n : Nat) := convOn (List.range' (Y+1) Y) n

theorem vector_identity (xs : List Nat) (n : Nat) (a e s t : Nat → Rat) :
    convOn xs n (fun q => a q-e q) s - convOn xs n (fun q => a q+e q) t =
    convOn xs n a (fun p => s p-t p) - convOn xs n e (fun p => s p+t p) := by
  induction xs with
  | nil => simp [convOn]
  | cons p ps ih =>
    simp only [convOn,scons] at *
    by_cases h : p ≤ n <;> simp only [h,ite_true,ite_false] <;> grind

theorem vector_lower (xs : List Nat) (n : Nat) (a e b s t : Nat → Rat)
    (ha : ∀ q, 0 ≤ a q) (he : ∀ q, 0 ≤ e q) (hs : ∀ p, 0 ≤ s p)
    (ht : ∀ p, 0 ≤ t p) (hb : ∀ p, s p-t p ≤ b p) :
    convOn xs n (fun q => a q-e q) s - convOn xs n (fun q => a q+e q) t ≤ convOn xs n a b := by
  rw [vector_identity]
  have cmp : convOn xs n a (fun p => s p-t p) ≤ convOn xs n a b := by
    apply sle; intro p _
    by_cases h : p ≤ n
    · simp only [h,ite_true]
      exact Rat.mul_le_mul_of_nonneg_left (hb p) (ha _)
    · simp [h]
  have nn : 0 ≤ convOn xs n e (fun p => s p+t p) := by
    apply snonneg; intro p _
    by_cases h : p ≤ n
    · simp only [h,ite_true]
      exact Rat.mul_nonneg (he _) (by have := hs p; have := ht p; grind)
    · simp [h]
  grind

/-- Transpose a nonnegative short-prime deficit across long-prime columns. -/
theorem block_defect (ns ps : List Nat) (long : Nat → Nat → Rat) (loss : Nat → Rat)
    (cap : Rat) (hl : ∀ p ∈ ps, 0 ≤ loss p)
    (hc : ∀ p ∈ ps, sumOn ns (fun n => long n p) ≤ cap) :
    sumOn ns (fun n => sumOn ps (fun p => loss p * long n p)) ≤ cap*sumOn ps loss := by
  rw [sswap,← smul]
  apply sle
  intro p hp
  rw [smul]
  have bound := Rat.mul_le_mul_of_nonneg_left (hc p hp) (hl p hp)
  grind

def primeWeight (w : Nat → Rat) (n : Nat) : Rat := if n.Prime then w n else 0

private theorem pair_cap_on (xs : List Nat) (n : Nat) (w u : Nat → Rat) (M : Rat)
    (hw : ∀ q, 0 ≤ w q ∧ w q ≤ M) (hu : ∀ p, 0 ≤ u p ∧ u p ≤ M) :
    convOn xs n (primeWeight w) (primeWeight u) ≤
      M^2*((xs.filter (fun p => decide (p ≤ n ∧ p.Prime ∧ (n-p).Prime))).length:Rat) := by
  have hM : 0 ≤ M := Rat.le_trans (hw 0).1 (hw 0).2
  induction xs with
  | nil => simp [convOn]
  | cons p xs ih =>
    have bound := Rat.le_trans (Rat.mul_le_mul_of_nonneg_right (hw (n-p)).2 (hu p).1)
      (Rat.mul_le_mul_of_nonneg_left (hu p).2 hM)
    by_cases h : p ≤ n <;> by_cases a : p.Prime <;> by_cases b : (n-p).Prime <;>
      simp [convOn,primeWeight,h,a,b] at * <;> grind

theorem pair_cap (Y n : Nat) (w u : Nat → Rat) (M : Rat)
    (hw : ∀ q, 0 ≤ w q ∧ w q ≤ M) (hu : ∀ p, 0 ≤ u p ∧ u p ≤ M) :
    conv Y n (primeWeight w) (primeWeight u) ≤ M^2*((primeSummands Y n).length:Rat) :=
  pair_cap_on _ n w u M hw hu

private theorem sum_indicator (xs : List Nat) (pred : Nat → Bool) :
    sumOn xs (fun n => (if pred n then 1 else 0 : Rat)) = ((xs.filter pred).length:Rat) := by
  induction xs with
  | nil => simp
  | cons n xs ih => cases e : pred n <;> simp [e,ih] <;> grind

/-- Paley–Zygmund in the form needed for a signed vector coefficient V dominated
by the representation count r. Rich targets satisfy the bound for V itself. -/
theorem signed_rich (xs : List Nat) (V r : Nat → Rat) {B t : Rat} (hB : 0 < B) (ht : 0 < t)
    (cap : ∀ n ∈ xs, V n ≤ r n) (first : 2*t*(xs.length:Rat) ≤ sumOn xs V)
    (second : sumOn xs (fun n => r n*r n) ≤ B*t^2*(xs.length:Rat)) :
    (xs.length:Rat) ≤ B*((xs.filter (fun n => decide (t ≤ V n))).length:Rat) := by
  let hit := fun n => decide (t ≤ V n)
  let K := B*t
  have kp : 0 < K := Rat.mul_pos hB ht
  have kk : 0 ≤ K*K := Rat.mul_nonneg (Rat.le_of_lt kp) (Rat.le_of_lt kp)
  have kt : 0 ≤ 2*K*t := by have := Rat.mul_pos kp ht; grind
  have one (n : Nat) (hn : n ∈ xs) : 2*K*V n ≤ 2*K*t + (r n*r n + K^2*(if hit n then 1 else 0)) := by
    by_cases h : t ≤ V n
    · have square := Lean.Grind.OrderedRing.sq_nonneg (a:=r n-K)
      have hcap := Rat.mul_le_mul_of_nonneg_left (cap n hn) (show 0 ≤ 2*K by grind)
      simp [hit,h]; grind
    · have hlt := Rat.mul_le_mul_of_nonneg_left (show V n≤t by grind) (show 0 ≤ 2*K by grind)
      have square := Lean.Grind.OrderedRing.sq_nonneg (a:=r n)
      simp [hit,h]; grind
  have tot := sle one
  rw [smul,sadd,sconst,sadd,smul,sum_indicator] at tot
  have lo := Rat.mul_le_mul_of_nonneg_left first (show 0 ≤ 2*K by grind)
  have pos : 0 < B*t^2 := Rat.mul_pos hB (by simpa [Rat.pow_succ] using Rat.mul_pos ht ht)
  apply Rat.le_of_mul_le_mul_left (c:=B*t^2) _ pos
  dsimp [hit,K] at *
  grind

/-- Finite progression concentration, a Fourier comparison outside its own
exceptional list, and extraction of distinct ordinary primes in the dyadic range.
D is the absolute multiplicity loss and M bounds each logarithmic prime weight. -/
theorem wheel_to_pairs (ps : Factors) (rows : List Factors) (xs : List Nat) (mass : Nat → Rat)
    (t start count m Y : Nat) (d delta C norm S D M err : Rat)
    (wp : 0<ps.prod) (st : start%ps.prod=t%ps.prod) (unit : ∀ i∈xs, unitAt ps i=true)
    (fam : Family ps.prod rows) (sand : Sandwich ps t rows xs mass norm delta C)
    (ng : 0<((good ps t).length:Rat)) (sc : S*norm=normalizer ps) (singular : 1≤S)
    (hd : 0≤d) (margin : 2*d≤delta)
    (w u e s v : Nat → Rat) (hw : ∀ q, 0 ≤ w q ∧ w q ≤ M)
    (hu : ∀ p, 0 ≤ u p ∧ u p ≤ M) (he : ∀ q, 0 ≤ e q) (hs : ∀ p, 0 ≤ s p)
    (hv : ∀ p, 0 ≤ v p) (hb : ∀ p, s p-v p ≤ primeWeight u p) (fourierBad : List Nat)
    (cmp : ∀ n ∈ samples start ps.prod count, n ∉ fourierBad →
      (Y:Rat)*star ps rows xs mass n-err ≤
        conv Y n (fun q => primeWeight w q-e q) s - conv Y n (fun q => primeWeight w q+e q) v)
    (hD : 0 ≤ D) (level : (Y:Rat) ≤ D*((Y:Rat)*d-err)) :
    ∃ bad : List Nat, (bad.length:Rat)*d^(2*m) ≤ momentBudget rows (rowCap C) count (2*m) ∧
      ∀ n ∈ samples start ps.prod count, n ∉ bad → n ∉ fourierBad →
      ∃ qs : List Nat, qs.Nodup ∧ (Y:Rat) ≤ D*M^2*(qs.length:Rat) ∧
        ∀ p ∈ qs, Y < p ∧ p ≤ 2*Y ∧ ∃ q, Nat.Prime p ∧ Nat.Prime q ∧ p+q=n := by
  obtain ⟨bad,budget,base⟩ := progression_transfer ps rows xs mass t start count m d delta C norm S
    wp st unit fam sand ng sc singular hd margin
  refine ⟨bad,budget,?_⟩
  intro n hn pass other
  have hmodel := Rat.mul_le_mul_of_nonneg_left (base n hn pass) (show 0 ≤ (Y:Rat) by grind)
  have lower := cmp n hn other
  have pos (q : Nat) : 0 ≤ primeWeight w q := by
    unfold primeWeight; split
    · exact (hw q).1
    · decide
  have vec := vector_lower (List.range' (Y+1) Y) n (primeWeight w) e (primeWeight u) s v pos he hs hv hb
  have upper := pair_cap Y n w u M hw hu
  change conv Y n _ _ - conv Y n _ _ ≤ conv Y n _ _ at vec
  have chosen : (Y:Rat)*d-err ≤ M^2*((primeSummands Y n).length:Rat) := by grind
  have bound := Rat.mul_le_mul_of_nonneg_left chosen hD
  exact ⟨primeSummands Y n,primeSummands_nodup _ _,by grind,fun _ hp => mem_primeSummands.mp hp⟩

def rawPrimeLoss (z p : Nat) : Rat :=
  primeWeight (fun _ => 1) p - (Buchstab.raw z p : Rat)

private theorem raw_le_one (z p : Nat) :
    (Buchstab.raw z p : Rat) ≤ primeWeight (fun _ => 1) p := by
  have raw := Rat.intCast_le_intCast.mpr (Buchstab.minorant z p)
  by_cases pp : p.Prime <;> simpa [primeWeight,pp] using raw

theorem loss_nonneg (z p : Nat) : 0 ≤ rawPrimeLoss z p := by
  have := raw_le_one z p
  unfold rawPrimeLoss; grind only

def squareOn (long : Nat → Bool) (q : Nat) : Rat :=
  if long q ∧ q.sqrt.Prime ∧ q.sqrt*q.sqrt=q then 1 else 0

def vectorBuchstab (Y z : Nat) (scale : Rat) (long : Nat → Bool) (n : Nat) : Rat :=
  let a := primeWeight (fun q => if long q then 1 else 0)
  let e := squareOn long
  let t := fun p => 1-scale*(Buchstab.raw z p : Rat)
  conv Y n (fun q => a q-e q) (fun _ => 1) - conv Y n (fun q => a q+e q) t

private theorem long_in_unit (long : Nat → Bool) (q : Nat) :
    0 ≤ (if long q then 1 else 0 : Rat) ∧ (if long q then 1 else 0 : Rat) ≤ 1 := by
  cases h : long q <;> decide

theorem actual_vector_cap (Y z n : Nat) (long : Nat → Bool) {scale : Rat}
    (lo : 0 ≤ scale) (hi : scale ≤ 1) :
    vectorBuchstab Y z scale long n ≤ ((primeSummands Y n).length : Rat) := by
  let w := fun q => (if long q then 1 else 0 : Rat)
  let b := primeWeight (fun _ => 1)
  let t := fun p => 1-scale*(Buchstab.raw z p : Rat)
  have one (p : Nat) : 0 ≤ b p ∧ b p ≤ 1 := by
    unfold b primeWeight; split <;> grind only
  have minor (p : Nat) : scale*(Buchstab.raw z p : Rat) ≤ b p :=
    Rat.le_trans (Rat.mul_le_mul_of_nonneg_left (raw_le_one z p) lo)
      (by have := Rat.mul_le_mul_of_nonneg_right hi (one p).1; grind only)
  have vt (p : Nat) : 0 ≤ t p := by have := minor p; have := (one p).2; dsimp [t]; grind only
  have ha (q : Nat) : 0 ≤ primeWeight w q := by
    unfold primeWeight; split
    · exact (long_in_unit long q).1
    · decide
  have he (q : Nat) : 0 ≤ squareOn long q := by unfold squareOn; split <;> decide
  have vec := vector_lower (List.range' (Y+1) Y) n (primeWeight w) (squareOn long)
    b (fun _ => 1) t ha he (fun _ => by decide) vt (fun p => by
      have := minor p; dsimp [t]; grind only)
  have cap := pair_cap Y n w (fun _ => 1) 1 (long_in_unit long) (fun _ => by decide)
  apply Rat.le_trans vec
  simpa [conv,b,Rat.pow_succ] using cap

/-- This specialization uses the actual divisor-sieved coefficient and actual
prime-square error term. A large signed row supplies the stated prime witnesses. -/
theorem signed_buchstab_block {U H Y z C : Nat} (long : Nat → Bool) (scale B : Rat)
    (lo : 0 ≤ scale) (hi : scale ≤ 1) (hb : 0 < B)
    (first : 2*(countLevel U H Y C:Rat)*((evenTargets U H).length:Rat) ≤
      sumOn (evenTargets U H) (vectorBuchstab Y z scale long))
    (second : sumOn (evenTargets U H) (fun n => ((primeSummands Y n).length:Rat)^2) ≤
      B*(countLevel U H Y C:Rat)^2*((evenTargets U H).length:Rat)) :
    ∃ ns : List Nat, ns.Nodup ∧ ((H/2:Nat):Rat) ≤ B*(ns.length:Rat) ∧
      ∀ n ∈ ns, U<n ∧ n≤U+H ∧ n%2=0 ∧ (countLevel U H Y C:Rat) ≤ vectorBuchstab Y z scale long n ∧
        ∃ ps : List Nat, ps.Nodup ∧ Y ≤ logScale U H C * ps.length ∧
          ∀ p ∈ ps, Y < p ∧ p ≤ 2*Y ∧ ∃ q, Nat.Prime p ∧ Nat.Prime q ∧ p+q=n := by
  let xs := evenTargets U H
  let t := countLevel U H Y C
  let V := vectorBuchstab Y z scale long
  let good := xs.filter fun n => decide ((t:Rat) ≤ V n)
  have tp : 0 < (t:Rat) := Rat.natCast_lt_natCast.mpr (by simp [t,countLevel])
  have cap (n : Nat) := actual_vector_cap Y z n long lo hi
  have density := signed_rich xs V (fun n => (↑(primeSummands Y n).length : Rat)) hb tp
    (fun n _ => cap n) first (by simpa [Rat.pow_succ] using second)
  have nd : xs.Nodup := (List.nodup_range' _).filter _
  refine ⟨good,nd.filter _,Rat.le_trans (Rat.natCast_le_natCast.mpr (half_window U H)) density,?_⟩
  intro n hn
  obtain ⟨target,hit⟩ := List.mem_filter.mp hn
  obtain ⟨left,right,parity⟩ := mem_evenTargets.mp target
  have high : (t:Rat) ≤ V n := of_decide_eq_true hit
  have count := Rat.natCast_le_natCast.mp (Rat.le_trans high (cap n))
  exact ⟨left,right,parity,high,primeSummands Y n,primeSummands_nodup _ _,
    Nat.le_trans (countLevel_spec U H Y C) (Nat.mul_le_mul_left _ count),fun _ h => mem_primeSummands.mp h⟩

end Sub055AlmostAllShort1Plus1
