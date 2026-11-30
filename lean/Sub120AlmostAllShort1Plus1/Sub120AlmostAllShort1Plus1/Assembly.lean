import Sub120AlmostAllShort1Plus1.Harman
import Sub120AlmostAllShort1Plus1.Window
import Sub120AlmostAllShort1Plus1.Wheel.Transfer

namespace Sub120AlmostAllShort1Plus1
open Wheel
noncomputable section

def weightedPairs (Y n : Nat) (long short : Nat → Rat) : Rat :=
  sumOn (List.range' (Y+1) Y) fun p =>
    if p≤n ∧ (n-p).Prime then long (n-p)*short p else 0

private theorem indicator_length (xs : List Nat) (f : Nat → Bool) :
    sumOn xs (fun n => if f n then (1:Rat) else 0) = ((xs.filter f).length:Rat) := by
  induction xs with
  | nil => simp
  | cons p xs ih => cases e : f p <;> simp [e,ih] <;> grind

theorem pairs_domination (Y n : Nat) (long short : Nat → Rat)
    (hw : ∀ q, 0≤long q ∧ long q≤1)
    (minor : ∀ p, short p ≤ (Harman.target Y p : Rat)) :
    weightedPairs Y n long short ≤ ((primeSummands Y n).length:Rat) := by
  unfold primeSummands
  rw [← indicator_length]
  apply sle; intro p mem
  have iv : Y<p ∧ p≤2*Y := by
    obtain ⟨i,hi,eq⟩ := List.mem_range'.mp mem; omega
  have hs := minor p
  have mul := Rat.mul_le_mul_of_nonneg_left hs (hw (n-p)).1
  have top := (hw (n-p)).2
  by_cases hp : p.Prime <;> by_cases h₁ : p≤n <;> by_cases h₂ : (n-p).Prime <;>
    simp [Harman.target,iv.1,iv.2,h₁,h₂,hp] at mul ⊢ <;> grind only

/-- One residue class in a block. Inputs include the joint residue masses and
a squared Fourier discrepancy, both expressed on the actual finite samples. -/
structure ProgressionRow where
  ps : Factors
  denominators : List Factors
  xs : List Nat
  mass : Nat → Rat
  long : Nat → Rat
  residue : Nat
  start : Nat
  count : Nat
  order : Nat
  d : Rat
  delta : Rat
  cap : Rat
  norm : Rat
  singular : Rat
  err : Rat
  wheelQuota : Nat
  fourierQuota : Nat

def ProgressionRow.sites (r : ProgressionRow) := samples r.start r.ps.prod r.count
def ProgressionRow.model (r : ProgressionRow) (n : Nat) := star r.ps r.denominators r.xs r.mass n
def ProgressionRow.gap (r : ProgressionRow) (Y : Nat) (short : Nat → Rat) (n : Nat) :=
  (Y:Rat)*r.model n-weightedPairs Y n r.long short

structure RowBounds (r : ProgressionRow) (Y level : Nat) (short : Nat → Rat) : Prop where
  wp : 0<r.ps.prod
  st : r.start%r.ps.prod=r.residue%r.ps.prod
  unit : ∀ i∈r.xs, unitAt r.ps i=true
  family : Family r.ps.prod r.denominators
  sandwich : Sandwich r.ps r.residue r.denominators r.xs r.mass r.norm r.delta r.cap
  ng : 0<((good r.ps r.residue).length:Rat)
  scale : r.singular*r.norm=normalizer r.ps
  singular : 1≤r.singular
  pos : 0<r.d
  margin : 2*r.d≤r.delta
  wheel : momentBudget r.denominators (rowCap r.cap) r.count (2*r.order) ≤
    (r.wheelQuota:Rat)*r.d^(2*r.order)
  errPos : 0<r.err
  fourier : sumOn r.sites (fun n => (r.gap Y short n)^2) ≤ (r.fourierQuota:Rat)*r.err^2
  levelBound : (level:Rat) ≤ (Y:Rat)*r.d-r.err
  longBound : ∀ q, 0≤r.long q ∧ r.long q≤1

theorem progression_to_prime_count {r : ProgressionRow} {Y level : Nat} {short : Nat → Rat}
    (b : RowBounds r Y level short) (minor : ∀ p, short p ≤ (Harman.target Y p : Rat)) :
    ∃ bad : List Nat, bad.length≤r.wheelQuota+r.fourierQuota ∧
      ∀ n∈r.sites, n∉bad → level≤(primeSummands Y n).length := by
  classical
  obtain ⟨bw,wlim,positive⟩ := progression_transfer r.ps r.denominators r.xs r.mass r.residue r.start
    r.count r.order r.d r.delta r.cap r.norm r.singular b.wp b.st b.unit b.family b.sandwich
    b.ng b.scale b.singular (Rat.le_of_lt b.pos) b.margin
  have wq := Rat.natCast_le_natCast.mp (Rat.le_of_mul_le_mul_right
    (Rat.le_trans wlim b.wheel) (Rat.pow_pos b.pos))
  let bf := r.sites.filter (fun n => @decide (r.err < mag (r.gap Y short n)) (Classical.propDecidable _))
  have fl : (bf.length:Rat)*r.err^2 ≤ sumOn r.sites (fun n => (r.gap Y short n)^2) :=
    by simpa [bf] using mag_markov r.sites (r.gap Y short) r.err 1 (Rat.le_of_lt b.errPos)
  have fq := Rat.natCast_le_natCast.mp (Rat.le_of_mul_le_mul_right
    (Rat.le_trans fl b.fourier) (Rat.pow_pos b.errPos))
  refine ⟨bw++bf,by simp; omega,?_⟩
  intro n hn outside
  have a := positive n hn (fun h => outside (List.mem_append_left _ h))
  have g : mag (r.gap Y short n) ≤ r.err := by
    apply Classical.byContradiction; intro h
    have e : r.err < mag (r.gap Y short n) := by grind
    exact outside (List.mem_append_right _ (List.mem_filter.mpr ⟨hn,@decide_eq_true _ (Classical.propDecidable _) e⟩))
  have dist := Rat.le_trans (le_mag _) g
  have scaled := Rat.mul_le_mul_of_nonneg_left a (show 0≤(Y:Rat) by grind)
  have pairs := pairs_domination Y n r.long short b.longBound minor
  have hl := b.levelBound
  dsimp [ProgressionRow.gap,ProgressionRow.model] at dist
  apply Rat.natCast_le_natCast.mp; grind only

def rowQuota (r : ProgressionRow) := r.wheelQuota+r.fourierQuota

private theorem union_rows (rows : List ProgressionRow) {Y level : Nat} {short : Nat → Rat}
    (h : ∀ r∈rows, RowBounds r Y level short) (minor : ∀ p, short p ≤ (Harman.target Y p : Rat)) :
    ∃ bad : List Nat, bad.length≤(rows.map rowQuota).sum ∧
      ∀ r∈rows, ∀ n∈r.sites, n∉bad → level≤(primeSummands Y n).length := by
  induction rows with
  | nil => exact ⟨[],by simp,by simp⟩
  | cons r rows ih =>
    obtain ⟨a,ha,ca⟩ := progression_to_prime_count (h r (by simp)) minor
    obtain ⟨b,hb,cb⟩ := ih (fun x hx => h x (by simp [hx]))
    refine ⟨a++b,by simpa [rowQuota] using Nat.add_le_add ha hb,?_⟩
    intro x hx n hn outside
    rcases List.mem_cons.mp hx with rfl|mem
    · exact ca n hn (fun hit => outside (List.mem_append_left _ hit))
    · exact cb x mem n hn (fun hit => outside (List.mem_append_right _ hit))

/-- Full-window transfer of a pointwise signed short-prime minorant. The
analytic inputs are finite residue and Fourier moment bounds on each row. -/
theorem almost_all_window {U H h Y C K : Nat} (hp : 0<h) (fits : h≤H)
    (short : Nat → Rat) (minor : ∀ p, short p ≤ (Harman.target Y p : Rat))
    (blocks : ∀ j<H/h+1, ∃ rs : List ProgressionRow,
      (∀ r∈rs, RowBounds r Y (countLevel U H Y C) short) ∧
      K*(rs.map rowQuota).sum≤h ∧
      ∀ n∈evenTargets (U+j*h) h, ∃ r∈rs, n∈r.sites) :
    ∃ bad : List Nat, bad.Nodup ∧ K*bad.length ≤ 2*H ∧
      ∀ n ∈ evenTargets U H, n ∉ bad → ∃ ps : List Nat, ps.Nodup ∧
        Y ≤ logScale U H C * ps.length ∧
        ∀ p ∈ ps, Y < p ∧ p ≤ 2*Y ∧ ∃ q, Nat.Prime p ∧ Nat.Prime q ∧ p+q=n := by
  apply cover_window hp fits
  intro j hj
  obtain ⟨rs,bounds,budget,cover⟩ := blocks j hj
  obtain ⟨bad,lim,pairs⟩ := union_rows rs bounds minor
  refine ⟨bad,Nat.le_trans (Nat.mul_le_mul_left K lim) budget,?_⟩
  intro n hn outside
  obtain ⟨r,hr,site⟩ := cover n hn
  exact pairs r hr n site outside

/-- Specialization to the explicit enveloped Harman minorant. When 4Y≤U,
the two entries in every pair are ordered and strictly different. -/
theorem almost_all_harman_window {U H h Y C K : Nat} (hp : 0<h) (fits : h≤H)
    (apart : 4*Y≤U) (z D : Nat) (levels : Nat → Nat) (keep : Nat → Nat → Nat → Bool)
    (blocks : ∀ j<H/h+1, ∃ rs : List ProgressionRow,
      (∀ r∈rs, RowBounds r Y (countLevel U H Y C)
        (fun n => (Harman.comparison Y z D n levels (keep n):Rat))) ∧
      K*(rs.map rowQuota).sum≤h ∧ ∀ n∈evenTargets (U+j*h) h, ∃ r∈rs, n∈r.sites) :
    ∃ bad : List Nat, bad.Nodup ∧ K*bad.length ≤ 2*H ∧
      ∀ n ∈ evenTargets U H, n ∉ bad → ∃ ps : List Nat, ps.Nodup ∧
        Y ≤ logScale U H C * ps.length ∧
        ∀ p ∈ ps, Y < p ∧ p ≤ 2*Y ∧ ∃ q, p<q ∧ Nat.Prime p ∧ Nat.Prime q ∧ p+q=n := by
  obtain ⟨bad,nd,budget,rows⟩ := almost_all_window hp fits _
    (fun p => Rat.intCast_le_intCast.mpr (Harman.comparison_minorant Y z D p levels (keep p))) blocks
  refine ⟨bad,nd,budget,?_⟩
  intro n hn outside
  obtain ⟨ps,np,mult,prime⟩ := rows n hn outside
  refine ⟨ps,np,mult,?_⟩
  intro p mem
  obtain ⟨lo,hi,q,pp,pq,sum⟩ := prime p mem
  have top := (mem_evenTargets.mp hn).1
  exact ⟨lo,hi,q,by omega,pp,pq,sum⟩

end
end Sub120AlmostAllShort1Plus1
