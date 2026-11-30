import Sub055AlmostAllShort1Plus1.Wheel.Progressions

namespace Sub055AlmostAllShort1Plus1.Wheel
open Std Lean.Grind
attribute [local instance] Semiring.natCast
noncomputable section
local instance momentsDecidable (p : Prop) : Decidable p := Classical.propDecidable p

abbrev Factors := List Nat
def tuples {α : Type} (xs : List α) : Nat → List (List α)
  | 0 => [[]]
  | k+1 => xs.flatMap (fun i => (tuples xs k).map (i::·))

theorem tuple_members {α : Type} {xs : List α} {k : Nat} {ss : List α}
    (h : ss∈tuples xs k) : ss.length=k ∧ ss⊆xs := by
  induction k generalizing ss with
  | zero => simp [tuples] at h; subst ss; simp
  | succ k ih =>
    obtain ⟨s,hs,tail⟩ := List.mem_flatMap.mp h
    obtain ⟨ss,mem,rfl⟩ := List.mem_map.mp tail
    obtain ⟨len,sub⟩ := ih mem
    exact ⟨by simp [len],List.cons_subset.mpr ⟨hs,sub⟩⟩

/-- Exactly one prime occurrence in the concatenated lists, with the
owning row and that prime's position both exhibited. -/
def Single (ss : List Factors) : Prop :=
  ∃ as bs s pre post p, ss=as++s::bs ∧ s=pre++p::post ∧
    p∉(pre++post) ∧ ∀ v∈as++bs, p∉v

def rowPeriod (ss : List Factors) := ss.flatten.prod
def samples (start stride count : Nat) := (List.range count).map (fun j => start+stride*j)

variable {K : Type} [Field K]

theorem power_expansion {α : Type} (xs : List α) (f : α → K) (k : Nat) :
    (sumOn xs f)^k = sumOn (tuples xs k) (fun t => (t.map f).prod) := by
  induction k with
  | zero => simp [tuples,Semiring.pow_zero,Semiring.add_zero]
  | succ k ih =>
    rw [Semiring.pow_succ,tuples,sflat,CommSemiring.mul_comm,ih]
    rw [CommSemiring.mul_comm, ← smul]
    apply scongr; intro i _; rw [smap]
    simp only [List.map_cons,List.prod_cons,smul]; grind

variable [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]

theorem singleton_complete (ss : List Factors) (res : Factors → List Nat)
    (b : Factors → Nat → K) (start stride : Nat) (sing : Single ss)
    (large : ∀ p∈ss.flatten, 2≤p)
    (cop : ∀ p∈ss.flatten, p.Coprime stride)
    (disjoint : ∀ p∈ss.flatten, ∀ q∈ss.flatten, p≠q → p.Coprime q) :
    sumOn (samples start stride (rowPeriod ss)) (rowProd (row id res b) ss) = 0 := by
  obtain ⟨as,bs,s,pre,post,p,rfl,rfl,own,rest⟩ := sing
  let all := (as++(pre++p::post)::bs).flatten
  let co := as.flatten++pre++post++bs.flatten
  have split (q : Nat) : q∈all ↔ q=p ∨ q∈co := by
    simp [all,co,List.flatten_append]; grind
  have primeMem : p∈all := (split p).mpr (.inl rfl)
  have notp : p∉co := by
    have sa : ∀ v∈as, p∉v := fun v hv => rest v (List.mem_append_left _ hv)
    have sb : ∀ v∈bs, p∉v := fun v hv => rest v (List.mem_append_right _ hv)
    simp [co,List.mem_flatten] at *; grind
  have cp (ts : List Nat) (sub : ts⊆co) : p.Coprime ts.prod := by
    induction ts with
    | nil => exact Nat.coprime_one_right _
    | cons q ts ih =>
      have hq := sub (by simp : q∈q::ts)
      exact (disjoint p primeMem q ((split q).mpr (.inr hq)) (by rintro rfl; contradiction)).mul_right
        (ih (fun _ h => sub (List.mem_cons_of_mem _ h)))
  have eq : rowPeriod (as++(pre++p::post)::bs) = p*co.prod := by
    simp [rowPeriod,co,List.flatten_append]; grind
  rw [samples,eq,smap]
  apply singleton_period id res b as bs (pre++p::post) pre post p co.prod start stride
    (large p primeMem) ((cop p primeMem).mul_right (cp co (fun _ h => h))) rfl
  · intro i hi q hq
    have mem : q∈co := by simp [co,List.mem_flatten] at *; grind
    exact Nat.dvd_trans (divides_product co q mem) (Nat.dvd_mul_left _ _)
  · intro q hq
    exact Nat.dvd_trans (divides_product co q (by simp [co] at *; grind)) (Nat.dvd_mul_left _ _)

theorem incomplete_period (f : Nat → K) (start stride count period : Nat)
    (complete : ∀ s, sumOn (samples s stride period) f=0)
    {bound : K} (cap : ∀ n, f n≤bound) :
    sumOn (samples start stride count) f ≤ ((count%period:Nat):K)*bound := by
  have blocks (k : Nat) : sumOn (samples start stride (k*period)) f=0 := by
    unfold samples; rw [smap,rect_period,sswap]
    have vanish (j : Nat) : sumOn (List.range period) (fun i => f (start+stride*(i+period*j)))=0 := by
      have eq := complete (start+stride*(period*j))
      rw [samples,smap] at eq
      rw [← eq]; apply scongr; intro i _; congr 1; grind
    simp only [vanish,szero]
  let k := count/period
  let rem := count%period
  have eq : k*period+rem=count := Nat.div_add_mod' count period
  calc
    _ = sumOn (samples start stride (k*period)) f+
        sumOn (List.range rem) (fun j => f (start+stride*(k*period+j))) := by
      rw [← eq]; simp only [samples,smap,List.range_add,sappend]
    _ ≤ _ := by
      rw [blocks]
      have le := sle (xs:=List.range rem) (fun j _ => cap (start+stride*(k*period+j)))
      rw [sconst,List.length_range] at le
      change _ ≤ (rem:K)*bound; grind

def envelope (R : Factors → K) (count : Nat) (ss : List Factors) : K :=
  ((if Single ss then count % rowPeriod ss else count : Nat):K)*(ss.map R).prod

/-- The right side depends only on the denominator lists, the progression
length and the one-row caps. It contains no target values or measured moments. -/
def momentBudget (rows : List Factors) (R : Factors → K) (count k : Nat) :=
  sumOn (tuples rows k) (envelope R count)

theorem moment_bound (rows : List Factors) (res : Factors → List Nat) (b : Factors → Nat → K)
    (R : Factors → K) (k count start stride : Nat)
    (large : ∀ p∈rows.flatten, 2≤p) (cop : ∀ p∈rows.flatten, p.Coprime stride)
    (disjoint : ∀ p∈rows.flatten, ∀ q∈rows.flatten, p≠q → p.Coprime q)
    (cap : ∀ s∈rows, ∀ n, mag (row id res b s n) ≤ R s) :
    sumOn (samples start stride count) (fun n => (sumOn rows (fun s => row id res b s n))^k) ≤
      momentBudget rows R count k := by
  let V := row id res b
  simp only [power_expansion]
  rw [sswap]
  apply sle
  intro ss ht
  have sub := (tuple_members ht).2
  have incl : ss.flatten ⊆ rows.flatten := by
    intro p hp; obtain ⟨s,hs,hp⟩ := List.mem_flatten.mp hp
    exact List.mem_flatten.mpr ⟨s,sub hs,hp⟩
  have prodBound (ts : List Factors) (h : ts⊆rows) (n : Nat) :
      mag (rowProd V ts n) ≤ (ts.map R).prod := by
    induction ts with
    | nil => simp [rowProd,mag,show (0:K)≤1 by grind]
    | cons s ts ih =>
      have hh := List.cons_subset.mp h
      have lim := ih hh.2
      have pos := mag_nonneg (rowProd V ts n)
      have one := cap s hh.1 n
      change mag (V s n * rowProd V ts n) ≤ R s * (ts.map R).prod
      rw [mag_mul]
      exact Std.le_trans (OrderedRing.mul_le_mul_of_nonneg_right one pos)
        (OrderedRing.mul_le_mul_of_nonneg_left lim (Std.le_trans (mag_nonneg _) one))
  have raw (n : Nat) := Std.le_trans (le_mag (rowProd V ss n)) (prodBound ss sub n)
  change sumOn _ (rowProd V ss) ≤ envelope R count ss
  by_cases sing : Single ss
  · simp only [envelope,sing,↓reduceIte]
    apply incomplete_period _ _ _ _ _ _ raw
    intro s
    exact singleton_complete ss res b s stride sing (fun p hp => large p (incl hp))
      (fun p hp => cop p (incl hp)) (fun p hp q hq => disjoint p (incl hp) q (incl hq))
  · simp only [envelope,sing,↓reduceIte]
    have cmp := sle (xs:=samples start stride count) (fun n _ => raw n)
    simpa [sconst,samples,List.length_map,List.length_range] using cmp

theorem progression_markov (rows : List Factors) (res : Factors → List Nat) (b : Factors → Nat → K)
    (R : Factors → K) (m count start stride : Nat) (d : K) (hd : 0≤d)
    (large : ∀ p∈rows.flatten, 2≤p) (cop : ∀ p∈rows.flatten, p.Coprime stride)
    (disjoint : ∀ p∈rows.flatten, ∀ q∈rows.flatten, p≠q → p.Coprime q)
    (cap : ∀ s∈rows, ∀ n, mag (row id res b s n) ≤ R s) :
    let S := fun n => sumOn rows (fun s => row id res b s n)
    ((((samples start stride count).filter (fun n => decide (d<mag (S n)))).length:Nat):K)*d^(2*m) ≤
      momentBudget rows R count (2*m) := by
  exact Std.le_trans (mag_markov _ _ d m hd)
    (moment_bound rows res b R (2*m) count start stride large cop disjoint cap)

end
end Sub055AlmostAllShort1Plus1.Wheel
