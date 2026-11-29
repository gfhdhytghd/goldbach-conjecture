import ChenSubTenGRH.Basic
import ChenSubTenGRH.Bonferroni

namespace ChenSubTenGRH

/-- Divisor definition. Prime factors in a semiprime may coincide. -/
def Prime (p : Nat) : Prop := 2 ≤ p ∧ ∀ d, d ∣ p → d = 1 ∨ d = p
def P2 (m : Nat) := Prime m ∨ ∃ q r, Prime q ∧ Prime r ∧ m=q*r

private theorem factors_exist (n : Nat) (hn : 0 < n) :
    ∃ xs : List Nat, xs.prod=n ∧ ∀ p ∈ xs, Prime p := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h1 : n=1
    · exact ⟨[], by simpa using h1.symm, by simp⟩
    by_cases hp : Prime n
    · exact ⟨[n], by simp, by simpa⟩
    have bad : ∃ d, d ∣ n ∧ d ≠ 1 ∧ d ≠ n := by
      apply Classical.byContradiction
      intro h
      apply hp
      exact ⟨by omega, fun d hd => by
        by_cases e : d=1
        · exact Or.inl e
        · exact Or.inr (Classical.byContradiction fun h' => h ⟨d,hd,e,h'⟩)⟩
    obtain ⟨d,⟨q,heq⟩,hd₁,hdn⟩ := bad
    have hd : d ≠ 0 := by intro e; simp [e] at heq; omega
    have hq : q ≠ 0 := by intro e; simp [e] at heq; omega
    have hq₁ : q ≠ 1 := by intro e; simp [e] at heq; omega
    have dlt := Nat.mul_lt_mul_of_pos_left (show 1<q by omega) (show 0<d by omega)
    have qlt := Nat.mul_lt_mul_of_pos_right (show 1<d by omega) (show 0<q by omega)
    obtain ⟨xs,hx,hp⟩ := ih d (by simpa [heq] using dlt) (by omega)
    obtain ⟨ys,hy,hq⟩ := ih q (by simpa [heq] using qlt) (by omega)
    exact ⟨xs++ys, by simp [List.prod_append,hx,hy,heq], by
      intro p h
      rcases List.mem_append.mp h with h | h
      · exact hp p h
      · exact hq p h⟩

noncomputable section
open Classical

def factors (n : Nat) := if h : 0 < n then (factors_exist n h).choose else []
private theorem factors_spec {n : Nat} (hn : 0 < n) :
    (factors n).prod=n ∧ ∀ p ∈ factors n, Prime p := by
  simpa [factors, hn] using (factors_exist n hn).choose_spec

/-- All four sieve masses below have concrete finite definitions. -/
def roughRow (N p : Nat) : Prop := Prime p ∧ ¬p ∣ N ∧
  ∀ q ∈ factors (N-p), N^aNumerator ≤ q^aDenominator
def mediumFactors (N : Nat) (xs : List Nat) := xs.filter (fun q => q^3 < N)
def largeFactors (N : Nat) (xs : List Nat) := xs.filter (fun q => N ≤ q^3)
def massIf (P : Prop) (x : Rat) : Rat := if P then x else 0

def roughWeight (N p : Nat) := massIf (roughRow N p) 1
def mediumWeight (N p : Nat) :=
  let xs := factors (N-p)
  massIf (roughRow N p ∧ xs.Nodup) ((mediumFactors N xs).length / (2 : Rat))
def tripleWeight (N p : Nat) :=
  let xs := factors (N-p)
  massIf (roughRow N p ∧ xs.Nodup ∧ xs.length=3 ∧ (mediumFactors N xs).length=1) (1/2)
def defectWeight (N p : Nat) :=
  let xs := factors (N-p)
  massIf (roughRow N p ∧ (xs=[] ∨ ¬xs.Nodup)) 1

def countRows (P : α → Prop) (xs : List α) := (xs.filter (fun x => decide (P x))).length
def chenCount (N : Nat) : Nat := countRows (fun p => Prime p ∧ P2 (N-p)) (List.range N)

theorem chenCount_pos_iff (N : Nat) :
    0 < chenCount N ↔ ∃ p m, Prime p ∧ P2 m ∧ N=p+m := by
  unfold chenCount countRows
  rw [List.length_pos_iff_exists_mem]
  constructor
  · rintro ⟨p,hp⟩
    obtain ⟨hN,ok⟩ := List.mem_filter.mp hp
    have lt := List.mem_range.mp hN
    obtain ⟨prime,almost⟩ := @of_decide_eq_true (Prime p ∧ P2 (N-p)) (Classical.propDecidable _) ok
    exact ⟨p,N-p,prime,almost,by omega⟩
  · rintro ⟨p,m,hp,hm,eq⟩
    have hm₀ : 0 < m := by
      rcases hm with prime | ⟨q,r,hq,hr,hqr⟩
      · have := prime.1; omega
      · rw [hqr]; exact Nat.mul_pos (by have := hq.1; omega) (by have := hr.1; omega)
    exact ⟨p,List.mem_filter.mpr ⟨List.mem_range.mpr (by omega),@decide_eq_true (Prime p ∧ P2 (N-p)) (Classical.propDecidable _) ⟨hp,by
      have h : N-p=m := by omega
      rwa [h]⟩⟩⟩

private theorem short_factors {m : Nat} {xs : List Nat} (hp : ∀ q ∈ xs, Prime q)
    (h : xs.prod=m) (len : xs.length=1 ∨ xs.length=2) : P2 m := by
  cases xs with
  | nil => simp at len
  | cons q tail =>
    have hq := hp q (by simp)
    cases tail with
    | nil => simp at h; rw [← h]; exact Or.inl hq
    | cons r tail =>
      cases tail with
      | nil => exact Or.inr ⟨q,r,hq,hp r (by simp),by simpa using h.symm⟩
      | cons t rest => simp at len

private theorem partition_factors (N : Nat) (xs : List Nat) :
    (mediumFactors N xs).length + (largeFactors N xs).length = xs.length ∧
    (mediumFactors N xs).prod * (largeFactors N xs).prod = xs.prod := by
  induction xs with
  | nil => simp [mediumFactors,largeFactors]
  | cons q xs ih =>
    by_cases h : q^3 < N
    all_goals simp [mediumFactors,largeFactors,h,Nat.not_le.mpr,
      show (N ≤ q^3) ↔ ¬ q^3 < N by omega] at ih ⊢ <;> grind

private theorem positive_prod {xs : List Nat} (h : ∀ p ∈ xs, 0 < p) : 0 < xs.prod := by
  induction xs with
  | nil => decide
  | cons p xs ih => exact Nat.mul_pos (h p (by simp)) (ih fun q hq => h q (by simp [hq]))

private theorem at_most_two_large {N : Nat} {xs : List Nat}
    (hpos : ∀ p ∈ xs, 0 < p) (h : xs.prod < N) : (largeFactors N xs).length ≤ 2 := by
  have ⟨_,part⟩ := partition_factors N xs
  have medpos := positive_prod (xs := mediumFactors N xs) fun p hp =>
    hpos p (List.mem_filter.mp hp).1
  have lt : (largeFactors N xs).prod < N := by
    have hmul := Nat.mul_le_mul_right (largeFactors N xs).prod (show 1 ≤ _ from medpos)
    simpa using Nat.lt_of_le_of_lt hmul (part ▸ h)
  have hal (p : Nat) (hp : p ∈ largeFactors N xs) := (List.mem_filter.mp hp).2
  have pos (p : Nat) (hp : p ∈ largeFactors N xs) := hpos p (List.mem_filter.mp hp).1
  generalize largeFactors N xs = ls at lt hal pos ⊢
  rcases ls with _ | ⟨q, _ | ⟨r, _ | ⟨s,rest⟩⟩⟩
  all_goals try simp only [List.length_cons,List.length_nil] <;> first | omega | skip
  let u := min q (min r s)
  have hu : u ∈ q::r::s::rest := by
    simp only [u,Nat.min_def]
    split <;> split <;> simp
  have hq : u ≤ q := Nat.min_le_left .. 
  have hr : u ≤ r := Nat.le_trans (Nat.min_le_right ..) (Nat.min_le_left ..)
  have hs : u ≤ s := Nat.le_trans (Nat.min_le_right ..) (Nat.min_le_right ..)
  have pow := Nat.mul_le_mul (Nat.mul_le_mul hq hr) hs
  have left : N ≤ u^3 := of_decide_eq_true (hal u hu)
  have right := Nat.mul_le_mul_left (q*r*s) (show 1 ≤ rest.prod from
    positive_prod fun p hp => pos p (by simp [hp]))
  simp [List.prod_cons, Nat.pow_succ, Nat.mul_assoc] at lt left pow right
  omega

private theorem row_inequality (N p : Nat) (hpN : p < N) :
    roughWeight N p - mediumWeight N p - tripleWeight N p - defectWeight N p ≤
    massIf (Prime p ∧ P2 (N-p)) 1 := by
  by_cases good : roughRow N p
  · let xs := factors (N-p)
    have pp := good.1
    obtain ⟨prod,pr⟩ := factors_spec (n := N-p) (by omega)
    have l₂ := at_most_two_large (xs := xs) (N := N)
      (fun q hq => by have := (pr q hq).1; omega) (by have := pp.1; change (factors _).prod < _; omega)
    have lens := (partition_factors N xs).1
    have actual : 0 ≤ massIf (Prime p ∧ P2 (N-p)) 1 := by unfold massIf; split <;> decide
    by_cases defect : xs=[] ∨ ¬xs.Nodup
    · have med : 0 ≤ mediumWeight N p := by
        dsimp only [mediumWeight,massIf]
        split
        · exact Rat.mul_nonneg Rat.natCast_nonneg (by decide +kernel)
        · decide
      have tr : 0 ≤ tripleWeight N p := by dsimp only [tripleWeight,massIf]; split <;> decide +kernel
      have loss : defectWeight N p = 1 := ite_eq_left ⟨good,defect⟩
      have rough : roughWeight N p = 1 := ite_eq_left good
      grind
    · have nodup : xs.Nodup := Classical.byContradiction fun h => defect (Or.inr h)
      have len₁ : 0 < xs.length := List.length_pos_iff.mpr (fun h => defect (Or.inl h))
      have rough : roughWeight N p = 1 := ite_eq_left good
      have med : mediumWeight N p = ((mediumFactors N xs).length : Rat)/2 := ite_eq_left ⟨good,nodup⟩
      have lost : defectWeight N p = 0 := ite_eq_right (fun h => defect h.2)
      rw [rough,med,lost]
      by_cases small : xs.length ≤ 2
      · have yes := short_factors pr prod (show xs.length=1 ∨ xs.length=2 by omega)
        rw [show massIf (Prime p ∧ P2 (N-p)) 1 = 1 from ite_eq_left ⟨pp,yes⟩]
        have med₀ : 0 ≤ ((mediumFactors N xs).length : Rat) := Rat.natCast_nonneg
        dsimp only [tripleWeight,massIf]
        split <;> grind
      · by_cases two : 2 ≤ (mediumFactors N xs).length
        · have := Rat.natCast_le_natCast.mpr two
          dsimp only [tripleWeight,massIf]
          split <;> grind
        · have ht : tripleWeight N p = 1/2 := ite_eq_left ⟨good,nodup,by change xs.length=3; omega,
              by change (mediumFactors N xs).length=1; omega⟩
          have one : (mediumFactors N xs).length=1 := by omega
          rw [ht,one]
          grind
  · simp [roughWeight, mediumWeight, tripleWeight, defectWeight, massIf,good]
    split <;> decide +kernel

private theorem count_sum (P : α → Prop) (xs : List α) :
    total xs (fun x => massIf (P x) 1) = ((xs.filter (fun x => decide (P x))).length : Rat) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => by_cases h : P x <;> simp [total,massIf,h] at ih ⊢ <;> grind

/-- Flat Chen weight, applied to actual primes p<N. Repeated factors and the
    integer one have their own explicitly charged defect. -/
theorem chen_weights (N : Nat) :
    total (List.range N) (roughWeight N) - total (List.range N) (mediumWeight N) -
    total (List.range N) (tripleWeight N) - total (List.range N) (defectWeight N) ≤
    (chenCount N : Rat) := by
  let xs := List.range N
  have h := total_mono xs (fun p hp => row_inequality N p (List.mem_range.mp hp))
  have sub (f g : Nat → Rat) : total xs (fun x => f x-g x) = total xs f-total xs g := by
    induction xs with
    | nil => change (0 : Rat) = 0-0; grind
    | cons x xs ih => simp only [total,ih]; grind
  rw [sub,sub,sub,count_sum] at h
  exact h

end
end ChenSubTenGRH
