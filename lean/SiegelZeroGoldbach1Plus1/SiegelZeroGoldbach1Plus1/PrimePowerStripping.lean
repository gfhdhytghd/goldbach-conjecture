import SiegelZeroGoldbach1Plus1.Mangoldt
import Init.Data.Nat.Sqrt.Lemmas
import Init.Data.List.Nat.Sum

namespace SiegelZeroGoldbach1Plus1
open Std Lean.Grind
attribute [local instance] Semiring.natCast

/-- Two finite lists cover squares and all higher powers. Duplicates only increase
the upper bound. c can be the integer cube root. -/
private def candidates (n c : Nat) : List Nat :=
  ((List.range n.sqrt).map (fun i => (i+1)^2)) ++
  (List.range n.log2).flatMap (fun j => (List.range c).map (fun i => (i+1)^(j+1)))

private theorem candidates_length (n c : Nat) :
    (candidates n c).length = n.sqrt + n.log2 * c := by
  simp [candidates, List.length_flatMap, List.map_const', List.sum_replicate_nat]

private theorem power_mem {n c m : Nat} (hn : 0 < n) (hc : n < (c+1)^3) (hm : m ≤ n)
    (hp : ProperPrimePower m) : m ∈ candidates n c := by
  obtain ⟨p,k,prime,hk,rfl⟩ := hp
  have hprime := prime.1
  have ppos : 0 < p := by omega
  unfold candidates
  apply List.mem_append.mpr
  by_cases square : k = 2
  · subst k
    have hlim := Nat.lt_succ_sqrt n
    have hp' : p ≤ n.sqrt := by
      apply Classical.byContradiction
      intro h
      have z := Nat.mul_self_le_mul_self (show n.sqrt + 1 ≤ p by omega)
      simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul] at hm
      exact (Nat.not_lt_of_ge (Nat.le_trans z hm)) hlim
    left
    exact List.mem_map.mpr ⟨p-1, List.mem_range.mpr (by omega), by rw [Nat.sub_add_cancel (by omega)]⟩
  · have hcub := Nat.pow_le_pow_right ppos (show 3 ≤ k by omega)
    have hp' : p ≤ c := by
      apply Classical.byContradiction
      intro h
      have z := Nat.pow_le_pow_left (show c+1 ≤ p by omega) 3
      omega
    have kmax := (Nat.le_log2 (Nat.ne_of_gt hn)).mpr (Nat.le_trans (Nat.pow_le_pow_left hprime k) hm)
    right
    apply List.mem_flatMap.mpr
    refine ⟨k-1, List.mem_range.mpr (by omega), ?_⟩
    exact List.mem_map.mpr ⟨p-1, List.mem_range.mpr (by omega), by
      rw [Nat.sub_add_cancel (show 1 ≤ p by omega), Nat.sub_add_cancel (show 1 ≤ k by omega)]⟩

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

private theorem mask_bound (xs : List Nat) (flag : Nat → Bool) (weight : Nat → R)
    {cap : R} (h : ∀ i ∈ xs, weight i ≤ cap) :
    total xs (fun i => if flag i then weight i else 0) ≤ ((xs.filter flag).length : R)*cap := by
  induction xs with
  | nil => simp [total, Semiring.natCast_zero, Semiring.zero_mul]
  | cons i xs ih =>
    have ht := ih (fun j hj => h j (by simp [hj]))
    have hi := h i (by simp)
    cases hflag : flag i <;>
      simp [total, hflag, Semiring.natCast_succ] at ht ⊢ <;> grind

/-- The explicit cardinal factor is twice (floor(sqrt n) + floor(log₂ n) * c).
For a bounded smoothed von Mangoldt weight take cap = (log n)². -/
theorem powerMass_le_explicit {n c : Nat} {f : Nat → R} {cap : R}
    (hn : 0 < n) (hc : n < (c+1)^3) (cap0 : 0 ≤ cap)
    (bound : ∀ i ≤ n, f i * f (n-i) ≤ cap) :
    powerMass n f ≤ ((2*(n.sqrt+n.log2*c) : Nat) : R) * cap := by
  classical
  let flag := fun i => decide (ProperPrimePower i ∨ ProperPrimePower (n-i))
  let xs := (List.range (n+1)).filter flag
  let cover := candidates n c ++ (candidates n c).map (n-·)
  have nd : xs.Nodup := List.Pairwise.filter _ List.nodup_range
  have sub : xs ⊆ cover := by
    intro i hi
    obtain ⟨mem, active⟩ := List.mem_filter.mp hi
    have hi' : i ≤ n := Nat.le_of_lt_succ (List.mem_range.mp mem)
    rcases _root_.of_decide_eq_true active with hl | hr
    · exact List.mem_append.mpr (.inl (power_mem hn hc hi' hl))
    · have z := power_mem hn hc (Nat.sub_le n i) hr
      exact List.mem_append.mpr (.inr (List.mem_map.mpr ⟨n-i, z, by omega⟩))
  have count := nd.length_le_of_subset sub
  change xs.length ≤ (candidates n c ++ (candidates n c).map (n-·)).length at count
  simp only [List.length_append, List.length_map, candidates_length] at count
  have cn : xs.length ≤ 2*(n.sqrt+n.log2*c) := by omega
  have money := OrderedRing.mul_le_mul_of_nonneg_right
    (OrderedRing.natCast_le_natCast_of_le (R := R) _ _ cn) cap0
  have hm := mask_bound (List.range (n+1)) flag (fun i => f i * f (n-i))
    (fun i hi => bound i (Nat.le_of_lt_succ (List.mem_range.mp hi)))
  have eq : powerMass n f = total (List.range (n+1)) (fun i => if flag i then f i*f (n-i) else 0) := by
    simp [powerMass, flag]
  exact Std.le_trans (eq ▸ hm : powerMass n f ≤ (xs.length : R)*cap) money


theorem prime_not_proper_power {m : Nat} (hm : Prime m) : ¬ProperPrimePower m := by
  rintro ⟨p,k,hp,hk,rfl⟩
  have hd := Nat.pow_dvd_pow p (by omega : 1 ≤ k)
  have lt := Nat.pow_lt_pow_of_lt hp.1 (by omega : 1 < k)
  rw [Nat.pow_one] at hd lt
  have h := hm.divisors hd
  have := hp.1
  omega

noncomputable def primeConvolution (n : Nat) (f : Nat → R) : R := by
  classical
  exact total (List.range (n+1)) fun p => if Prime p ∧ Prime (n-p) then f p*f (n-p) else 0

private theorem sum_split (xs : List Nat) (f g h : Nat → R) (eqn : ∀ i ∈ xs, f i = g i + h i) :
    total xs f = total xs g + total xs h := by
  induction xs with
  | nil => simp [total]; grind
  | cons a xs ih =>
    have ha := eqn a (by simp)
    have ht := ih (fun i hi => eqn i (by simp [hi]))
    simp only [total, List.map_cons, List.sum_cons] at ht ⊢
    grind

/-- Exact separation, counting a pair of two proper powers only once. -/
theorem primePowerStripping (n : Nat) (f : Nat → R)
    (support : ∀ i, f i ≠ 0 → Prime i ∨ ProperPrimePower i) :
    convolution n f = primeConvolution n f + powerMass n f := by
  classical
  apply sum_split
  intro p _
  by_cases pair : Prime p ∧ Prime (n-p)
  · have h : ¬(ProperPrimePower p ∨ ProperPrimePower (n-p)) :=
      fun z => z.elim (prime_not_proper_power pair.1) (prime_not_proper_power pair.2)
    simp [pair,h]; grind
  · by_cases pp : ProperPrimePower p ∨ ProperPrimePower (n-p)
    · simp [pair,pp]; grind
    · have z : f p = 0 ∨ f (n-p) = 0 := by
        apply Classical.byContradiction
        intro h
        exact pair ⟨(support p (fun e => h (.inl e))).resolve_right (fun e => pp (.inl e)),
          (support (n-p) (fun e => h (.inr e))).resolve_right (fun e => pp (.inr e))⟩
      rcases z with e | e <;> simp [pair,pp,e] <;> grind

end SiegelZeroGoldbach1Plus1
