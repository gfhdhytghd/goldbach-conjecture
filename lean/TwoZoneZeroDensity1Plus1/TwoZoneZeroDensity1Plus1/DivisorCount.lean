import TwoZoneZeroDensity1Plus1.SingularSeriesRatio

namespace TwoZoneZeroDensity1Plus1

def divisors (r : Nat) := (List.range' 1 r).filter (fun d => decide (d ∣ r))

def block (x : Nat) := List.range' (x+1) x

theorem mem_block {x n : Nat} : n ∈ block x ↔ x < n ∧ n ≤ 2*x := by
  simp only [block, List.mem_range'_1]
  omega

theorem block_nodup (x : Nat) : (block x).Nodup := List.nodup_range' _

theorem count_multiples_scaled (xs : List Nat) {d X : Nat} (hd : 0 < d) (nd : xs.Nodup)
    (bounds : ∀ n ∈ xs, 0 < n ∧ n ≤ X) : xs.countP (fun n => decide (d ∣ n)) * d ≤ X := by
  let f := fun n => decide (d ∣ n)
  have cover : xs.filter f ⊆ (List.range' 1 (X/d)).map (d * ·) := by
    intro n hn
    obtain ⟨hm,hf⟩ := List.mem_filter.mp hn
    obtain ⟨j,hj⟩ := _root_.of_decide_eq_true hf
    have hb := bounds n hm
    have le : j ≤ X/d := (Nat.le_div_iff_mul_le hd).mpr (by simpa [hj, Nat.mul_comm] using hb.2)
    refine List.mem_map.mpr ⟨j, List.mem_range'_1.mpr ⟨?_, by omega⟩, hj.symm⟩
    apply Classical.byContradiction
    intro h
    have : j = 0 := by omega
    simp [this] at hj
    omega
  have nod : (xs.filter f).Nodup := nd.filter f
  have count := nod.length_le_of_subset cover
  simp only [List.length_map, List.length_range', ← List.countP_eq_length_filter] at count
  exact (Nat.le_div_iff_mul_le hd).mp count

theorem count_union (xs : List Nat) (f g : Nat → Bool) :
    xs.countP (fun n => f n || g n) ≤ xs.countP f + xs.countP g := by
  induction xs with
  | nil => simp
  | cons a xs ih => cases hf : f a <;> cases hg : g a <;> simp [hf, hg] <;> omega

theorem count_imp (xs : List Nat) (f g : Nat → Bool) (h : ∀ n ∈ xs, f n = true → g n = true) :
    xs.countP f ≤ xs.countP g := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    have ha := h a (by simp)
    have ht := ih (fun n hn => h n (by simp [hn]))
    cases hf : f a <;> cases hg : g a <;> simp_all <;> omega

private theorem count_divisor_union (ds xs : List Nat) (u X : Nat)
    (hn : xs.Nodup) (hb : ∀ n ∈ xs, 0 < n ∧ n ≤ X) :
    xs.countP (fun n => ds.any (fun d => decide (u < d ∧ d ∣ n))) * u ≤ ds.length * X := by
  induction ds with
  | nil => simp
  | cons d ds ih =>
    let f := fun n => decide (u < d ∧ d ∣ n)
    let g := fun n => ds.any (fun v => decide (u < v ∧ v ∣ n))
    have step : xs.countP f * u ≤ X := by
      by_cases hd : u < d
      · have le := count_imp xs f (fun n => decide (d ∣ n)) (by simp [f, hd])
        exact Nat.le_trans (Nat.mul_le_mul le (Nat.le_of_lt hd))
          (count_multiples_scaled xs (by omega : 0 < d) hn hb)
      · simp [f, hd]
    have hu := Nat.mul_le_mul_right u (count_union xs f g)
    rw [Nat.add_mul] at hu
    change xs.countP (fun n => f n || g n) * u ≤ (ds.length+1)*X
    change xs.countP g * u ≤ ds.length * X at ih
    rw [Nat.add_mul, Nat.one_mul]
    omega

theorem large_gcd_count (xs : List Nat) {r u X : Nat} (hr : 0 < r) (nd : xs.Nodup)
    (bounds : ∀ n ∈ xs, 0 < n ∧ n ≤ X) :
    xs.countP (fun n => decide (u < n.gcd r)) * u ≤ (divisors r).length * X := by
  have le := count_imp xs (fun n => decide (u < n.gcd r))
    (fun n => (divisors r).any (fun d => decide (u < d ∧ d ∣ n))) (by
      intro n _ hg
      apply List.any_eq_true.mpr
      have dr := Nat.gcd_dvd_right n r
      have dp := Nat.gcd_pos_of_pos_right n hr
      have dl := Nat.le_of_dvd hr dr
      exact ⟨n.gcd r, List.mem_filter.mpr ⟨List.mem_range'_1.mpr ⟨by omega, by omega⟩,
        decide_eq_true dr⟩, decide_eq_true ⟨_root_.of_decide_eq_true hg, Nat.gcd_dvd_left n r⟩⟩)
  exact Nat.le_trans (Nat.mul_le_mul_right u le) (count_divisor_union _ _ _ _ nd bounds)

end TwoZoneZeroDensity1Plus1
