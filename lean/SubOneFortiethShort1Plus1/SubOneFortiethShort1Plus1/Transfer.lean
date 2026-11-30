import SubOneFortiethShort1Plus1.Shifts
import SubOneFortiethShort1Plus1.Weights

namespace SubOneFortiethShort1Plus1

private theorem prime_odd {p : Nat} (hp : p.Prime) (h2 : 2 < p) : p%2 = 1 := by
  apply Classical.byContradiction
  intro h
  have hd : 2 ∣ p := Nat.dvd_of_mod_eq_zero (by omega)
  have := ((prime_iff p).mp hp).2 2 hd
  omega

/-- Signed short weights in the small-summand band; q is the reflected shift. -/
def shortAt (Y z k n q : Nat) : Int :=
  if q ≤ n ∧ Y < n-q ∧ n-q ≤ 2*Y then shortWeight Y (n-q) z k else 0

theorem signed_hit {Y z k n q : Nat} (hY : 2 ≤ Y) (hq : q.Prime) (h2 : 2 < q)
    (hz : z+k ≤ Y+1) (hs : 2*Y < (z+k)*(z+k)) :
    shortAt Y z k n q ≤ (if hit Y n q then (1 : Int) else 0) := by
  unfold shortAt
  split
  next h =>
    have hm := (pointwise_weights Y (n-q) z k (by omega) (by omega) (by omega)).2
    by_cases hp : (n-q).Prime
    · have ho := prime_odd hp (by omega)
      have ho' := prime_odd hq h2
      have he : n%2 = 0 := by omega
      have hn : n-(n-q) = q := by omega
      have hh : hit Y n q = true := by
        apply decide_eq_true
        exact ⟨he, h.1, mem_summands.mpr ⟨h.2.1, h.2.2, by omega, hp, by simpa only [hn]⟩⟩
      simpa [hh, hp] using hm
    · have hh : hit Y n q = false := by
        cases hh : hit Y n q with
        | false => rfl
        | true => exact False.elim (hp (hit_prime hh).2.1)
      simpa [hp, hh] using hm
  next => split <;> decide

private theorem sum_le_count (xs : List Nat) (w : Nat → Int) (f : Nat → Bool)
    (h : ∀ n ∈ xs, w n ≤ if f n then 1 else 0) :
    (xs.map w).sum ≤ (xs.countP f : Int) := by
  induction xs with
  | nil => simp
  | cons n ns ih =>
    have hn := h n (by simp)
    have ht := ih (fun m hm => h m (by simp [hm]))
    cases hf : f n <;> simp [hf] at hn ⊢ <;> omega

private theorem retained_count (qs : List Nat) (bad : Nat → Bool) :
    qs.countP (fun q => decide q.Prime) ≤
      (qs.filter (fun q => decide q.Prime && !bad q)).length + qs.countP bad := by
  induction qs with
  | nil => simp
  | cons q qs ih =>
    by_cases hp : q.Prime <;> cases hb : bad q <;> simp [hp, hb] <;> omega

/-- The exception charge used for distinct shifts q ↦ U-q. -/
theorem reflected_exceptions {qs : List Nat} (U : Nat) (exceptions : List Nat)
    (nd : qs.Nodup) (below : ∀ q ∈ qs, q ≤ U) :
    qs.countP (fun q => exceptions.contains (U-q)) ≤ exceptions.length := by
  let bad := qs.filter fun q => exceptions.contains (U-q)
  have hnd : (bad.map (fun q => U-q)).Nodup := by
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp_of_mem (R := fun a b => a ≠ b) _ (List.Pairwise.filter _ nd)
    intro a b ha hb hab
    have := below a (List.mem_filter.mp ha).1
    have := below b (List.mem_filter.mp hb).1
    omega
  have sub : bad.map (fun q => U-q) ⊆ exceptions := by
    intro u hu
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hu
    simpa using (List.mem_filter.mp hq).2
  simpa [bad, List.countP_eq_length_filter] using hnd.length_le_of_subset sub

/-- The interval-dependent comparisons on a tile. G counts usable long shifts
after exceptions, and K bounds the signed short sum on each surviving row. -/
structure SieveBlock (targets : List Nat) (Y G K : Nat) where
  candidates : List Nat
  bad : Nat → Bool
  longZ : Nat
  longSteps : Nat
  shortZ : Nat
  shortSteps : Nat
  distinct : candidates.Nodup
  band : 2 ≤ Y ∧ shortZ+shortSteps ≤ Y+1 ∧ 2*Y < (shortZ+shortSteps)^2
  longBand : ∀ q ∈ candidates, 2 < q ∧ longZ+longSteps ≤ q ∧ q < (longZ+longSteps)^2
  longSum : (G + candidates.countP bad : Nat) ≤
    (candidates.map (fun q => longWeight q longZ longSteps)).sum
  shortSum : ∀ q ∈ candidates, q.Prime → bad q = false →
    (K : Int) ≤ (targets.map (fun n => shortAt Y shortZ shortSteps n q)).sum

theorem block_first_moment {xs : List Nat} {Y G K : Nat} (data : SieveBlock xs Y G K) :
    K*G ≤ mass (reps Y) xs := by
  let take := fun q => decide q.Prime && !data.bad q
  let good := data.candidates.filter take
  have count := sum_le_count data.candidates (fun q => longWeight q data.longZ data.longSteps)
    (fun q => decide q.Prime) (by
      intro q hq
      obtain ⟨h2, hz, hs⟩ := data.longBand q hq
      obtain ⟨h1, h2'⟩ := pointwise_weights Y q data.longZ data.longSteps
        (by omega) hz (by simpa [Nat.pow_two] using hs)
      simpa using Int.le_trans h1 h2')
  have enough : G ≤ good.length := by
    have h := data.longSum
    have r := retained_count data.candidates data.bad
    change G ≤ (data.candidates.filter (fun q => decide q.Prime && !data.bad q)).length
    omega
  apply Nat.le_trans (Nat.mul_le_mul_left K enough)
  apply first_moment_of_shifts xs good Y K (List.Pairwise.filter _ data.distinct)
  intro q hq
  obtain ⟨hq, ht⟩ := List.mem_filter.mp hq
  have flags : q.Prime ∧ data.bad q = false := by simpa [take] using ht
  have ls := data.shortSum q hq flags.1 flags.2
  have hs := sum_le_count xs (fun n => shortAt Y data.shortZ data.shortSteps n q)
    (fun n => hit Y n q) (fun _ _ => signed_hit data.band.1 flags.1 (data.longBand q hq).1
      data.band.2.1 (by simpa [Nat.pow_two] using data.band.2.2))
  omega

/-- Tiles may use different candidate shifts, exceptions, cutoffs, and floors. -/
theorem tiled_first_moment {Y : Nat} (tiles : List (List Nat)) (lower : List Nat → Nat)
    (data : ∀ xs ∈ tiles, ∃ G K, lower xs ≤ K*G ∧ Nonempty (SieveBlock xs Y G K)) :
    (tiles.map lower).sum ≤ mass (reps Y) tiles.flatten := by
  induction tiles with
  | nil => simp [mass]
  | cons xs tail ih =>
    obtain ⟨G, K, hs, ⟨block⟩⟩ := data xs (by simp)
    have h := Nat.le_trans hs (block_first_moment block)
    have h' := ih (fun ys hys => data ys (by simp [hys]))
    simpa [mass] using Nat.add_le_add h h'

/-- Apply every_window and consecutive_gap to this theorem. The two missing
distribution estimates occur explicitly in SieveBlock.longSum and shortSum. -/
theorem moments_from_signed_blocks {start B : Nat} {width scale level : Nat → Nat}
    (hB : 0 < B) (hW : ∀ X, start ≤ X → 0 < width X)
    (hD : ∀ X, start ≤ X → 0 < level X)
    (cover : ∀ X, start ≤ X → ∃ (tiles : List (List Nat)) (lower : List Nat → Nat),
      tiles.flatten = window X (width X) ∧ 2*level X*width X ≤ (tiles.map lower).sum ∧
      ∀ xs ∈ tiles, ∃ G K, lower xs ≤ K*G ∧ Nonempty (SieveBlock xs (scale X) G K))
    (squares : ∀ X, start ≤ X →
      energy (reps (scale X)) (window X (width X)) ≤ B*level X*level X*width X) :
    WindowMoments start B width scale level := by
  refine ⟨hB, hW, hD, ?_, squares⟩
  intro X hX
  obtain ⟨tiles, lower, whole, bound, blocks⟩ := cover X hX
  rw [← whole]
  exact Nat.le_trans bound (tiled_first_moment tiles lower blocks)

end SubOneFortiethShort1Plus1
