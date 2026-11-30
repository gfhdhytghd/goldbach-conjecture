import Sub143PublishedShortGoldbach1Plus1.Moments

namespace Sub143PublishedShortGoldbach1Plus1

def hit (Y n q : Nat) : Bool :=
  decide (n%2 = 0 ∧ q ≤ n ∧ n-q ∈ summands Y n)

theorem hit_prime {Y n q : Nat} (hh : hit Y n q) :
    q.Prime ∧ (n-q).Prime ∧ n%2 = 0 ∧ Y < n-q ∧ n-q ≤ 2*Y := by
  have h := of_decide_eq_true hh
  obtain ⟨he, hq, hm⟩ := h
  have hp := mem_summands.mp hm
  have hn : n-(n-q) = q := by omega
  exact ⟨hn ▸ hp.2.2.2.2, hp.2.2.2.1, he, hp.1, hp.2.1⟩

theorem reflected_count_le {qs : List Nat} (nd : qs.Nodup) (Y n : Nat) :
    qs.countP (hit Y n) ≤ reps Y n := by
  by_cases he : n%2 = 0
  · simp only [List.countP_eq_length_filter, reps, he, ite_true]
    let rows := qs.filter (hit Y n)
    have hh {q : Nat} (hq : q ∈ rows) : q ≤ n ∧ n-q ∈ summands Y n := by
      exact (of_decide_eq_true (List.mem_filter.mp hq).2 :
        n%2 = 0 ∧ q ≤ n ∧ n-q ∈ summands Y n).2
    have hnd : (rows.map (fun q => n-q)).Nodup := by
      apply List.pairwise_map.mpr
      apply List.Pairwise.imp_of_mem (R := fun a b => a ≠ b) _ (List.Pairwise.filter _ nd)
      intro a b ha hb hab
      have := (hh ha).1
      have := (hh hb).1
      omega
    have sub : rows.map (fun q => n-q) ⊆ summands Y n := by
      intro p hp
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
      exact (hh hq).2
    simpa [rows] using hnd.length_le_of_subset sub
  · simp [reps, he, hit]

private theorem row_add (f : Nat → Bool) (g : Nat → Nat) (xs : List Nat) :
    mass (fun n => (if f n then 1 else 0) + g n) xs = xs.countP f + mass g xs := by
  induction xs with
  | nil => simp [mass]
  | cons n xs ih =>
    cases hf : f n <;> simp [mass, hf] at ih ⊢ <;> omega

theorem transpose (f : Nat → Nat → Bool) (xs qs : List Nat) :
    mass (fun n => qs.countP (f n)) xs = mass (fun q => xs.countP (fun n => f n q)) qs := by
  induction qs with
  | nil => induction xs <;> simp_all [mass]
  | cons q qs ih =>
    simp only [List.countP_cons, mass, List.map_cons, List.sum_cons] at ih ⊢
    have ha := row_add (fun n => f n q) (fun n => qs.countP (f n)) xs
    simpa [mass, Nat.add_comm] using ha.trans (by rw [mass, ih])

private theorem mass_le {f g : Nat → Nat} {xs : List Nat} (h : ∀ n ∈ xs, f n ≤ g n) :
    mass f xs ≤ mass g xs := by
  induction xs with
  | nil => simp [mass]
  | cons n xs ih =>
    exact Nat.add_le_add (h n (by simp)) (ih (fun m hm => h m (by simp [hm])))

/-- qs contains the surviving distinct prime shifts. Each row counts
actual targets, with the evenness and both primality tests inside hit. -/
theorem first_moment_of_shifts (xs qs : List Nat) (Y K : Nat)
    (nd : qs.Nodup) (lower : ∀ q ∈ qs, K ≤ xs.countP (fun n => hit Y n q)) :
    K*qs.length ≤ mass (reps Y) xs := by
  have h := mass_le lower
  have const_sum : mass (fun _ => K) qs = K*qs.length := by
    clear h nd lower
    induction qs <;> simp_all [mass, Nat.mul_add, Nat.add_comm]
  rw [const_sum, ← transpose (hit Y) xs qs] at h
  exact Nat.le_trans h (mass_le (fun n _ => reflected_count_le nd Y n))

/-- The surviving rows, the row count, and the square bound are the only
interval-dependent inputs. For a tiled window they may be supplied per tile. -/
theorem moments_from_prime_rows {start B : Nat} {width scale level : Nat → Nat}
    (hB : 0 < B) (hW : ∀ X, start ≤ X → 0 < width X)
    (hD : ∀ X, start ≤ X → 0 < level X)
    (rows : ∀ X, start ≤ X → ∃ (qs : List Nat) (K : Nat), qs.Nodup ∧
      2*level X*width X ≤ K*qs.length ∧
      ∀ q ∈ qs, K ≤ (window X (width X)).countP (fun n => hit (scale X) n q))
    (squares : ∀ X, start ≤ X →
      energy (reps (scale X)) (window X (width X)) ≤ B*level X*level X*width X) :
    WindowMoments start B width scale level := by
  refine ⟨hB, hW, hD, ?_, squares⟩
  intro X hX
  obtain ⟨qs, K, nd, total, lower⟩ := rows X hX
  exact Nat.le_trans total (first_moment_of_shifts _ qs _ K nd lower)

end Sub143PublishedShortGoldbach1Plus1
