import Sub143PublishedShortGoldbach1Plus1.Buchstab

namespace Sub143PublishedShortGoldbach1Plus1

private theorem small_sift {r m : Nat} (h : 2 ≤ m) (h' : m < r) : sift r m = 0 := by
  obtain ⟨p, hp, hd⟩ := prime_factor h
  have hm := Nat.le_of_dvd (by omega : 0 < m) hd
  have hn : ¬ Rough r m := fun H => H ⟨p, by omega⟩ hp hd
  simp [sift, hn]

/-- The unit cofactor does not occur here since r < m. This pruning is used twice. -/
theorem prunable {r m : Nat} (hlt : r < m) (h : m < r*r) :
    term r m (sift r (m/r)) = 0 := by
  by_cases he : r.Prime ∧ r ∣ m
  · obtain ⟨k, hk⟩ := he.2
    have hr : 0 < r := by have := he.1.1; omega
    have heq : m/r=k := by rw [hk, Nat.mul_div_cancel_left _ hr]
    have h1 : 2 ≤ k := by
      cases k with
      | zero => simp_all
      | succ k => cases k with
        | zero => simp_all
        | succ k => omega
    have h2 : k < r := by
      apply Nat.lt_of_not_ge
      intro hf
      have := Nat.mul_le_mul_left r hf
      omega
    simp [term, he, heq, small_sift h1 h2]
  · simp [term, he]

def pruned (r m a : Nat) := if r*r≤m then term r m a else 0

def upperDebit (z m k : Nat) :=
  strip z (fun r => pruned r m (sift z (m/r))) k

def fourthLoss (z m k : Nat) :=
  strip z (fun r => pruned r m (loss z (m/r) (r-z))) k

theorem debit_exact {z m k : Nat} (hm : z+k≤m) :
    upperDebit z m k = loss z m k + fourthLoss z m k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have ih' := ih (by omega)
    have hh := buchstab z (m/(z+k)) k
    have cut := prunable (r := z+k) (m := m) (by omega)
    simp only [upperDebit, loss, fourthLoss, strip, Nat.add_sub_cancel_left] at *
    by_cases hs : (z+k)*(z+k)≤m
    · by_cases h : (z+k).Prime ∧ z+k ∣ m <;> simp [pruned, term, hs, h] at * <;> omega
    · have hz := cut (by omega)
      simp only [pruned, ite_eq_right hs, Nat.add_zero, hz] at *
      omega

/-- A second square-root prune for the inner, positive t-branch. -/
theorem pruned_loss {z u k : Nat} (hu : z+k≤u) :
    loss z u k = strip z (fun t => pruned t u (sift t (u/t))) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have ih' := ih (by omega)
    by_cases h : (z+k)*(z+k)≤u
    · simp only [loss, strip, pruned, ite_eq_left h] at *
      omega
    · have hz := prunable (r := z+k) (m := u) (by omega) (by omega)
      simp only [loss, strip, pruned, ite_eq_right h, hz, Nat.add_zero] at *
      omega

/-- Reverse Buchstab on the remaining cofactor separates its primes from its
composites at any exact square-root cutoff, also for perfect squares. -/
theorem reverse_residual {q m k : Nat} (hm : 2≤m) (hZ : q+k≤m) (hs : m<(q+k)*(q+k)) :
    sift q m = (if m.Prime then 1 else 0) + loss q m k := by
  have h := buchstab q m k
  simpa only [sift, detection hm hZ hs] using h

private theorem strip_mono (z k : Nat) {f g : Nat → Nat} (h : ∀ r, f r≤g r) :
    strip z f k ≤ strip z g k := by
  induction k with
  | zero => exact Nat.le_refl 0
  | succ k ih => exact Nat.add_le_add ih (h _)

def chosenLoss (z m k : Nat) (choose : Nat → Bool) :=
  strip z (fun r => if choose r then term r m (sift r (m/r)) else 0) k

theorem chosen_le (z m k : Nat) (choose : Nat → Bool) : chosenLoss z m k choose ≤ loss z m k := by
  apply strip_mono
  intro r
  split <;> omega

def selectedFourth (z m k : Nat) (keep : Nat → Bool) :=
  strip z (fun r => pruned r m (chosenLoss z (m/r) (r-z) (fun t => keep r || keep t))) k

theorem selectedFourth_le (z m k : Nat) (keep : Nat → Bool) :
    selectedFourth z m k keep ≤ fourthLoss z m k := by
  apply strip_mono
  intro r
  have h := chosen_le z (m/r) (r-z) (fun t => keep r || keep t)
  by_cases hs : r*r≤m <;> by_cases hp : r.Prime ∧ r ∣ m <;> simp [pruned, term, hs, hp, h]

def selectedReverse (q m k : Nat) (keep : Nat → Bool) :=
  if 2≤m ∧ q+k≤m ∧ m<(q+k)*(q+k) then chosenLoss q m k keep else 0

theorem selectedReverse_le (q m k : Nat) (keep : Nat → Bool) :
    selectedReverse q m k keep ≤ sift q m := by
  unfold selectedReverse
  split
  · rename_i h
    have he := reverse_residual h.1 h.2.1 h.2.2
    have := chosen_le q m k keep
    omega
  · omega

inductive Action where
  | drop | direct | reverse (k : Nat) (keep : Nat → Bool) | expand (keep : Nat → Bool)

def localWeight (how : Action) (z q m : Nat) : Int :=
  match how with
  | .drop => 0
  | .direct => sift q m
  | .reverse k keep => selectedReverse q m k keep
  | .expand keep => if q≤m then (sift z m : Int)-upperDebit z m (q-z)+selectedFourth z m (q-z) keep else 0

def localLoss (how : Action) (z q m : Nat) : Nat :=
  match how with
  | .drop => sift q m
  | .direct => 0
  | .reverse k keep => sift q m - selectedReverse q m k keep
  | .expand keep => if q≤m then fourthLoss z m (q-z) - selectedFourth z m (q-z) keep else sift q m

theorem local_exact (how : Action) {z q m : Nat} (hq : z≤q) :
    localWeight how z q m + localLoss how z q m = (sift q m : Int) := by
  have hz : z+(q-z)=q := by omega
  cases how with
  | drop => simp [localWeight, localLoss]
  | direct => simp [localWeight, localLoss]
  | reverse k keep =>
    have := selectedReverse_le q m k keep
    simp only [localWeight, localLoss]
    omega
  | expand keep =>
    by_cases hm : q≤m
    · have h := debit_exact (z := z) (k := q-z) (m := m) (by omega)
      have b := buchstab z m (q-z)
      have hle := selectedFourth_le z m (q-z) keep
      simp only [localWeight, localLoss, ite_eq_left hm, hz] at *
      omega
    · simp [localWeight,localLoss,hm]

def stripInt (z : Nat) (f : Nat → Int) : Nat → Int
  | 0 => 0
  | k+1 => stripInt z f k + f (z+k)

private theorem split_strip (z k : Nat) (a : Nat → Int) (b f : Nat → Nat)
    (h : ∀ p, z≤p → p<z+k → a p+b p=(f p : Int)) :
    stripInt z a k + strip z b k = (strip z f k : Int) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have H := h (z+k) (by omega) (by omega)
    have I := ih (fun p h1 h2 => h p h1 (by omega))
    simp only [stripInt, strip, Int.natCast_add] at *
    omega

def termInt (p n : Nat) (a : Int) := if p.Prime ∧ p ∣ n then a else 0

def posWeight (sel : Nat → Nat → Nat → Action) (z p u : Nat) : Int :=
  stripInt z (fun q => termInt q u (localWeight (sel p q (u/q)) z q (u/q))) (p-z)

def posLoss (sel : Nat → Nat → Nat → Action) (z p u : Nat) : Nat :=
  strip z (fun q => term q u (localLoss (sel p q (u/q)) z q (u/q))) (p-z)

private theorem pos_exact (sel : Nat → Nat → Nat → Action) (z p u : Nat) :
    posWeight sel z p u + posLoss sel z p u = (loss z u (p-z) : Int) := by
  apply split_strip
  intro q hq _
  have h := local_exact (sel p q (u/q)) (m := u/q) hq
  by_cases d : q.Prime ∧ q ∣ u <;> simp [term, termInt, d, h]

def minorant (sel : Nat → Nat → Nat → Action) (z n k : Nat) : Int :=
  (sift z n : Int)-debit z n k +
    stripInt z (fun p => termInt p n (posWeight sel z p (n/p))) k

def totalLoss (sel : Nat → Nat → Nat → Action) (z n k : Nat) : Nat :=
  strip z (fun p => term p n (posLoss sel z p (n/p))) k

theorem prime_ledger (sel : Nat → Nat → Nat → Action) {z n k : Nat}
    (hn : 2≤n) (hZ : z+k≤n) (hsq : n<(z+k)*(z+k)) :
    minorant sel z n k + totalLoss sel z n k = (if n.Prime then (1 : Int) else 0) := by
  have p : stripInt z (fun p => termInt p n (posWeight sel z p (n/p))) k +
      totalLoss sel z n k = (pairCredit z n k : Int) := by
    apply split_strip
    intro p _ _
    by_cases h : p.Prime ∧ p ∣ n <;> simp [term, termInt, h, pos_exact]
  have h := two_step z n k
  have hd := detection hn hZ hsq
  by_cases hp : n.Prime <;> simp [sift, hd, hp] at h ⊢ <;>
    unfold minorant <;> simp only [sift] at * <;> omega

theorem sound_minorant (sel : Nat → Nat → Nat → Action) {z n k : Nat}
    (hn : 2≤n) (hZ : z+k≤n) (hsq : n<(z+k)*(z+k)) :
    minorant sel z n k ≤ (if n.Prime then (1 : Int) else 0) := by
  have := prime_ledger sel hn hZ hsq
  omega


end Sub143PublishedShortGoldbach1Plus1
