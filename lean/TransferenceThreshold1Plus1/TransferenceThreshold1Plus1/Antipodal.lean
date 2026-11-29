import TransferenceThreshold1Plus1.Basic

namespace TransferenceThreshold1Plus1

/-- A rational complementary pair need not have zero product. Here the two endpoints
    are Boolean, with the rational midpoint specified separately. N = 2k+2. -/
def antipodal (k : Nat) (pick : Nat → Bool) (mid : Rat) (n : Nat) : Rat :=
  if n = k+1 then mid
  else if 0 < n ∧ n ≤ k then (if pick n then 1 else 0)
  else if k+1 < n ∧ n < 2*k+2 then (if pick (2*k+2-n) then 0 else 1)
  else 0

theorem antipodal_range (k : Nat) (pick : Nat → Bool) (v : Rat) (hv : 0 ≤ v ∧ v ≤ 1)
    (n : Nat) : 0 ≤ antipodal k pick v n ∧ antipodal k pick v n ≤ 1 := by
  unfold antipodal
  split <;> first | exact hv | (repeat' split) <;> decide

/-- Any reflection-complementary rational weights have this mass. -/
theorem complementary_mass {k} (g : Nat → Rat)
    (hp : ∀ n, 0 < n → n ≤ k → g n + g (2*k+2-n) = 1) :
    sumTo (2*k+1) g = (k : Rat) + g (k+1) := by
  rw [sumTo_pairs, sumTo_congr hp, sumTo_const]
  grind

theorem antipodal_endpoints {k n} (pick : Nat → Bool) (v : Rat) (hn : 0 < n) (hk : n ≤ k) :
    (antipodal k pick v n = 1 ∧ antipodal k pick v (2*k+2-n) = 0) ∨
    (antipodal k pick v n = 0 ∧ antipodal k pick v (2*k+2-n) = 1) := by
  have h : k+1 < 2*k+2-n := by omega
  have h' : 2*k+2-n < 2*k+2 := by omega
  cases hp : pick n <;> simp [antipodal, hp, hn, hk, h, h',
    show n ≠ k+1 by omega, show 2*k+2-n ≠ k+1 by omega,
    show ¬ (2*k+2-n ≤ k) by omega, show 2*k+2-(2*k+2-n) = n by omega]

theorem antipodal_mass (k : Nat) (pick : Nat → Bool) (v : Rat) :
    sumTo (2*k+1) (antipodal k pick v) = (k : Rat) + v := by
  rw [complementary_mass, show antipodal k pick v (k+1) = v by simp [antipodal]]
  intro n hn hk
  rcases antipodal_endpoints pick v hn hk with ⟨a,b⟩ | ⟨a,b⟩ <;> rw [a,b] <;> grind

/-- Works for any selector, independently of its origin. -/
theorem antipodal_off_midpoint {k n} (pick : Nat → Bool) (v : Rat)
    (hn : 0 < n) (hN : n < 2*k+2) (hmid : n ≠ k+1) :
    antipodal k pick v n * antipodal k pick v (2*k+2-n) = 0 := by
  by_cases hk : n ≤ k
  · rcases antipodal_endpoints pick v hn hk with ⟨a,b⟩ | ⟨a,b⟩ <;> rw [a,b] <;> grind
  · have h := antipodal_endpoints pick v (show 0 < 2*k+2-n by omega)
        (show 2*k+2-n ≤ k by omega)
    rw [show 2*k+2-(2*k+2-n) = n by omega] at h
    rcases h with ⟨a,b⟩ | ⟨a,b⟩ <;> rw [a,b] <;> grind

theorem antipodal_convolution (k : Nat) (pick : Nat → Bool) (v : Rat) :
    conv (2*k+2) (antipodal k pick v) (antipodal k pick v) = v*v := by
  unfold conv
  rw [show 2*k+2-1 = 2*k+1 by omega, sumTo_pairs]
  have hz : sumTo k (fun n => antipodal k pick v n * antipodal k pick v (2*k+2-n) +
        antipodal k pick v (2*k+2-n) * antipodal k pick v (2*k+2-(2*k+2-n))) = 0 := by
    rw [sumTo_congr (g := fun _ => (0 : Rat)), sumTo_const]
    · grind
    · intro n hn hk
      rw [show 2*k+2-(2*k+2-n) = n by omega, Rat.mul_comm (antipodal k pick v (2*k+2-n)),
          antipodal_off_midpoint pick v hn (by omega) (by omega)]
      grind
  rw [hz, show 2*k+2-(k+1) = k+1 by omega]
  simp [antipodal, Rat.zero_add]

theorem antipodal_barrier (k : Nat) (pick : Nat → Bool) :
    sumTo (2*k+1) (antipodal k pick 0) = (k : Rat) ∧
    conv (2*k+2) (antipodal k pick 0) (antipodal k pick 0) = 0 := by
  rw [antipodal_mass, antipodal_convolution]; grind

theorem exact_half_midpoint (k : Nat) (pick : Nat → Bool) :
    sumTo (2*k+1) (antipodal k pick (1/2)) = (k : Rat) + 1/2 ∧
    conv (2*k+2) (antipodal k pick (1/2)) (antipodal k pick (1/2)) = 1/4 := by
  rw [antipodal_mass, antipodal_convolution]; grind

/-- A representation theorem for arbitrary rational weights with Boolean lower
    endpoints and complementary partners; the upper endpoints are then Boolean too. -/
theorem boolean_complementary_convolution {k} (g : Nat → Rat)
    (hp : ∀ n, 0 < n → n ≤ k → g n + g (2*k+2-n) = 1)
    (hb : ∀ n, 0 < n → n ≤ k → g n = 0 ∨ g n = 1) :
    sumTo (2*k+1) g = (k : Rat)+g (k+1) ∧ conv (2*k+2) g g = g (k+1)*g (k+1) := by
  refine ⟨complementary_mass g hp, ?_⟩
  unfold conv
  rw [show 2*k+2-1 = 2*k+1 by omega, sumTo_pairs,
    show 2*k+2-(k+1) = k+1 by omega, sumTo_congr (g := fun _ => (0 : Rat)), sumTo_const]
  · grind
  · intro n hn hk
    have := hp n hn hk
    rw [show 2*k+2-(2*k+2-n) = n by omega]
    rcases hb n hn hk with h | h <;> grind

theorem off_midpoint_sum_zero (k : Nat) (pick : Nat → Bool) (v : Rat) :
    sumTo (2*k+1) (fun n => if n = k+1 then 0 else
      antipodal k pick v n * antipodal k pick v (2*k+2-n)) = 0 := by
  rw [sumTo_congr (g := fun _ => (0 : Rat)), sumTo_const]
  · grind
  · intro n hn hN
    split
    · rfl
    · next h => exact antipodal_off_midpoint pick v hn (by omega) h

/-- Sharp positive correction when density 1/2 includes the unique fixed point. -/
theorem half_mass_minimum {k} (g : Nat → Rat)
    (hr : ∀ n, 0 < n → n < 2*k+2 → 0 ≤ g n ∧ g n ≤ 1)
    (hm : sumTo (2*k+1) g = (k : Rat) + 1/2) : 1/4 ≤ conv (2*k+2) g g := by
  let pairSum := fun n => g n + g (2*k+2-n)
  let pairProd := fun n => g n * g (2*k+2-n) + g (2*k+2-n) * g n
  have hd : 0 ≤ sumTo k (fun n => pairProd n + (1-pairSum n)) := by
    apply sumTo_nonneg
    intro n hn hk
    have a := hr n hn (by omega)
    have b := hr (2*k+2-n) (by omega) (by omega)
    have h₁ := Rat.mul_nonneg a.1 b.1
    have h₂ := Rat.mul_nonneg (show 0 ≤ 1-g n by grind) (show 0 ≤ 1-g (2*k+2-n) by grind)
    dsimp [pairProd, pairSum]; grind
  have hs : sumTo k (fun n => 1-pairSum n) + sumTo k pairSum = (k : Rat) := by
    rw [← sumTo_add, sumTo_congr (g := fun _ => (1 : Rat)), sumTo_const]
    · grind
    · intro n _ _; grind
  rw [sumTo_add] at hd
  have hmass : sumTo k pairSum + g (k+1) = (k : Rat)+1/2 := (sumTo_pairs k g).symm.trans hm
  have hc : conv (2*k+2) g g = sumTo k pairProd + g (k+1)*g (k+1) := by
    unfold conv
    rw [show 2*k+2-1 = 2*k+1 by omega, sumTo_pairs, show 2*k+2-(k+1) = k+1 by omega]
    congr 1
    apply sumTo_congr
    intro n _ hn
    simp only [pairProd, show 2*k+2-(2*k+2-n) = n by omega]
  have hsq := Lean.Grind.OrderedRing.sq_nonneg (a := g (k+1) - 1/2)
  grind

end TransferenceThreshold1Plus1
