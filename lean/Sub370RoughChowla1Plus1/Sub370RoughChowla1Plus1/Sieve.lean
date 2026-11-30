import Sub370RoughChowla1Plus1.Budgets

namespace Sub370RoughChowla1Plus1

def oddLog (v : Rat) : Nat → Rat
  | 0 => 0
  | j+1 => oddLog v j + v^(2*j+1)/((2*j:Nat)+1:Rat)

def lowerF (s : Rat) (k : Nat) := 2*(1-arg s)*oddLog (arg s) k

private theorem orderPow {a b : Rat} (ha : 0 ≤ a) (hab : a ≤ b) (j : Nat) : a^j ≤ b^j := by
  induction j with
  | zero => simp
  | succ j ih =>
    simp only [Rat.pow_succ]
    exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_right ih ha)
      (Rat.mul_le_mul_of_nonneg_left hab (Rat.pow_nonneg (Rat.le_trans ha hab)))

private theorem weighted_mono {a b : Rat} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1/2)
    (k : Nat) : (1-a)*oddLog a k ≤ (1-b)*oddLog b k := by
  have base := Rat.mul_nonneg (show 0 ≤ b-a by grind) (show 0 ≤ 1-a-b by grind)
  have ab : (1-a)*a ≤ (1-b)*b := by grind
  have bp := Rat.mul_nonneg (show 0 ≤ 1-b by grind) (Rat.le_trans ha hab)
  induction k with
  | zero => simp [oddLog]
  | succ j ih =>
    have pn : 0 < ((2*j:Nat)+1:Rat) := by
      have : 0 ≤ ((2*j:Nat):Rat) := Rat.natCast_nonneg
      grind
    have m := Rat.mul_le_mul_of_nonneg_right ab (Rat.pow_nonneg (n := 2*j) ha)
    have l := Rat.mul_le_mul_of_nonneg_left (orderPow ha hab (2*j)) bp
    have t : (1-a)*a*a^(2*j) ≤ (1-b)*b*b^(2*j) := by grind
    have e := Rat.mul_le_mul_of_nonneg_right t (Rat.le_of_lt (Rat.inv_pos.mpr pn))
    simp only [oddLog,Rat.div_def,Rat.pow_succ] at *
    grind

private theorem arg_data {s : Rat} (hs : 0 < s) (hs' : s ≤ 4) :
    0 ≤ arg s ∧ arg s ≤ 1/2 ∧ (arg s = 0 ∨ (1-arg s)*s = 2) := by
  have e := Rat.div_mul_cancel (a := s-2) (Rat.ne_of_gt hs)
  have v : (s-2)/s ≤ 1/2 := by apply Rat.le_of_mul_le_mul_right (c := s) _ hs; grind
  by_cases low : s ≤ 2
  · simp [arg,low]; decide +kernel
  · have nn : 0 ≤ (s-2)/s := Rat.mul_nonneg (by grind) (Rat.le_of_lt (Rat.inv_pos.mpr hs))
    simp [arg,low]; grind

private theorem arg_order {s t : Rat} (hs : 0 < s) (hst : s ≤ t) : arg s ≤ arg t := by
  have ht : 0 < t := by grind
  have a := Rat.div_mul_cancel (a := s-2) (Rat.ne_of_gt hs)
  have b := Rat.div_mul_cancel (a := t-2) (Rat.ne_of_gt ht)
  have m : (s-2)/s ≤ (t-2)/t := by
    apply Rat.le_of_mul_le_mul_right (c := s*t) _ (Rat.mul_pos hs ht)
    calc (s-2)/s*(s*t) = ((s-2)/s*s)*t := by grind
         _ = (s-2)*t := by rw [a]
         _ ≤ (t-2)*s := by grind
         _ = ((t-2)/t*t)*s := by rw [b]
         _ = (t-2)/t*(s*t) := by grind
  by_cases lt : t ≤ 2
  · simp [arg,lt,show s ≤ 2 by grind]
  · by_cases ls : s ≤ 2
    · simp [arg,lt,ls]
      exact Rat.mul_nonneg (by grind) (Rat.le_of_lt (Rat.inv_pos.mpr ht))
    · simpa [arg,ls,lt] using m

theorem lowerF_mono {s t : Rat} (hs : 0 < s) (hst : s ≤ t) (ht : t ≤ 4) (k : Nat) :
    lowerF s k ≤ lowerF t k := by
  have a := arg_data hs (Rat.le_trans hst ht)
  have b := arg_data (s := t) (by grind) ht
  have m := weighted_mono a.1 (arg_order hs hst) b.2.1 k
  unfold lowerF
  grind


/-- A lower endpoint bound on F and an upper endpoint bound on f give a
    lower slope throughout a delay interval on which F decreases and f increases. -/
theorem slope_from_endpoints {s S F f low high : Rat}
    (hs : 0 < s) (hS : s ≤ S) (hl : low ≤ F) (hu : f ≤ high)
    (hF : f ≤ F) : max 0 ((low-high)/S) ≤ (F-f)/s := by
  have hs' : 0 < S := by grind
  have d := Rat.div_mul_cancel (a := F-f) (Rat.ne_of_gt hs)
  have e := Rat.div_mul_cancel (a := low-high) (Rat.ne_of_gt hs')
  have pos : 0 ≤ (F-f)/s := Rat.mul_nonneg (by grind) (Rat.le_of_lt (Rat.inv_pos.mpr hs))
  have m := Rat.mul_le_mul_of_nonneg_left hS pos
  have v : (low-high)/S ≤ (F-f)/s := by
    apply Rat.le_of_mul_le_mul_right (c := S) _ hs'
    grind
  grind

/-- A recursive 2-dense split at the indicated outer and inner scales
    would force all three bins below twice the large-prime exponent. -/
theorem density_three_bins {d y r s p : Rat}
    (hd : d ≤ 989/1000) (hy : y ≤ 14/1000)
    (outer : 66/100-y ≤ r ∧ r ≤ 66/100)
    (inner : 33/100-y ≤ s ∧ s ≤ 33/100) (hp : 194/1000 ≤ p) :
    s < 2*p ∧ r-s < 2*p ∧ d-r < 2*p := by grind

theorem density_two_large {d y r s p : Rat}
    (hd : d ≤ 989/1000) (hy : y ≤ 14/1000)
    (outer : 59/100-y ≤ r ∧ r ≤ 59/100)
    (inner : 30/100-y ≤ s ∧ s ≤ 30/100) (hp : 319/1000 ≤ p) :
    s < p ∧ r-s < p ∧ d-r < 2*p := by grind

theorem density_pigeonhole {a b c : Nat} (h : 4 ≤ a+b+c) :
    2 ≤ a ∨ 2 ≤ b ∨ 2 ≤ c := by omega

def parityEndpoint : Rat := 19/96
def parityRight : Rat := parityEndpoint+1/10^6

theorem swapped_pin_window {q r : Rat} (h : parityEndpoint ≤ q)
    (h' : q ≤ parityRight) (l : 193/1000 ≤ r) (u : r ≤ 195/1000) :
    mixedLevel q ≤ 3*q ∧ 2*q ≤ mixedLevel r-r ∧ 5965/10000 ≤ mixedLevel r ∧
      mixedLevel q ≤ 19/32 ∧ mixedLevel r-q-r ≤ 21/100 := by
  unfold parityEndpoint parityRight at *; unfold parityEndpoint at *
  unfold mixedLevel kappa; grind

def referenceLoss : Rat :=
  let u := (3*parityRight-mixedLevel parityRight)/parityEndpoint
  2/(mixedLevel parityRight-parityRight)*u/(1-u)
def sliverLoss : Rat := 20*(3*parityRight-mixedLevel parityRight)/(2*(19/100))
def swappedCredit : Rat :=
  2*(mixedLevel (193/1000)-mixedLevel parityEndpoint)/(21/100)^2*(2/1000)/(195/1000)

theorem above_parity_surplus : 8/10000 < swappedCredit-referenceLoss-sliverLoss := by decide +kernel

end Sub370RoughChowla1Plus1
