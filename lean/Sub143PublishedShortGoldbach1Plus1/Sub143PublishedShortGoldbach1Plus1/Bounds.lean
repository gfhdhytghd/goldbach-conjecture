import Sub143PublishedShortGoldbach1Plus1.Profiles

namespace Sub143PublishedShortGoldbach1Plus1.Cert

theorem small_prime_band {k h : Rat} (hk : 12≤k) (hh : 0≤h ∧ h≤1/12)
    (floor : k*h≤1 ∧ 1≤(k+1)*h) :
    1-h≤2*k/23 ∧ 22/23≤2*k*h ∧ (2*k-1)*h≤1+2*(k-1)/23 := by
  have hc := Rat.mul_le_mul_of_nonneg_left (show h≤2/23 by grind) (show 0≤k-1 by grind)
  grind

theorem rational_margins :
    (332/4096:Rat) < 1/12 ∧ (17/192:Rat) < 364/4096 ∧
    (21/40:Rat)*(1/23)=21/920 ∧ (21/40:Rat)<263/500 ∧
    (1/23:Rat)<87/2000 ∧ (263/500:Rat)*(87/2000)<229/10000 ∧
    (21/920:Rat)<229/10000 ∧ (229/10000:Rat)<23/1000 ∧ (23/1000:Rat)<1/43 ∧
    (287497/300000:Rat)<23/24 ∧ (1/100:Rat)<1-944191237/1000000000-3/1000 := by decide +kernel

theorem watt_monotone {tau e f E F : Rat} (he : e≤E) (hf : f≤F)
    (hw : max tau E+max tau (2*F+tau/2)<2) :
    max tau e+max tau (2*f+tau/2)<2 := by grind

theorem min_chord (a b c d t : Rat) (ht : 0≤t ∧ t≤1) :
    (1-t)*min a b+t*min c d ≤ min ((1-t)*a+t*c) ((1-t)*b+t*d) := by
  have h0 : (0:Rat)≤1-t := by grind
  have ac := Rat.mul_le_mul_of_nonneg_left (show min a b≤a by grind) h0
  have bc := Rat.mul_le_mul_of_nonneg_left (show min a b≤b by grind) h0
  have cc := Rat.mul_le_mul_of_nonneg_left (show min c d≤c by grind) ht.1
  have dc := Rat.mul_le_mul_of_nonneg_left (show min c d≤d by grind) ht.1
  grind

/-- A separating level contradicts all strict fractional covers,
independently of the number of monomials in the proposed cover. -/
theorem weak_duality (rows : List (Rat × Rat × Rat))
    (h : ∀ t ∈ rows, 0≤t.1 ∧ t.2.1≤t.2.2) :
    (rows.map (fun t => t.1*t.2.1)).sum ≤ (rows.map (fun t => t.1*t.2.2)).sum := by
  induction rows with
  | nil => simp
  | cons x xs ih =>
    have hh := h x (by simp)
    have hp := Rat.mul_le_mul_of_nonneg_left hh.2 hh.1
    have hr := ih (fun t ht => h t (by simp [ht]))
    simp only [List.map_cons, List.sum_cons]
    grind

end Sub143PublishedShortGoldbach1Plus1.Cert
