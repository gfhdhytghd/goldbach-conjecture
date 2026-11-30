import Init

namespace SubOneFortiethShort1Plus1.Regions

/-- Length inequalities for the four-case mean-value argument on M and P^k.
Here k is an integer in the analytic application. -/
theorem short_power_band {k h s : Rat} (hs : 1/22 ≤ s)
    (hh : 0 ≤ h ∧ h ≤ 1/10) (cut : 19*h ≤ 1+18*s)
    (band : k*h ≤ 1 ∧ 1 ≤ k*h+h) (hk : k = 10 ∨ 11 ≤ k) :
    1-h ≤ 2*k*s ∧ 1-s ≤ 2*k*h ∧
    2*(k-1)*(1-s) ≤ (2*k-1)*(1-h) := by
  rcases hk with rfl | hk
  · grind
  · have h1 := Rat.mul_le_mul_of_nonneg_right hk hh.1
    have h2 := Rat.mul_le_mul_of_nonneg_right hk (show 0 ≤ s by grind)
    have hh' : h ≤ 2*s := by grind
    have h3 := Rat.mul_le_mul_of_nonneg_left hh' (show 0 ≤ k-1 by grind)
    grind

theorem short_endpoints :
    (1+18*(1/22 : Rat))/19 = 20/209 ∧
    (1+18*(2/43 : Rat))/19 = 79/817 ∧
    (1+18*(9/194 : Rat))/19 = 178/1843 ∧
    (1/10 : Rat) < 9/85 ∧ (1-1/10 : Rat)/18 > 2/43 ∧
    (1/10 : Rat) > 79/817 := by decide +kernel

/-- The two exponent comparisons on BHP pp. 550 and 551. -/
theorem bhp_comparisons (b : Rat) :
    (1/3-(2*b-1) ≤ (3*b-1)/2 ↔ 11/21 ≤ b) ∧
    ((2-2*b)/3-(2*b-1) ≤ (3*b-1)/2 ↔ 13/25 ≤ b) ∧
    ∀ r : Rat, (r-(2*b-1) < (3*b-1)/2 ↔ r < (7*b-3)/2) := by
  constructor
  · grind
  constructor <;> grind

theorem audited_product_table :
    (21/40 : Rat)*(1/20) = 21/800 ∧ (1/40 : Rat) < 21/800 ∧
    (21/40 : Rat)*(2/43) = 21/860 ∧ (21/860 : Rat) < 1/40 ∧
    (13/25 : Rat)*(1/20) = 13/500 ∧ (13/25 : Rat)*(2/43) = 26/1075 ∧
    (519/1000 : Rat)*(1/22) = 519/22000 ∧ (519/22000 : Rat) < 3/125 ∧
    (3/125 : Rat) < 26/1075 := by decide +kernel

/-- Products are thresholds with a strict scale choice. -/
theorem strict_product {b y s theta : Rat} (hy : b < y) (hs : 0 < s)
    (ht : y*s < theta) : b*s < theta := by
  have h := Rat.mul_lt_mul_of_pos_right hy hs
  grind

theorem watt_short {t m h : Rat} (ht : 0 ≤ t ∧ t < 1)
    (hm : 2*m+t < 2) (hh : 8*h ≤ t) :
    max t (2*m) + max t (4*h+t/2) < 2 := by grind

theorem watt_long {t m h : Rat} (ht : 0 ≤ t ∧ 2*t < 1)
    (hm : m+t < 1) (hh : 4*h ≤ t) :
    2*max t m + max t (2*h+t/2) + max t h < 2 := by grind

/-- Outer positive leaf. Its residual prime has length exponent c. -/
theorem triple_leaf {a b c : Rat} (ha : 478/1000 ≤ a ∧ a ≤ 479/1000)
    (hb : 201/1000 ≤ b ∧ b ≤ 202/1000) (hs : a+b+c = 1) :
    b < c ∧ c < a ∧ a < 1/2 ∧ 1/5 < b ∧
    21/22 < 2*a ∧ 21/22 < 3*c ∧ 21/22 < 5*b := by grind

/-- Inner positive leaf. The distinguished first sieve prime is the third
listed size (c), and the second sieve prime has size r. -/
theorem six_leaf {a b c d e r : Rat}
    (ha : 509/2000 ≤ a ∧ a ≤ 511/2000) (hb : 459/2000 ≤ b ∧ b ≤ 461/2000)
    (hc : 385/2000 ≤ c ∧ c ≤ 387/2000) (hd : 321/2000 ≤ d ∧ d ≤ 323/2000)
    (hr : 59/2000 ≤ r ∧ r ≤ 61/2000) (ht : a+b+c+d+e+r = 1) :
    1/40 < r ∧ r < e ∧ e < d ∧ d < c ∧ c < 1/5 ∧ c < b ∧ b < a ∧
    481/1000 < a+b ∧ 481/1000 < c+d+e ∧ r < 1/22 := by grind

def gm (t a v : Rat) : Rat :=
  max (2*a-2*v) (max (18*a/5-4*v) (t+12*a/5-4*v))

theorem gm_short {a v w : Rat}
    (ha : 7495/10000 ≤ a ∧ a ≤ 7505/10000)
    (hv : 562/1000 ≤ v ∧ v ≤ 563/1000) (hw : 1745/10000 ≤ w ∧ w ≤ 1755/10000) :
    gm (21/22) a v + 2*(v+w) < 199/100 := by unfold gm; grind

theorem gm_long {a v w : Rat}
    (ha : 3998/10000 ≤ a ∧ a ≤ 4002/10000)
    (hv : 2998/10000 ≤ v ∧ v ≤ 3002/10000) (hw : 4498/10000 ≤ w ∧ w ≤ 4502/10000) :
    gm (481/1000) a v + v+w < 199/200 := by unfold gm; grind

/-- At equal individual raw-height deficits 1/12, a power product of
total degree j has deficit j/12 even for slightly unequal lengths. -/
def portfolio (t l j : Rat) : Rat :=
  min (max (j/6) (t-l+j/6))
    (min (max (j/6) (t-2*l+j/2))
      (max (j/6) (max (j/3-2*l/5) (t-8*l/5+j/3))))

theorem balanced_short {l : Rat} (j : Nat) (ht : 1 ≤ j)
    (hlen : l ≤ (1/3+1/1000)*(j : Rat)) : 1/2 ≤ portfolio (41/43) l j := by
  by_cases h : j ≥ 3
  · have h' : (3 : Rat) ≤ (j : Rat) := Rat.natCast_le_natCast.mpr h
    unfold portfolio; grind
  · have hj : j = 1 ∨ j = 2 := by omega
    rcases hj with rfl | rfl <;> unfold portfolio <;> grind

theorem balanced_long {l : Rat} (j : Nat) (ht : 1 ≤ j)
    (hlen : l ≤ (1/3+1/1000)*(j : Rat)) : 1/4 ≤ portfolio (12/25) l j := by
  by_cases h : j ≥ 2
  · have h' : (2 : Rat) ≤ (j : Rat) := Rat.natCast_le_natCast.mpr h
    unfold portfolio; grind
  · have hj : j = 1 := by omega
    subst j; unfold portfolio; grind

private theorem between_bounds {lo hi cap : Rat} (h1 : lo < hi) (h2 : lo < cap) :
    ∃ x : Rat, lo < x ∧ x < hi ∧ x < cap := by
  exact ⟨(lo+min hi cap)/2, by grind⟩

/-- Full feasibility of the two strict choices used in the block proof. -/
theorem feasible_scales {b s theta : Rat} (hb : 0 < b ∧ b < 1)
    (hs : 0 < s ∧ s < 1/2) :
    b*s < theta ↔ ∃ y beta : Rat, b < y ∧ y < 1 ∧ s < beta ∧ beta < 1/2 ∧ y*beta < theta := by
  constructor
  · intro ht
    have hl : b < theta/s := (Rat.lt_div_iff hs.1).mpr ht
    obtain ⟨y, hy⟩ := between_bounds hb.2 hl
    have hyp : 0 < y := by grind
    have hy' := (Rat.lt_div_iff hs.1).mp hy.2.2
    have hbeta : s < theta/y := (Rat.lt_div_iff' hyp).mpr hy'
    obtain ⟨beta, hbet⟩ := between_bounds hs.2 hbeta
    exact ⟨y, beta, hy.1, hy.2.1, hbet.1, hbet.2.1, (Rat.lt_div_iff' hyp).mp hbet.2.2⟩
  · rintro ⟨y, beta, hby, _, hsb, _, ht⟩
    have hy : 0 < y := by grind
    have h1 := Rat.mul_lt_mul_of_pos_right hby hs.1
    have h2 := Rat.mul_lt_mul_of_pos_left hsb hy
    grind

theorem breakpoints :
    (1/40 : Rat)/(21/40) = 1/21 ∧ (26/1075 : Rat)/(21/40) = 208/4515 ∧
    (3/125 : Rat)/(21/40) = 8/175 ∧ (26/1075 : Rat)/(13/25) = 2/43 := by decide +kernel

/-- The strict long-exponent improvement recorded by Pintz has no numerical
size in that source. Here d is a rational strictly inside the available slack. -/
theorem qualitative_long_slack (d : Rat) (hd : 0 < d ∧ d < 1/1000) :
    let b := 21/40-d
    let theta := 21/800-d/40
    b*(1/20) = 21/800-d/20 ∧ b*(1/20) < theta ∧ theta < 21/800 ∧
      1/40 < theta ∧ 13/25 < b ∧
      ∃ y beta : Rat, b < y ∧ y < 1 ∧ 1/20 < beta ∧ beta < 1/2 ∧ y*beta < theta := by
  dsimp only
  refine ⟨by grind, by grind, by grind, by grind, by grind, ?_⟩
  apply (feasible_scales (b := 21/40-d) (s := 1/20) (by grind) (by decide +kernel)).mp
  grind

theorem leaf_mass_arithmetic :
    (1/1000 : Rat)^2 / ((479/1000)*(202/1000)*(321/1000)) = 500/15529659 ∧
    (1/1000 : Rat)^5 /
      ((511/2000)*(461/2000)*(387/2000)*(323/2000)*(61/2000)*(267/2000))
      = 64000/479596946369877 := by decide +kernel

end SubOneFortiethShort1Plus1.Regions
