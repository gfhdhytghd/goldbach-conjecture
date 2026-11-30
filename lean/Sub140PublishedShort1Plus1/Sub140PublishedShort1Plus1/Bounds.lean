import Sub140PublishedShort1Plus1.Check

namespace Sub140PublishedShort1Plus1.Certificate

/-- Cross-multiplication inequalities for the published four-case estimate.
The floor choice k=floor(1/h) supplies the two hypotheses on k*h. -/
theorem small_prime_band {k h : Rat} (hh : 0≤h ∧ h≤391/4096)
    (band : k*h≤1 ∧ 1≤k*h+h) (hk : k=10 ∨ 11≤k) :
    1-h≤2*k*(1/22) ∧ 1-1/22≤2*k*h ∧
    2*(k-1)*(1-1/22)≤(2*k-1)*(1-h) := by
  rcases hk with rfl | hk
  · grind
  · have h1 := Rat.mul_le_mul_of_nonneg_right hk hh.1
    have hh' : h≤(2:Rat)/22 := by grind
    have h2 := Rat.mul_le_mul_of_nonneg_left hh' (show 0≤k-1 by grind)
    grind

theorem guth_maynard_inverse {d l r τ : Rat}
    (H : r≤max (2*d) (max (4*d-2*l/5) (τ+4*d-8*l/5))) :
    min r (min (r/2+l/5) ((r-τ)/2+4*l/5))≤2*d := by grind

theorem jutila_three_inverse {d l r τ : Rat}
    (H : r≤max (2*d) (max (τ-2*l+(6-2/3)*d) (τ-6*l+24*d))) :
    min r (min ((r-τ+2*l)/(3-1/3)) ((r-τ)/12+l/2))≤2*d := by grind

theorem classical_inverse {d l r τ : Rat}
    (mv : r≤max (2*d) (τ-l+2*d)) (mh : r≤max (2*d) (τ-2*l+6*d)) :
    min r (r-τ+l)≤2*d ∧ min r ((r-τ+2*l)/3)≤2*d := by grind

theorem watt_monotone {τ e f E F : Rat} (he : e≤E) (hf : f≤F)
    (hw : max τ E+max τ (2*F+τ/2)<2) :
    max τ e+max τ (2*f+τ/2)<2 := by grind

theorem comparison_margins :
    (391/4096:Rat)<20/209 ∧ (21/40:Rat)*(1/22)=21/880 ∧
    (21/40:Rat)<263/500 ∧ (1/22:Rat)<91/2000 ∧
    (263/500:Rat)*(91/2000)<3/125 ∧ (21/880:Rat)<3/125 ∧
    (3/125:Rat)<26/1075 ∧ (26/1075:Rat)<1/40 ∧
    (159483121/200000000:Rat)+36983199/200000000=2455829/2500000 ∧
    (1:Rat)-2455829/2500000=44171/2500000 ∧
    (1/100:Rat)<44171/2500000-3/1000 := by decide +kernel

theorem local_long_slacks :
    let b : Rat := 1049/2000
    (3*b-1)/2-(1/3-(2*b-1))=29/12000 ∧
      (3*b-1)/2-((2-2*b)/3-(2*b-1))=3/160 := by decide +kernel

/-- These inequalities justify the two directions of integer rounding. -/
theorem rounding (a b : Nat) (hb : 0<b) :
    a/b*b≤a ∧ a≤ceilDiv a b*b := by
  have h := Nat.mod_lt (a+b-1) hb
  have e := Nat.mod_add_div (a+b-1) b
  rw [Nat.mul_comm b] at e
  exact ⟨Nat.div_mul_le_self a b, by unfold ceilDiv; omega⟩

/-- The minimum of two affine functions is above the chord between any two
endpoints. Repetition applies to every method and every vertex mixture. -/
theorem min_chord (a b c d t : Rat) (ht : 0≤t ∧ t≤1) :
    (1-t)*min a b+t*min c d ≤ min ((1-t)*a+t*c) ((1-t)*b+t*d) := by
  have h0 : (0:Rat)≤1-t := by grind
  have ac := Rat.mul_le_mul_of_nonneg_left (show min a b≤a by grind) h0
  have bc := Rat.mul_le_mul_of_nonneg_left (show min a b≤b by grind) h0
  have cc := Rat.mul_le_mul_of_nonneg_left (show min c d≤c by grind) ht.1
  have dc := Rat.mul_le_mul_of_nonneg_left (show min c d≤d by grind) ht.1
  grind

private theorem le_quot {x y d : Rat} (hd : 0<d) : x≤y/d ↔ x*d≤y := by
  rw [← Rat.not_lt, Rat.div_lt_iff hd, Rat.not_lt]

private theorem quot_le {x y d : Rat} (hd : 0<d) : x/d≤y ↔ x≤y*d := by
  rw [← Rat.not_lt, Rat.lt_div_iff hd, Rat.not_lt]

/-- The assumed Buchstab bound is either 71/125 or the reciprocal of the
actual ratio. In the latter case w*max(ql,cl) ≤ qu on the entire active cell. -/
theorem omega_upper_sound (cl ql qu : Nat) (hq : 0<ql) (w : Rat) (hw : w≤1)
    (envelope : w≤71/125 ∨ w*((max ql cl : Nat):Rat)≤(qu:Rat)) :
    w≤((omegaUpper cl ql qu).1:Rat)/((omegaUpper cl ql qu).2:Rat) := by
  let d := max ql cl
  have hdn : 0<d := by dsimp [d]; omega
  have hd : (0:Rat)<(d:Rat) := Rat.natCast_lt_natCast.mpr hdn
  have hw' : w≤71/125 ∨ w≤(qu:Rat)/(d:Rat) := envelope.elim Or.inl
    (fun h => Or.inr ((le_quot hd).mpr h))
  by_cases h : qu≥d
  · simp only [omegaUpper, ← show d=max ql cl from rfl, ite_eq_left h]
    grind
  · by_cases h' : 125*qu≤71*d
    · have t := Rat.natCast_le_natCast.mpr h'
      simp only [Rat.natCast_mul] at t
      have he : (qu:Rat)/(d:Rat)≤71/125 := (quot_le hd).mpr (by grind)
      simp only [omegaUpper, ← show d=max ql cl from rfl, ite_eq_right h, ite_eq_left h']
      grind
    · have t := Rat.natCast_lt_natCast.mpr (Nat.lt_of_not_ge h')
      simp only [Rat.natCast_mul] at t
      have he : (71/125:Rat)≤(qu:Rat)/(d:Rat) := (le_quot hd).mpr (by grind)
      simp only [omegaUpper, ← show d=max ql cl from rfl, ite_eq_right h, ite_eq_right h']
      grind

end Sub140PublishedShort1Plus1.Certificate
