import Std

namespace AF2.Powers

/-- AC1 uses this fixed positive width in the old AB1 cut. -/
abbrev sigma : Rat := 1/256

/-- The additional inequality r+sigma<p ensures that the slow union contains the old cut
for large N, including the logarithmic D/Q loss. -/
structure Cuts (v r b p : Rat) : Prop where
  vPos : 0 < v
  vLt : v < 1/4
  rPos : 0 < r
  rLt : r < v
  bPos : 0 < b
  bLt : b < 1/2
  oldWidth : r+sigma < 1/4
  speedLo : r+sigma < p
  speedHi : p < v/2

/-- Power-priced rows with *all* fast stationary levels kept together. -/
structure Priced (v r b p saving : Rat) : Prop where
  largeG : saving ≤ r/2
  powers : saving ≤ v/4
  zero : saving ≤ (v-r)/2
  sparse : saving ≤ (1/2-v)/4
  oldHigh : saving ≤ b/2-3*r/2-3*sigma
  oldLow : saving ≤ v/2-2*r-3*sigma
  slow : saving ≤ v/2-p

theorem canonical_cuts : Cuts (15/64) (1/256) (59/256) (7/64) := by constructor <;> grind
theorem canonical_prices : Priced (15/64) (1/256) (59/256) (7/64) (1/512) := by
  constructor <;> grind

theorem canonical_best {s : Rat} (h : Priced (15/64) (1/256) (59/256) (7/64) s) :
    s ≤ 1/512 := by have := h.largeG; grind

/-- Positive dual weights 4/5 and 1/5 on the large-G and old-low rows. -/
theorem priced_dual {v r b p s : Rat} (h : Priced v r b p s) :
    s ≤ v/10 - 3*sigma/5 := by
  have := h.largeG
  have := h.oldLow
  grind

theorem fixed_v_optimum :
    Cuts (15/64) (27/640) (123/640) (15/256) ∧
    Priced (15/64) (27/640) (123/640) (15/256) (27/1280) := by
  constructor <;> constructor <;> grind

theorem fixed_v_best {r b p s : Rat} (h : Priced (15/64) r b p s) : s ≤ 27/1280 := by
  have := priced_dual h
  grind

theorem fixed_vp_optimum :
    Cuts (15/64) (1/64) (7/32) (7/64) ∧
    Priced (15/64) (1/64) (7/32) (7/64) (1/128) := by
  constructor <;> constructor <;> grind

theorem fixed_vp_best {r b s : Rat} (h : Priced (15/64) r b (7/64) s) : s ≤ 1/128 := by
  have := h.slow
  grind

theorem strict_ceiling {v r b p s : Rat} (c : Cuts v r b p) (h : Priced v r b p s) :
    s < 29/1280 := by
  have := priced_dual h
  have := c.vLt
  grind

/-- Every rational v in this half-open range attains the dual price at its own v. -/
theorem approaching (v : Rat) (lo : 15/64 ≤ v) (hi : v < 1/4) :
    let s := v/10-3*sigma/5
    Cuts v (2*s) (v-2*s) (v/4) ∧ Priced v (2*s) (v-2*s) (v/4) s := by
  dsimp only
  constructor <;> constructor <;> grind

theorem sharp_supremum {a : Rat} (ha : a < 29/1280) :
    ∃ v r b p s, Cuts v r b p ∧ Priced v r b p s ∧ a < s := by
  let v := max (15/64 : Rat) ((1/4+(10*a+6*sigma))/2)
  have lo : 15/64 ≤ v := by grind
  have hi : v < 1/4 := by grind
  exact ⟨v, _, _, _, _, (approaching v lo hi).1, (approaching v lo hi).2, by grind⟩

/-- AD2 (19), expanded spectral level; z is log_N k, a the Möbius length.
Only closed exponent inequalities are used. -/
def band (lam a speed z : Rat) : Rat :=
  let j := max 0 (z-lam)
  let t := speed + max 0 (speed-1/2)
  let b0 := min (2*lam-j) (t-2*j)
  let bz := min b0 (t+speed-a-j)
  min (1+bz/2) (1+max (lam-j) (2*lam-a)/2)

theorem band_upper {lam a speed z v : Rat}
    (hv : v ≤ 1/4) (ha : v ≤ a) (hl : lam ≤ 1/2) :
    band lam a speed z ≤ 1+(1-v)/2 := by grind [band]

/-- Interior level exponent above every proposed nonvacuous high-level cutoff. -/
theorem high_witness {v b : Rat} (hv : 0 < v) (hv' : v < 1/4)
    (_hb : 0 < b) (hb' : b < 1/2) :
    b < (b+1/2)/2 ∧ (b+1/2)/2 < 1/2 ∧
    band (1/2) v (3/4) ((b+1/2)/2) = 1+(1-v)/2 := by grind [band]

/-- The witness also satisfies the long-prime support of the expanded level.
beta = 1-v, gamma = 0; this is the g=d=1 multi-h face. -/
theorem witness_domain {v r b p : Rat} (c : Cuts v r b p) :
    v ≤ 1-v ∧ 1/2 < 1-v ∧ (b+1/2)/2 ≤ v+1/2 ∧
    (1/2 : Rat) ≤ 3/4 ∧ (3/4 : Rat) ≤ 1 ∧ p < 3/4 := by
  rcases c with ⟨_,_,_,_,_,_,_,_,_⟩
  grind

theorem no_positive_joint_price {v r b p s : Rat} (c : Cuts v r b p)
    (price : band (1/2) v (3/4) ((b+1/2)/2) ≤ 1-s) : s < -(3/8) := by
  have w := (high_witness c.vPos c.vLt c.bPos c.bLt).2.2
  have := c.vLt
  grind

theorem canonical_tail :
    let v : Rat := 15/64
    let r : Rat := 1/256
    1-min (r/2) (min (v/4) (min ((v-r)/2) ((1/2-v)/4))) = 511/512 := by grind

/-- Raw reported high-band exponent on the canonical witness. -/
theorem canonical_high :
    band (1/2) (15/64) (3/4) (((59/256)+1/2)/2) = 177/128 := by grind [band]

/-- For the specified band envelopes the negative price is also feasible. This
does not assert a lower bound for a signed band or for the sum of different bands. -/
theorem sharp_full_envelope (v : Rat) (lo : 15/64 ≤ v) (hi : v < 1/4) :
    let s := v/10-3*sigma/5
    Cuts v (2*s) (v-2*s) (v/4) ∧ Priced v (2*s) (v-2*s) (v/4) ((v-1)/2) ∧
    ∀ lam a speed z : Rat, lam ≤ 1/2 → v ≤ a → band lam a speed z ≤ 1-(v-1)/2 := by
  dsimp only
  refine ⟨(approaching v lo hi).1, ?_, ?_⟩
  · constructor <;> grind
  · intro lam a speed z hl ha
    have := band_upper (speed := speed) (z := z) (by grind : v ≤ 1/4) ha hl
    grind

end AF2.Powers
