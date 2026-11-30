import Sub5535TypeI2Centered1Plus1.Levels

namespace AN3.Levels

/-- Exponents are measured in units of 1/60000. No proper subset of the
three exponents has sum in the old open bilinear interval. -/
theorem triple_no_balanced : 26700<60000-33182 ∧ 33182<26700+6600 ∧ 6600+2*26700=60000 := by decide

/-- A concrete far and narrow chamber beyond the balanced-mask region.
The fifth power of the short polynomial and first power of each long one
suffice, uniformly in both the conductor-time height and the cardinality. -/
theorem asymmetric_rescue {t h r u v w : Rat}
    (time : t≤26910) (hl : t≤h) (hr : h≤30010) (rp : 0<r)
    (short : Bounds 33000 h r (5*u))
    (left : Bounds 26700 h r v) (right : Bounds 26700 h r w) :
    r<u+v+w+(h-t)/2 := by
  have su := short.mv
  have lm := left.mv
  have lc := left.cgl (by grind)
  have rm := right.mv
  have rc := right.cgl (by grind)
  grind

end AN3.Levels
