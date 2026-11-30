import Sub38PubSub370RoughChowla1Plus1.Dispersion

namespace Sub38PubSub370RoughChowla1Plus1

/-- Published Type I, with the length boundary included. -/
theorem higher_density_ceiling {delta sigma gain : Rat}
    (hd : 0 ≤ delta) (hs : gain ≤ sigma)
    (tests : 27*gain+15*delta+5*sigma ≤ 1 ∨
             28*gain+16*delta+4*sigma ≤ 1 ∨
             (80/3*gain+16*delta+34/9*sigma ≤ 1 ∧ 32*gain+18*delta+2*sigma ≤ 1)) :
    1/2+gain ≤ 17/32 := by grind

theorem maynard_ceiling {nu g v : Rat} (h : (2+12*g)/5 ≤ v)
    (hn : v+2*g ≤ nu) (hm : v ≤ 1-nu) : 1/2+g ≤ 9/17 := by grind

/-- The four power tests obtained from the ABL quintilinear estimate.
    y is an upper exponent for the frequency BEFORE multiplication by the target. -/
def PublishedSplit (n a b c : Rat) : Prop :=
  0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ a ≤ n ∧ 2*n+b+2*c ≤ 1 ∧
  kappa*(1+max 0 (2*n+2*c+3*b-1)) + n+a+5*b+2*c ≤ 2 ∧
  2*n+a+4*b+3*c ≤ 2

def pubMixed (b : Rat) := min ((1+b)/2) ((2-(3+kappa)*b)/(2+2*kappa))

theorem published_middle {n b t : Rat} (hn : 0 ≤ n) (hn' : n ≤ 1/3)
    (ht : 11/20 ≤ t) (hm : t ≤ pubMixed b) (lb : 3/25 ≤ b) (ub : b ≤ 1/5) :
    PublishedSplit n n b (t-n-b) := by
  unfold pubMixed kappa at hm
  unfold PublishedSplit kappa
  grind

theorem published_floor {n b : Rat} (hn : 0 ≤ n) (hn' : n ≤ 1/3)
    (lb : 1/10 ≤ b) (ub : b ≤ 1/5) :
    PublishedSplit n n b (11/20-n-b) := by unfold PublishedSplit kappa; grind

theorem published_diag_empty {n t : Rat} (h : n ≤ 1/3) (h' : t ≤ 3/5) :
    n+t ≤ 14/15 := by grind

theorem combined_pin_split {q r n t : Rat} (hn : 0 ≤ n) (hn' : n ≤ 1/3)
    (l : 3/25 ≤ q+r) (h : q+r ≤ 1/5) (ht : 27/50 ≤ t)
    (good : t ≤ mixedLevel (q+r)) : Disperses n n (q+r) (t-n-(q+r)) :=
  pinned_split hn hn' l h (by grind) good

theorem seed_middle {n b : Rat} (hn : 0 ≤ n) (hn' : n ≤ 1/3)
    (hb : 7/50 ≤ b) (hb' : b ≤ 4275/20000) :
    Disperses n n b (57/100-n-b) := by unfold Disperses kappa; grind

theorem seed_pair {p r : Rat} (hp : 4275/20000-7/50 ≤ p) (hr : 4275/20000-7/50 ≤ r)
    (hp' : p ≤ 267/2500) (hr' : r ≤ 267/2500) :
    7/50 ≤ p+r ∧ p+r ≤ 4275/20000 := by grind

theorem pin_in_periphery {n q b : Rat} (hq : q ≤ 141/1000) (hb : b ≤ 4275/20000) :
    q ≤ n ∨ q ≤ 57/100-b-n := by grind

theorem greedy_one {x y p : Rat} (h : 2*p ≤ x+y) : p ≤ x ∨ p ≤ y := by grind

theorem greedy_failure {a b c p A B t : Rat} (hb : b ≤ B) (failed : B < b+p)
    (hp : p ≤ 4275/20000-B) (first : A < a+p) (hsq : a+b+c+2*p ≤ t) :
    B < b+p ∧ b+p ≤ 4275/20000 ∧ c ≤ t-A-(b+p) := by grind

/-- Bin transport for an ordered prefix. The tail obeys the two-bin invariant. -/
def SquareTail (room : Rat) : List Rat → Prop
  | [] => True
  | p::ps => 2*p ≤ room ∧ SquareTail (room-p) ps

inductive Packs : List Rat → Rat → Rat → Prop where
  | nil {a c} (ha : 0 ≤ a) (hc : 0 ≤ c) : Packs [] a c
  | left {p ps a c} : Packs ps (a-p) c → Packs (p::ps) a c
  | right {p ps a c} : Packs ps a (c-p) → Packs (p::ps) a c

theorem pack_tail {ps : List Rat} {a c : Rat} (ha : 0 ≤ a) (hc : 0 ≤ c)
    (sq : SquareTail (a+c) ps) : Packs ps a c := by
  induction ps generalizing a c with
  | nil => exact .nil ha hc
  | cons p ps ih =>
    change 2*p ≤ a+c ∧ SquareTail (a+c-p) ps at sq
    rcases greedy_one sq.1 with l|r
    · apply Packs.left
      apply ih (by grind) hc
      rw [show a-p+c=a+c-p by grind]
      exact sq.2
    · apply Packs.right
      apply ih ha (by grind)
      rw [show a+(c-p)=a+c-p by grind]
      exact sq.2

end Sub38PubSub370RoughChowla1Plus1
