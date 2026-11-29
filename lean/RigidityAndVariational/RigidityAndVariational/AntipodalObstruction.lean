import RigidityAndVariational.FiniteSum

namespace TrackL.Antipodal

abbrev Signs := Nat → Bool

def sign (b : Bool) : Rat := if b then 1 else -1

/-- The smaller endpoint indexes the sign shared by both members of an orbit. -/
private def oriented (N : Nat) (w : Nat → Rat) (ε : Signs) (n : Nat) : Rat :=
  if N < n then w n else
  if n < N-n then (1 + sign (ε n)) * w n else
  if N-n < n then (1 - sign (ε (N-n))) * w n else 0

def additiveConvolution (f g : Nat → Rat) (N : Nat) : Rat :=
  sum (N+1) fun n => f n * g (N-n)

private theorem oriented_midpoint (k : Nat) (w : Nat → Rat) (ε : Signs) :
    oriented (2*k) w ε k = 0 := by
  simp [oriented, show 2*k-k = k by omega, show ¬2*k < k by omega]

private theorem oriented_pair_zero {N n : Nat} (hn : n ≤ N) (w : Nat → Rat) (ε : Signs) :
    oriented N w ε n * oriented N w ε (N-n) = 0 := by
  have h := Nat.sub_sub_self hn
  by_cases hl : n < N-n
  · simp [oriented, show ¬N < n by omega, show ¬N < N-n by omega, h, hl,
      show ¬N-n < n by omega]
    cases ε n <;> simp [sign] <;> grind
  · by_cases hr : N-n < n
    · simp [oriented, show ¬N < n by omega, show ¬N < N-n by omega, h, hl, hr]
      cases ε (N-n) <;> simp [sign] <;> grind
    · simp [oriented, show ¬N < n by omega, show ¬N < N-n by omega, h, hl, hr]

def consSign (b : Bool) (ε : Signs) : Signs
  | 0 => b
  | i+1 => ε i

/-- Uniform mean over all 2^k choices for coordinates 0,...,k-1. -/
def cubeMean : Nat → (Signs → Rat) → Rat
  | 0, G => G (fun _ => false)
  | k+1, G =>
    (cubeMean k (fun ε => G (consSign false ε)) +
     cubeMean k (fun ε => G (consSign true ε))) / 2

theorem cubeMean_const (k) (c : Rat) : cubeMean k (fun _ => c) = c := by
  induction k <;> simp [cubeMean, *] <;> grind

theorem cubeMean_coordinate {k i} (hi : i < k) (g : Bool → Rat) :
    cubeMean k (fun ε => g (ε i)) = (g false + g true) / 2 := by
  induction k generalizing i with
  | zero => omega
  | succ k ih =>
    cases i with
    | zero => simp [cubeMean, consSign, cubeMean_const]
    | succ i =>
      simp [cubeMean, consSign, ih (by omega : i < k)]
      grind

private theorem oriented_mean (N n) (w : Nat → Rat) (hn : 2*n ≠ N) :
    cubeMean (N+1) (fun ε => oriented N w ε n) = w n := by
  by_cases ho : N < n
  · simp [oriented, ho, cubeMean_const]
  · by_cases hl : n < N-n
    · simp only [oriented, ho, ite_false, hl, ite_true]
      exact (cubeMean_coordinate (by omega : n < N+1) (fun b => (1 + sign b)*w n)).trans
        (by simp [sign]; grind)
    · simp only [oriented, ho, hl, ite_false, show N-n < n by omega, ite_true]
      exact (cubeMean_coordinate (by omega : N-n < N+1) (fun b => (1 - sign b)*w n)).trans
        (by simp [sign]; grind)

/-- Unpaired support points keep their given weights. Only a nontrivial pair
with two nonzero endpoints uses its shared random sign. -/
def weight (N : Nat) (w : Nat → Rat) (ε : Signs) (n : Nat) :=
  if 2*n ≠ N ∧ w (N-n) = 0 then w n else oriented N w ε n

theorem singleton_unchanged {N n} (w : Nat → Rat) (ε : Signs)
    (hn : 2*n ≠ N) (hw : w (N-n) = 0) : weight N w ε n = w n := by
  simp [weight,hn,hw]

theorem midpoint_zero (k) (w : Nat → Rat) (ε : Signs) : weight (2*k) w ε k = 0 := by
  simp [weight,oriented_midpoint]

private theorem weight_at_zero {N n} (w : Nat → Rat) (ε : Signs) (h : w n = 0) :
    weight N w ε n = 0 := by simp [weight,oriented,h]

theorem antipodal_pair_zero {N n} (hn : n ≤ N) (w : Nat → Rat) (ε : Signs) :
    weight N w ε n * weight N w ε (N-n) = 0 := by
  by_cases h : w n = 0
  · rw [weight_at_zero w ε h,Rat.zero_mul]
  by_cases h' : w (N-n) = 0
  · rw [weight_at_zero w ε h',Rat.mul_zero]
  simpa [weight,h,h',Nat.sub_sub_self hn] using oriented_pair_zero hn w ε

theorem antipodal_convolution_zero (N) (w : Nat → Rat) (ε : Signs) :
    additiveConvolution (weight N w ε) (weight N w ε) N = 0 := by
  exact (sum_congr (fun i hi => antipodal_pair_zero (by omega : i ≤ N) w ε)).trans (sum_zero _)

theorem antipodal_pointwise_mean (N n) (w : Nat → Rat) (hn : 2*n ≠ N) :
    cubeMean (N+1) (fun ε => weight N w ε n) = w n := by
  by_cases h : w (N-n) = 0
  · simp [weight,h,hn,cubeMean_const]
  · simpa [weight,h] using oriented_mean N n w hn

end TrackL.Antipodal

namespace TrackL.CrossTerm

open Lean.Grind Std
variable {R : Type} [CommRing R] [LE R] [LT R] [DecidableLE R]
  [IsLinearOrder R] [LawfulOrderLT R] [OrderedRing R]

def magnitude (a : R) := if 0 ≤ a then a else -a

/-- Three side lengths. This proof works in any ordered scalar ring. -/
theorem three_lengths {s m r : R} (hs : 0 ≤ s) (hm : 0 ≤ m) (hr : 0 ≤ r)
    (upper : r ≤ s+m) (lower : s ≤ r+m) :
    magnitude (r*r - s*s) ≤ 2*s*m + m*m := by
  have h₁ := OrderedRing.mul_nonneg (a := s+m-r) (b := s+m+r) (by grind) (by grind)
  have h₂ := OrderedRing.mul_nonneg (a := r+m-s) (b := s+r) (by grind) (by grind)
  have h₃ := OrderedRing.mul_nonneg (a := m) (b := s+m-r) hm (by grind)
  unfold magnitude
  split <;> grind

/-- Triangle inequality applied at S and at S-M. In particular this applies to
the norm metric in every real or complex Hilbert space. -/
theorem hilbert_cross_term {V : Type} (dist : V → V → R)
    (nonneg : ∀ x y, 0 ≤ dist x y) (symm : ∀ x y, dist x y = dist y x)
    (triangle : ∀ x y z, dist x z ≤ dist x y + dist y z) (O S M : V) :
    magnitude (dist S M * dist S M - dist O S * dist O S) ≤
      2 * dist O S * dist O M + dist O M * dist O M := by
  apply three_lengths (nonneg ..) (nonneg ..) (nonneg ..)
  · simpa only [symm S O] using triangle S O M
  · simpa only [symm M S, Semiring.add_comm (dist O M)] using triangle O M S

/-- In rational coordinates the cross term is the actual dot product. -/
def dot (n : Nat) (u v : Nat → Rat) := sum n fun i => u i * v i

theorem dot_cross_expansion (n) (u v : Nat → Rat) :
    dot n (fun i => u i-v i) (fun i => u i-v i) - dot n u u =
      dot n v v - 2 * dot n u v := by
  unfold dot
  rw [← sum_scale,← sum_sub,← sum_sub]
  exact sum_congr fun _ _ => by grind

private theorem dot_square_nonneg (n) (u : Nat → Rat) : 0 ≤ dot n u u :=
  sum_nonneg fun i _ => square_nonneg (u i)

/-- The finite dot-product Cauchy–Schwarz inequality, without square roots. -/
theorem dot_cauchy (n) (u v : Nat → Rat) : dot n u v ^ 2 ≤ dot n u u * dot n v v := by
  let a := dot n u u
  let b := dot n u v
  let c := dot n v v
  have non (t : Rat) := dot_square_nonneg n (fun i => u i + t*v i)
  have poly (t : Rat) : 0 ≤ a + 2*t*b + t^2*c := by
    have e : dot n (fun i => u i+t*v i) (fun i => u i+t*v i) = a + 2*t*b + t^2*c := by
      dsimp [a,b,c,dot]
      rw [← sum_scale,← sum_scale,← sum_add,← sum_add]
      exact sum_congr fun _ _ => by grind
    exact e ▸ non t
  change b^2 ≤ a*c
  have hc : 0 ≤ c := dot_square_nonneg n v
  by_cases h : c = 0
  · have e k (hk : k < n) : v k = 0 := by
      have ss := sum_mono (n := n) (f := fun i => if i=k then v k*v k else 0)
        (g := fun i => v i*v i) (fun i _ => by by_cases he : i=k <;> simp [he,square_nonneg])
      rw [sum_single,ite_eq_left hk] at ss
      change v k * v k ≤ c at ss
      have zz := Rat.le_antisymm (h ▸ ss) (square_nonneg _)
      exact (Rat.mul_eq_zero.mp zz).elim id id
    have hb : b=0 := (sum_congr (n := n) (f := fun i => u i * v i) (g := fun _ => 0)
      (fun i hi => by rw [e i hi,Rat.mul_zero])).trans (sum_zero _)
    rw [hb,h]; grind
  · have hp := poly (-(b/c))
    have cancel := Rat.div_mul_cancel (a := b) h
    have hn := Rat.mul_nonneg hp hc
    have he : (a + 2*(-(b/c))*b + (-(b/c))^2*c)*c = a*c-b^2 := by
      calc
        _ = a*c-2*((b/c)*c)*b+((b/c)*c)^2 := by grind
        _ = _ := by rw [cancel]; grind
    rw [he] at hn
    exact (Rat.le_iff_sub_nonneg _ _).2 hn

theorem inner_product_cross_term (n) (u v : Nat → Rat) {s m : Rat} (hs : 0 ≤ s) (hm : 0 ≤ m)
    (su : dot n u u = s^2) (mv : dot n v v = m^2) :
    magnitude (dot n (fun i => u i-v i) (fun i => u i-v i) - dot n u u) ≤ 2*s*m+m^2 := by
  rw [dot_cross_expansion,mv]
  have cs := dot_cauchy n u v
  rw [su,mv] at cs
  have hsm := Rat.mul_nonneg hs hm
  have bounds : -s*m ≤ dot n u v ∧ dot n u v ≤ s*m := by
    constructor
    · apply Classical.byContradiction
      intro h
      have hh := Rat.not_le.mp h
      have := Rat.mul_pos (a := -(dot n u v)-s*m) (b := -(dot n u v)+s*m) (by grind) (by grind)
      grind
    · apply Classical.byContradiction
      intro h
      have hh := Rat.not_le.mp h
      have := Rat.mul_pos (a := dot n u v-s*m) (b := dot n u v+s*m) (by grind) (by grind)
      grind
  have mpos := square_nonneg m
  unfold magnitude
  split <;> grind

/-- Equality for opposite rays of lengths s and m. -/
theorem opposite_ray_equality {s m : R} (hs : 0 ≤ s) (hm : 0 ≤ m) :
    magnitude ((s+m)*(s+m)-s*s) = 2*s*m+m*m := by
  have := OrderedRing.mul_nonneg (a := m) (b := 2*s+m) hm (by grind)
  unfold magnitude
  split <;> grind

/-- On the scalar Hilbert line take S=s and M=-c*S with c nonnegative. -/
theorem negative_multiple_sharp {s c : R} (hs : 0 ≤ s) (hc : 0 ≤ c) :
    magnitude ((s-(-c*s))*(s-(-c*s))-s*s) = 2*s*(c*s)+(c*s)*(c*s) := by
  have h := opposite_ray_equality hs (OrderedRing.mul_nonneg hc hs)
  have he : s-(-c*s) = s+c*s := by grind
  rwa [he]

end TrackL.CrossTerm
