import CenteredTailCancellation1Plus1.Upstream.MeanSquare

namespace AD2
open Std Lean.Grind TrackQ Dispersion
attribute [local instance] Semiring.natCast
variable {R : Type} [Field R]

def energy (n : Nat) (f : Nat → R) := sum n fun i => (f i)^2
def pairing (n : Nat) (f g : Nat → R) := sum n fun i => f i*g i

/-- Lagrange's identity over finite real coordinates, with no sign restriction on either side. -/
theorem lagrange (n : Nat) (f g : Nat → R) :
    2*(energy n f*energy n g - (pairing n f g)^2) =
    sum n (fun i => sum n (fun j => (f i*g j - f j*g i)^2)) := by
  let s := fun i j => (f i)^2*(g j)^2 + (g i)^2*(f j)^2 - 2*(f i*g i)*(f j*g j)
  have he : sum n (fun i => sum n (fun j => (f i*g j - f j*g i)^2)) =
      sum n (fun i => sum n (s i)) := by
    apply sum_congr
    intro i _
    apply sum_congr
    intro j _
    dsimp [s]; grind
  rw [he]
  simp only [s, sum_sub, sum_add, sum_scale]
  simp only [sum_scale_right, sum_scale, energy, pairing]
  grind

variable [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

theorem bilinear_cauchy (n : Nat) (f g : Nat → R) :
    (pairing n f g)^2 ≤ energy n f*energy n g := by
  have h := sum_nonneg (n := n) (fun i _ => sum_nonneg (n := n)
    (fun j _ => OrderedRing.sq_nonneg (a := f i*g j-f j*g i)))
  rw [← lagrange] at h
  grind

/-- A dual Gram bound on sampled rows suffices for primal synthesis. For Fourier
rows the dual Gram uses frequency differences and an ordinary Dirichlet kernel. -/
theorem primal_of_dual (I J : Nat) (A : Nat → Nat → R) (c : Nat → R) (D : R) (hD : 0 ≤ D)
    (dual : ∀ v : Nat → R, energy J (AC1.synthesis I (fun j i => A i j) v) ≤ D*energy I v) :
    energy I (AC1.synthesis J A c) ≤ D*energy J c := by
  let v := AC1.synthesis J A c
  let adj := AC1.synthesis I (fun j i => A i j) v
  have identity : pairing J c adj = energy I v := by
    unfold pairing adj AC1.synthesis
    simp only [← sum_scale]
    rw [sum_swap]
    apply sum_congr
    intro i _
    have he : sum J (fun j => c j*(A i j*v i)) =
        sum J (fun j => (A i j*c j)*v i) := sum_congr fun j _ => by grind
    rw [he,sum_scale_right]
    change v i * v i = (v i)^2
    grind
  have hv : 0 ≤ energy I v := sum_nonneg fun i _ => OrderedRing.sq_nonneg (a := v i)
  have hc : 0 ≤ energy J c := sum_nonneg fun j _ => OrderedRing.sq_nonneg (a := c j)
  have cauchy := bilinear_cauchy J c adj
  rw [identity] at cauchy
  have upper := OrderedRing.mul_le_mul_of_nonneg_left (dual v) hc
  change _ * energy J adj ≤ _ at upper
  by_cases pos : 0 < energy I v
  · change energy I v ≤ _
    apply (Field.IsOrdered.mul_le_mul_iff_of_pos_right pos).mp
    grind
  · have hzero : energy I v = 0 := by grind
    change energy I v ≤ _
    rw [hzero]
    exact OrderedRing.mul_nonneg hD hc

/-- A finite normalized Bessel bound for ONE divisor product K. The Gram hypotheses are
entrywise, for its sampled matrix; lifts have multiplicity at most K. -/
theorem one_divisor_bessel (I J : Nat) (A : Nat → Nat → R) (c : Nat → R)
    (mul : Nat → R) (M : Nat → Nat → R) (K X L : R) (hk : 0 ≤ K)
    (counts : ∀ i < I, mul i ≤ K)
    (entry : ∀ i < I, ∀ j < I,
      -M i j ≤ AC1.gram J (fun k a => A a k) i j ∧ AC1.gram J (fun k a => A a k) i j ≤ M i j)
    (rows : ∀ i < I, sum I (M i) ≤ L)
    (cols : ∀ j < I, sum I (fun i => M i j) ≤ L)
    (hL : K*L ≤ X) (hc : K*energy J c ≤ X) (hLpos : 0 ≤ L) (hX : 0 ≤ X) :
    K * sum I (fun i => mul i * (AC1.synthesis J A c i)^2) ≤ X^2 := by
  have lift := sum_mono (n := I) (fun i hi =>
    OrderedRing.mul_le_mul_of_nonneg_right (counts i hi)
      (OrderedRing.sq_nonneg (a := AC1.synthesis J A c i)))
  rw [sum_scale] at lift
  have hB := primal_of_dual I J A c L hLpos (fun v =>
    AC1.bessel J I (fun j i => A i j) v M L entry rows cols)
  unfold energy at hB
  have hprod := prod_le (OrderedRing.mul_nonneg hk hLpos) hX hL hc
  have h₁ := OrderedRing.mul_le_mul_of_nonneg_left lift hk
  have h₂ := OrderedRing.mul_le_mul_of_nonneg_left hB (OrderedRing.mul_nonneg hk hk)
  unfold energy at hprod
  grind

/-- Transfer a single fixed-product energy to a signed, normalized pairing.
K is a positive divisor product; Y is the normalization (N in the application). -/
theorem fixed_product_pairing (n : Nat) (f g : Nat → R) (K X Y value : R)
    (hk : 0 ≤ K) (left : K*energy n f ≤ X^2) (right : energy n g ≤ Y^2)
    (normalize : Y*value = pairing n f g) (hy : 0 < Y) : K*value^2 ≤ X^2 := by
  have hf : 0 ≤ energy n f := sum_nonneg (n := n) (fun i _ => OrderedRing.sq_nonneg (a := f i))
  have hfg := bilinear_cauchy n f g
  have hp := prod_le (OrderedRing.mul_nonneg hk hf) (OrderedRing.sq_nonneg (a := Y)) left right
  have hcs := OrderedRing.mul_le_mul_of_nonneg_left hfg hk
  apply (Field.IsOrdered.mul_le_mul_iff_of_pos_right (OrderedRing.mul_pos hy hy)).mp
  rw [← normalize] at hcs
  grind

/-- Exact failure of the putative harmonic-tail inference on (G,2G].
All energies are one, the fixed-g numerator is 2G, and their sum exceeds (2G)/G. -/
theorem dyadic_obstruction (G : Nat) (hG : 2 < G) :
    (∀ i < G, (G+1+i : Int)*1 ≤ 2*G) ∧
    (2*(G:Int)) < (G:Int)*sum G (fun _ => (1:Int)) := by
  constructor
  · intro i hi; omega
  · rw [sum_const,Int.mul_one]
    have := Int.mul_lt_mul_of_pos_left (show (2:Int) < G by omega) (show (0:Int) < G by omega)
    grind

end AD2
