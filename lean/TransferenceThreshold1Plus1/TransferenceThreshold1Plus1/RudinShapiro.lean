import TransferenceThreshold1Plus1.Antipodal

namespace TransferenceThreshold1Plus1.RudinShapiro

open Std Lean.Grind

/-- true represents the sign +1. The first half selects the lower endpoints. -/
def words : Nat → List Bool × List Bool
  | 0 => ([true],[true])
  | d+1 =>
    let (p,q) := words d
    (p ++ q, p ++ q.map Bool.not)

theorem word_lengths (d : Nat) :
    (words d).1.length = 2^d ∧ (words d).2.length = 2^d := by
  induction d with
  | zero => decide
  | succ d ih => simp [words, ih.1, ih.2, Nat.pow_succ, Nat.mul_two]

abbrev C (K : Type u) := K × K
variable {K : Type u} [CommRing K]

private def plus (a b : C K) : C K := (a.1+b.1,a.2+b.2)
private def minus (a b : C K) : C K := (a.1-b.1,a.2-b.2)
private def neg (a : C K) : C K := (-a.1,-a.2)
private def times (a b : C K) : C K := (a.1*b.1-a.2*b.2,a.1*b.2+a.2*b.1)
def conjugate (a : C K) : C K := (a.1,-a.2)
def energy (a : C K) : K := a.1^2+a.2^2

def cpower (z : C K) : Nat → C K
  | 0 => (1,0)
  | k+1 => times z (cpower z k)

private def signed (b : Bool) (a : C K) : C K := if b then a else neg a

/-- Ordinary signed polynomial at a complex coordinate pair. -/
def poly (z : C K) : List Bool → C K
  | [] => (0,0)
  | b::bs => plus (signed b (1,0)) (times z (poly z bs))

private theorem poly_append (z : C K) (xs ys : List Bool) :
    poly z (xs++ys) = plus (poly z xs) (times (cpower z xs.length) (poly z ys)) := by
  induction xs with
  | nil =>
    apply Prod.ext <;> simp [poly, cpower, plus, times] <;> grind
  | cons b bs ih =>
    simp only [List.cons_append, List.length_cons, poly, ih, cpower]
    apply Prod.ext <;> simp only [plus, times] <;> grind

private theorem poly_flip (z : C K) (xs : List Bool) :
    poly z (xs.map Bool.not) = neg (poly z xs) := by
  induction xs with
  | nil => apply Prod.ext <;> simp [poly, neg] <;> grind
  | cons b bs ih =>
    cases b <;> apply Prod.ext <;> simp [poly, ih, signed, plus, times, neg] <;> grind

private theorem energy_mul (a b : C K) : energy (times a b) = energy a * energy b := by
  simp only [energy, times]; grind

private theorem unit_power {z : C K} (hz : energy z = 1) (k : Nat) :
    energy (cpower z k) = 1 := by
  induction k with
  | zero => simp only [energy, cpower]; grind
  | succ k ih => rw [cpower, energy_mul, hz, ih]; grind

private theorem parallelogram (a b : C K) :
    energy (plus a b) + energy (minus a b) = 2*(energy a + energy b) := by
  simp only [energy, plus, minus]; grind

/-- Golay complementary-pair identity at every unit phase, including cyclic characters. -/
theorem complementary_energy (d : Nat) (z : C K) (hz : energy z = 1) :
    energy (poly z (words d).1) + energy (poly z (words d).2) = 2*(2:K)^d := by
  induction d with
  | zero => simp only [words, poly, signed, plus, times, energy]; grind
  | succ d ih =>
    simp only [words, poly_append, poly_flip]
    have opposite (a b c : C K) : plus a (times b (neg c)) = minus a (times b c) := by
      apply Prod.ext <;> simp only [plus, times, neg, minus] <;> grind
    rw [opposite, parallelogram, energy_mul, unit_power hz, Semiring.pow_succ]
    grind

/-- Twice the centered Fourier coefficient: each chosen sign contributes
    ±(left-right); successive phases are (left*z, right*w). -/
def pairInner (z w left right : C K) : List Bool → C K
  | [] => (0,0)
  | b::bs => plus (signed b (minus left right))
      (pairInner z w (times left z) (times right w) bs)

private theorem pairInner_poly (z w left right : C K) (bs : List Bool) :
    pairInner z w left right bs = minus (times left (poly z bs)) (times right (poly w bs)) := by
  induction bs generalizing left right with
  | nil => apply Prod.ext <;> simp only [pairInner, poly, minus, times] <;> grind
  | cons b bs ih =>
    cases b <;> apply Prod.ext <;>
      simp [pairInner, poly, ih, signed, plus, minus, times, neg] <;> grind

def pick (d n : Nat) : Bool := (words d).1[n-1]?.getD false

/-- N=2*2^d+2. At |z|=1 the phases start at z and z^(N-1) and walk
    in opposite directions. This is the direct paired DFT of 2g-window. -/
def centeredTwice (d : Nat) (z : C K) : C K :=
  pairInner z (conjugate z) z (cpower z (2*2^d+1)) (words d).1

private def consecutive (start : Nat) : Nat → (Nat → C K) → C K
  | 0, _ => (0,0)
  | l+1, f => plus (f start) (consecutive (start+1) l f)

/-- Both coordinates of the ordinary Fourier inner product, in reflection-pair
    order. For a Boolean f on the punctured interval the two signs are 2f-1;
    the missing midpoint contributes zero to 2f-window. -/
def centeredDft (k : Nat) (f : Nat → Rat) (z : C K) : C K :=
  consecutive 1 k fun n =>
    plus (signed (decide (f n = 1)) (cpower z n))
         (signed (decide (f (2*k+2-n) = 1)) (cpower z (2*k+2-n)))

private theorem advance (z : C K) (j : Nat) : times (cpower z j) z = cpower z (j+1) := by
  apply Prod.ext <;> simp only [cpower, times] <;> grind

private theorem retreat (z : C K) (hz : energy z = 1) (j : Nat) :
    times (cpower z (j+1)) (conjugate z) = cpower z j := by
  have unit : times z (conjugate z) = (1,0) := by
    apply Prod.ext <;> simp only [energy, times, conjugate] at hz ⊢ <;> grind
  have reassoc (a b c : C K) : times (times a b) c = times b (times a c) := by
    apply Prod.ext <;> dsimp [times] <;> grind
  rw [cpower, reassoc, unit]
  apply Prod.ext <;> dsimp [times] <;> grind

private theorem physical_term (k n : Nat) (p : Nat → Bool) (hn : 0 < n) (hk : n ≤ k)
    (left right : C K) :
    plus (signed (decide (antipodal k p 0 n = 1)) left)
      (signed (decide (antipodal k p 0 (2*k+2-n) = 1)) right) =
      signed (p n) (minus left right) := by
  have e : 2*k+2-(2*k+2-n) = n := by omega
  cases hb : p n <;>
    simp [antipodal, hn, hk, e, hb, show n ≠ k+1 by omega,
      show 2*k+2-n ≠ k+1 by omega, show ¬ (2*k+2-n ≤ k) by omega,
      show k+1 < 2*k+2-n by omega, show 2*k+2-n < 2*k+2 by omega,
      signed, plus, minus, neg] <;> grind

private theorem direct_inner (k : Nat) (p : Nat → Bool) (z : C K) (hz : energy z = 1)
    (bs : List Bool) (s : Nat) (hs : 0 < s) (hlen : s+bs.length ≤ k+1)
    (bits : ∀ j, j < bs.length → bs[j]? = some (p (s+j))) :
    pairInner z (conjugate z) (cpower z s) (cpower z (2*k+2-s)) bs =
    consecutive s bs.length (fun n =>
      plus (signed (decide (antipodal k p 0 n = 1)) (cpower z n))
        (signed (decide (antipodal k p 0 (2*k+2-n) = 1)) (cpower z (2*k+2-n)))) := by
  induction bs generalizing s with
  | nil => rfl
  | cons b bs ih =>
    simp only [List.length_cons] at hlen bits ⊢
    have head : b = p s := by simpa using bits 0 (by omega)
    have tail (j) (hj : j < bs.length) : bs[j]? = some (p (s+1+j)) := by
      simpa [show s+1+j = s+(j+1) by omega] using bits (j+1) (by omega)
    have back : times (cpower z (2*k+2-s)) (conjugate z) = cpower z (2*k+2-(s+1)) := by
      exact (show 2*k+2-s = (2*k+2-(s+1))+1 by omega) ▸ retreat z hz (2*k+2-(s+1))
    rw [pairInner, consecutive, advance, back, ih (s+1) (by omega) (by omega) tail,
      physical_term k s p hs (by omega), head]

theorem centered_is_dft (d : Nat) (z : C K) (hz : energy z = 1) :
    centeredTwice d z = centeredDft (2^d) (antipodal (2^d) (pick d) 0) z := by
  have len := (word_lengths d).1
  have bits (j) (hj : j < (words d).1.length) :
      (words d).1[j]? = some (pick d (1+j)) := by
    simp [pick, show 1+j-1 = j by omega, List.getElem?_eq_getElem hj]
  have one : cpower z 1 = z := by
    apply Prod.ext <;> dsimp [cpower,times] <;> grind
  have h := direct_inner (2^d) (pick d) z hz (words d).1 1 (by decide) (by omega) bits
  simpa only [centeredTwice, centeredDft, one, len, show 2*2^d+2-1 = 2*2^d+1 by omega] using h

variable [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]

private theorem energy_nonneg (a : C K) : 0 ≤ energy a := by
  have hx := OrderedRing.sq_nonneg (a := a.1)
  have hy := OrderedRing.sq_nonneg (a := a.2)
  unfold energy; grind

/-- Square-root cancellation at every phase, with zero binary convolution on exactly
    the same orientation. No complex approximation or probability enters the bound. -/
theorem cyclic_antipodal_barrier (d : Nat) (z : C K) (hz : energy z = 1) :
    sumTo (2*2^d+1) (antipodal (2^d) (pick d) 0) = ((2^d : Nat) : Rat) ∧
    conv (2*2^d+2) (antipodal (2^d) (pick d) 0) (antipodal (2^d) (pick d) 0) = 0 ∧
    energy (centeredDft (2^d) (antipodal (2^d) (pick d) 0) z) ≤ 8*(2:K)^d := by
  obtain ⟨hm,hc⟩ := antipodal_barrier (2^d) (pick d)
  refine ⟨hm,hc,?_⟩
  have hcon : energy (conjugate z) = 1 := by
    simp only [energy, conjugate] at hz ⊢; grind
  have bound (w : C K) (hw : energy w = 1) :
      energy (poly w (words d).1) ≤ 2*(2:K)^d := by
    have := complementary_energy d w hw
    have hq := energy_nonneg (poly w (words d).2)
    grind
  have diff (a b : C K) : energy (minus a b) ≤ 2*(energy a + energy b) := by
    have := parallelogram a b
    have h := energy_nonneg (plus a b)
    grind
  rw [← centered_is_dft d z hz]
  unfold centeredTwice
  rw [pairInner_poly]
  apply Std.le_trans (diff _ _)
  rw [energy_mul, energy_mul, hz, unit_power hz]
  have hleft := bound z hz
  have hright := bound (conjugate z) hcon
  grind

/-- Same integer selector at N=18; the second conv counts the third summand
    at target 27. The selector vanishes outside 1,...,17. -/
theorem cyclic_ternary_witness :
    let g := antipodal 8 (pick 3) 0
    conv 18 g g = 0 ∧ conv 27 (fun t => conv t g g) g > 0 := by decide +kernel

end TransferenceThreshold1Plus1.RudinShapiro
