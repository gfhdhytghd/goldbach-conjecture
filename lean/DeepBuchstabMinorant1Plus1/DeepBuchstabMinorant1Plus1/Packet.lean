import Std
import Init.Grind.Ordered.Field

namespace DeepBuchstabMinorant1Plus1.Packet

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

def mass : List Bool → Int
  | [] => 0
  | b::bs => (if b then 1 else -1) + mass bs

theorem mass_append (xs ys : List Bool) : mass (xs++ys) = mass xs+mass ys := by
  induction xs <;> simp [mass, *] <;> omega

theorem flip_mass (xs : List Bool) : mass (xs.map Bool.not) = -mass xs := by
  induction xs with
  | nil => decide
  | cons b bs ih => cases b <;> simp [mass,ih] <;> omega

theorem even_mass (d : Nat) : mass (words (2*d)).1 = (2:Int)^d := by
  induction d with
  | zero => decide
  | succ d ih =>
    rw [show 2*(d+1)=2*d+1+1 by omega, words, words]
    simp only [mass_append,flip_mass,Int.pow_succ] at *
    omega

def positiveCount (xs : List Bool) := (xs.filter id).length

theorem count_identity (xs : List Bool) :
    2*(positiveCount xs : Int) = (xs.length : Int)+mass xs := by
  induction xs with
  | nil => decide
  | cons b bs ih => cases b <;> simp [positiveCount,mass] at * <;> omega

theorem height_square (d : Nat) : (2^d : Nat)*(2^d) = 2^(2*d) := by
  rw [show 2*d=d+d by omega, Nat.pow_add]

theorem packet_count (d : Nat) :
    2*positiveCount (words (2*d)).1 = (2^d)*(2^d)+2^d := by
  have h := count_identity (words (2*d)).1
  rw [(word_lengths _).1, even_mass, ←height_square] at h
  apply Int.ofNat_inj.mp
  simpa only [Int.natCast_mul, Int.natCast_add, Int.natCast_pow, Int.cast_ofNat_Int] using h

/-- Only positive spectral coefficients are kept. On a cycle of order
2*length the reflected positive frequencies are disjoint from the original
ones, except at zero. Taking the real part implements both signs at once. -/
def kept (z : C K) : List Bool → C K
  | [] => (0,0)
  | b::bs => plus (if b then (1,0) else (0,0)) (times z (kept z bs))

attribute [local instance] Semiring.natCast
private theorem kept_at_one (xs : List Bool) :
    kept (K := K) (1,0) xs = ((positiveCount xs : K),0) := by
  induction xs with
  | nil => simp [kept,positiveCount]; grind
  | cons b bs ih =>
    cases b <;> apply Prod.ext <;>
      simp [kept,ih,positiveCount,plus,times] <;> grind

/-- The additions place a positive constant in the zero frequency.
Divide the numerator by 2^d for the physical wide input. -/
def rawNumer (d : Nat) (z : C K) : K :=
  2*(2:K)^d + (poly z (words (2*d)).1).1

def projectedNumer (d : Nat) (z : C K) : K :=
  2*(2:K)^d + (kept z (words (2*d)).1).1

/-- On the big cycle of length (2*H)*(2*4^d) the inputs are constant on
blocks of 2*H. A mask depending on frequency modulo 2*4^d acts on block
indices. The shorter input is constant one on the first H locations. -/
def localNumer (d h n : Nat) (z : C K) : K :=
  ((List.range h).map fun u => projectedNumer d (cpower z ((n-u)/(2*h)))).sum

theorem local_value {h n : Nat} (_lo : h ≤ n) (hi : n < 2*h) (d : Nat) (z : C K) :
    localNumer d h n z = (h:K)*(2*(2:K)^d+(positiveCount (words (2*d)).1:K)) := by
  have idx (u : Nat) : (n-u)/(2*h)=0 := Nat.div_eq_of_lt (by omega)
  have sumConst (xs : List Nat) (v : K) :
      (xs.map (fun _ => v)).sum = (xs.length : K)*v := by
    induction xs with
    | nil => simp only [List.map_nil,List.sum_nil,List.length_nil,Semiring.natCast_zero]; grind
    | cons u us ih =>
      simp only [List.map_cons,List.sum_cons,List.length_cons,Semiring.natCast_succ,ih]
      grind
  simp only [localNumer,idx,cpower,projectedNumer,kept_at_one,sumConst,List.length_range]

/-- Exact normalized local energy of the H equal output coefficients. -/
def localEnergy (d h : Nat) (ε : Rat) : Rat :=
  let height := ((2^d : Nat) : Rat)
  let one := ε*(h:Rat)*(2*height+(positiveCount (words (2*d)).1 : Rat))/height
  (h:Rat)*one^2

theorem sharp_packet (d h : Nat) (ε : Rat) :
    4*localEnergy d h ε = ε^2*(h:Rat)^3*(((2^d : Nat):Rat)+5)^2 := by
  have count := congrArg (fun k : Nat => (k:Rat)) (packet_count d)
  simp only [Rat.natCast_add,Rat.natCast_mul,Rat.natCast_ofNat] at count
  have hp : 0 < ((2^d : Nat):Rat) := Rat.natCast_pos.mpr (Nat.pow_pos (by decide))
  have inv := Rat.mul_inv_cancel _ (Rat.ne_of_gt hp)
  unfold localEnergy
  simp only [Rat.div_def]
  grind

def windowEnergy (d h : Nat) (ε : Rat) (z : C Rat) : Rat :=
  ((List.range' h h).map fun n =>
    (ε*localNumer d h n z/((2^d : Nat):Rat))^2).sum

theorem actual_window_energy (d h : Nat) (ε : Rat) (z : C Rat) :
    windowEnergy d h ε z = localEnergy d h ε := by
  have eq : ∀ n ∈ List.range' h h, localNumer d h n z =
      (h:Rat)*(2*(2:Rat)^d+(positiveCount (words (2*d)).1:Rat)) := by
    intro n hn
    have hit := List.mem_range'_1.mp hn
    exact local_value (by omega) (by omega) d z
  let amp := (ε*((h:Rat)*(2*(2:Rat)^d+(positiveCount (words (2*d)).1:Rat))) /
    ((2^d : Nat):Rat))^2
  have replaceRows : ((List.range' h h).map fun n =>
       (ε*localNumer d h n z/((2^d : Nat):Rat))^2) = (List.range' h h).map (fun _ => amp) :=
    List.map_congr_left (fun n hn => by rw [eq n hn])
  have sumConst (xs : List Nat) (v : Rat) : (xs.map (fun _ => v)).sum=(xs.length:Rat)*v := by
    induction xs with
    | nil => simp
    | cons u us ih => simp only [List.map_cons,List.sum_cons,List.length_cons,Rat.natCast_add,
                                 Rat.natCast_ofNat,ih]; grind
  unfold windowEnergy
  rw [replaceRows,sumConst,List.length_range']
  simp only [amp,localEnergy,Rat.natCast_pow,Rat.natCast_ofNat]
  grind

theorem cyclic_packet_energy (d h : Nat) (ε : Rat) (z : C Rat) :
    4*windowEnergy d h ε z = ε^2*(h:Rat)^3*(((2^d : Nat):Rat)+5)^2 := by
  rw [actual_window_energy,sharp_packet]

theorem bessel_factor_attained (d h : Nat) (ε : Rat) (z : C Rat) :
    (4*((2^d : Nat):Rat)^2)*ε^2*(h:Rat)^3 ≤ 16*windowEnergy d h ε z := by
  have e := cyclic_packet_energy d h ε z
  have hp : 0 ≤ ((2^d : Nat):Rat) := Rat.natCast_nonneg
  have hn : 0 ≤ (h:Rat) := Rat.natCast_nonneg
  have extra := Rat.mul_nonneg (Rat.mul_nonneg (OrderedRing.sq_nonneg (a := ε))
    (Rat.mul_nonneg (Rat.mul_nonneg hn hn) hn)) (show 0 ≤ 10*((2^d : Nat):Rat)+25 by grind)
  grind

/-- Direct finite Fourier sum of a block-constant input. At a root of unity
the second factor is its short DFT at the residue class of the frequency. -/
theorem block_dft (blocks b : Nat) (v : Nat → K) (w : K) :
    ((List.range blocks).map (fun j =>
      ((List.range b).map (fun t => v j*w^(j*b+t))).sum)).sum =
    ((List.range b).map (fun t => w^t)).sum *
      ((List.range blocks).map (fun j => v j*(w^b)^j)).sum := by
  have factor (a : K) (xs : List Nat) (f : Nat → K) :
      (xs.map (fun j => a*f j)).sum = a*(xs.map f).sum := by
    induction xs with
    | nil => simp; grind
    | cons j js ih => simp only [List.map_cons,List.sum_cons,ih]; grind
  rw [←factor]
  apply congrArg List.sum
  apply List.map_congr_left
  intro j _
  rw [CommRing.mul_comm ((List.range b).map (fun t => w^t)).sum (v j*(w^b)^j)]
  rw [←factor]
  apply congrArg List.sum
  apply List.map_congr_left
  intro t _
  have powers (r : Nat) : w^(r*b) = (w^b)^r := by
    induction r with
    | zero => simp only [Nat.zero_mul,Semiring.pow_zero]
    | succ r ih =>
      rw [Nat.succ_mul,Semiring.pow_add,ih,Semiring.pow_succ]
  rw [Semiring.pow_add,powers]
  grind

variable [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]

theorem raw_deviation (d : Nat) (z : C K) (hz : energy z = 1) :
    (rawNumer d z-2*(2:K)^d)^2 ≤ 2*(2:K)^(2*d) := by
  have eq := complementary_energy (2*d) z hz
  have a := OrderedRing.sq_nonneg (a := (poly z (words (2*d)).1).2)
  have b := OrderedRing.sq_nonneg (a := (poly z (words (2*d)).2).1)
  have c := OrderedRing.sq_nonneg (a := (poly z (words (2*d)).2).2)
  unfold rawNumer energy at *
  grind

/-- Interval geometry in doubled coordinates, including both endpoints. -/
theorem reflected_radius {X H n p q : Nat} (hn : X ≤ n ∧ n ≤ X+H)
    (hp : X ≤ 2*p+2*H ∧ 2*p ≤ X+2*H) (pair : n=p+q) :
    n ≤ 2*p+3*H ∧ 2*p ≤ n+3*H ∧ n ≤ 2*q+3*H ∧ 2*q ≤ n+3*H := by omega

/-- The global Bessel bound divided by the exceptional-set budget (H>0). -/
theorem global_budget {h : Rat} (positive : 0 < h) (w ε : Rat) :
    (h^2*w*ε^2)/h^3 = (w/h)*ε^2 := by
  have inv := Rat.mul_inv_cancel _ (Rat.ne_of_gt positive)
  simp only [Rat.div_def, Field.inv_pow]
  grind

/-- Offsets i label the first summand (center+i-h). The reflected second
summand belongs to the wider interval exactly on this list. -/
def overlapOffsets (h k d : Nat) :=
  List.range' (h+d-k) (2*h+1-(h+d-k))

theorem mem_overlap {h k d i : Nat} (wide : h ≤ k) (_target : d ≤ h) :
    i ∈ overlapOffsets h k d ↔ i ≤ 2*h ∧ h+d ≤ i+k ∧ i ≤ h+d+k := by
  simp only [overlapOffsets,List.mem_range'_1]
  omega

theorem exact_overlap {h k d : Nat} (wide : h ≤ k) (_target : d ≤ h) :
    (overlapOffsets h k d).length = 2*h+1-(d-(k-h)) ∧
    h+1 ≤ (overlapOffsets h k d).length ∧ (overlapOffsets h k d).length ≤ 2*h+1 := by
  simp only [overlapOffsets,List.length_range']
  omega

theorem full_overlap {h k d : Nat} (wide : 2*h ≤ k) (target : d ≤ h) :
    (overlapOffsets h k d).length = 2*h+1 := by
  simp only [overlapOffsets,List.length_range']
  omega

/-- A local upper bound from a pointwise full-convolution bound and the
sum of absolute kernel coefficients. It uses no input-width factor. -/
def absoluteProjection (support : List Nat) (kernel full : Nat → Nat) :=
  (support.map (fun i => kernel i*full i)).sum

theorem projection_cap (support : List Nat) (kernel full : Nat → Nat) (M : Nat)
    (cap : ∀ i ∈ support, full i ≤ M) :
    absoluteProjection support kernel full ≤ M*(support.map kernel).sum := by
  induction support with
  | nil => simp [absoluteProjection]
  | cons i rest ih =>
    have one := Nat.mul_le_mul_left (kernel i) (cap i (by simp))
    have tail := ih (fun j hj => cap j (by simp [hj]))
    simp only [absoluteProjection,List.map_cons,List.sum_cons,Nat.mul_add] at *
    rw [Nat.mul_comm (kernel i) M] at one
    exact Nat.add_le_add one tail

end DeepBuchstabMinorant1Plus1.Packet
