import KroneckerAntipodal1Plus1.Characters

namespace KroneckerAntipodal1Plus1
open Lean.Grind

variable {R : Type} [CommRing R]

/-- Sum on 1,...,k. The endpoints 0 and N do not enter the Goldbach convolution. -/
def sumTo : Nat → (Nat → R) → R
  | 0, _ => 0
  | k+1, f => sumTo k f + f (k+1)

theorem sumTo_congr {k} {f g : Nat → R}
    (h : ∀ n, 0 < n → n ≤ k → f n = g n) : sumTo k f = sumTo k g := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [sumTo, sumTo, ih (fun n hn hk => h n hn (by omega)), h (k+1) (by omega) (by omega)]

theorem sumTo_zero (k : Nat) : sumTo k (fun _ => (0 : R)) = 0 := by
  induction k <;> simp only [sumTo, *] <;> grind

theorem sumTo_add (k : Nat) (f g : Nat → R) :
    sumTo k (fun n => f n+g n) = sumTo k f+sumTo k g := by
  induction k <;> simp only [sumTo, *] <;> grind

theorem sumTo_neg (k : Nat) (f : Nat → R) :
    sumTo k (fun n => -f n) = -sumTo k f := by
  induction k <;> simp only [sumTo, *] <;> grind

private theorem sumTo_split (k l : Nat) (f : Nat → R) :
    sumTo (k+l) f = sumTo k f+sumTo l (fun n => f (k+n)) := by
  induction l <;> simp only [Nat.add_zero, Nat.add_succ, sumTo, *] <;> grind

theorem sumTo_reflect (k : Nat) (f : Nat → R) :
    sumTo k (fun n => f (k+1-n)) = sumTo k f := by
  induction k generalizing f with
  | zero => rfl
  | succ k ih =>
    change sumTo k (fun n => f (k+2-n)) + f (k+2-(k+1)) = _
    rw [show sumTo k (fun n => f (k+2-n)) = sumTo k (fun n => f (1+(k+1-n))) from
      sumTo_congr (fun n _ hn => congrArg f (by omega)), ih (fun n => f (1+n)),
      show k+2-(k+1) = 1 by omega, show k+1 = 1+k by omega, sumTo_split 1 k]
    simp only [sumTo]; grind

private theorem sumTo_pairs (k : Nat) (f : Nat → R) :
    sumTo (2*k+1) f = sumTo k (fun n => f n+f (2*k+2-n))+f (k+1) := by
  rw [show 2*k+1 = (k+1)+k by omega, sumTo_split, sumTo_add, sumTo,
    ← sumTo_reflect k (fun n => f (k+1+n))]
  have e : sumTo k (fun n => f (k+1+(k+1-n))) = sumTo k (fun n => f (2*k+2-n)) :=
    sumTo_congr (fun n _ hn => congrArg f (by omega))
  rw [e]; grind

def conv (N : Nat) (f g : Nat → R) : R :=
  sumTo (N-1) (fun m => f m * g (N-m))

theorem conv_comm (N : Nat) (f g : Nat → R) : conv N f g = conv N g f := by
  cases N with
  | zero => rfl
  | succ k =>
    change sumTo k _ = sumTo k _
    rw [← sumTo_reflect k (fun n => g n*f (k+1-n))]
    exact sumTo_congr fun n _ hn => by rw [show k+1-(k+1-n) = n by omega]; grind

/-- These definitions work directly for weights in any commutative ring,
    including products of a real window with the prime or prime-power log weight. -/
def splitWeight (g : Int → Int) (w : Nat → R) (n : Nat) : R :=
  if g n = 1 then 2*w n else 0

def twist (g : Int → Int) (w : Nat → R) (n : Nat) : R :=
  if g n = 1 then w n else if g n = -1 then -w n else 0

def unitWeight (D : Nat) (w : Nat → R) (n : Nat) : R :=
  if UnitAt D n then w n else 0

theorem split_eq_unit_add_twist {D g} (c : OddQuadratic D g) (w : Nat → R) (n : Nat) :
    splitWeight g w n = unitWeight D w n + twist g w n := by
  simp only [splitWeight, unitWeight, twist, ← c.support]
  rcases c.range n with h | h | h <;> simp [h] <;> grind

theorem pair_sign {D g m n} (c : OddQuadratic D g) (pair : m+n = 2*D) :
    g (n : Nat) = -g (m : Nat) := by
  rw [show ((n : Nat) : Int) = 2*(D : Int)-m by omega]
  exact c.reflect _

theorem split_pair_zero {D g m n} (c : OddQuadratic D g) (pair : m+n = 2*D) (w : Nat → R) :
    splitWeight g w m * splitWeight g w n = 0 := by
  have e := pair_sign c pair
  rcases c.range m with h | h | h <;> simp [splitWeight, e, h] <;> grind

theorem binary_annihilation {D g} (c : OddQuadratic D g) (w : Nat → R) :
    conv (2*D) (splitWeight g w) (splitWeight g w) = 0 := by
  unfold conv
  rw [← sumTo_zero (R := R) (2*D-1)]
  exact sumTo_congr fun n hn hN => split_pair_zero c (by omega) w

theorem mixed_orbit_zero {D g m n} (c : OddQuadratic D g) (pair : m+n = 2*D) (w : Nat → R) :
    w m * twist g w n + w n * twist g w m = 0 := by
  have e := pair_sign c pair
  rcases c.range m with h | h | h <;> simp [twist, e, h] <;> grind

theorem mixed_convolution_zero {D g} (c : OddQuadratic D g) (w : Nat → R) :
    conv (2*D) w (twist g w) = 0 := by
  cases D with
  | zero => rfl
  | succ k =>
    let N := 2*(k+1)
    let f := fun m => w m * twist g w (N-m)
    change sumTo (N-1) f = 0
    rw [show N-1 = 2*k+1 by dsimp [N]; omega, sumTo_pairs]
    have paired : sumTo k (fun i => f i + f (2*k+2-i)) = 0 := by
      rw [← sumTo_zero (R := R) k]
      apply sumTo_congr
      intro i _ hi
      simp only [f, show N-(2*k+2-i) = i by dsimp [N]; omega]
      exact mixed_orbit_zero c (by dsimp [N]; omega) w
    have mid := pair_sign (m := k+1) (n := k+1) c (by omega)
    have zeroMid : g (k+1 : Nat) = 0 := by omega
    rw [paired]
    simp [f, show N-(k+1) = k+1 by dsimp [N]; omega, twist] <;> grind

theorem twisted_square {D g} (c : OddQuadratic D g) (w : Nat → R) :
    conv (2*D) (twist g w) (twist g w) =
      -conv (2*D) (unitWeight D w) (unitWeight D w) := by
  unfold conv
  rw [← sumTo_neg]
  apply sumTo_congr
  intro m _ hm
  have e := pair_sign (m := m) (n := 2*D-m) c (by omega)
  simp only [twist, unitWeight, ← c.support, e]
  rcases c.range m with h | h | h <;> simp [h] <;> grind

def halfSelector (g : Int → Int) (w : Nat → R) (n : Nat) : R :=
  if g n = 1 then w n else 0

/-- At unit domination the rescaled zero model attains the exact half threshold. -/
theorem half_selector_threshold {D g} (c : OddQuadratic D g) (w : Nat → R) :
    2*conv (2*D) (halfSelector g w) (unitWeight D w) =
      conv (2*D) (unitWeight D w) (unitWeight D w) := by
  let h := halfSelector g w
  let a := unitWeight D w
  have doubled : 2*conv (2*D) h a = conv (2*D) h a + conv (2*D) a h := by
    rw [conv_comm (2*D) a h]; grind
  change 2*conv (2*D) h a = _
  rw [doubled]
  unfold conv
  rw [← sumTo_add]
  apply sumTo_congr
  intro m _ hm
  have e := pair_sign (m := m) (n := 2*D-m) c (by omega)
  simp only [h,a,halfSelector,unitWeight,← c.support,e]
  rcases c.range m with v | v | v <;> simp [v] <;> grind

theorem twist_detects_selector (g : Int → Int) (w : Nat → R) (n : Nat) :
    twist g (splitWeight g w) n = splitWeight g w n := by
  by_cases h : g n = 1
  · simp [twist, h]
  · simp [twist, splitWeight, h] <;> grind

/-- g² is the principal character. The two rank-one products extend to composites. -/
theorem two_character_multiplier {D g} (c : OddQuadratic D g) (m n : Int) :
    g (m*n)^2+g (m*n) = g m^2*g n^2+g m*g n := by
  rw [c.mul]; grind

theorem character_on_power {D g} (c : OddQuadratic D g) (p : Int) (k : Nat) :
    g (p^k) = (g p)^k := by
  induction k with
  | zero => simp [c.one]
  | succ k ih => rw [Int.pow_succ, c.mul, ih, Int.pow_succ]

end KroneckerAntipodal1Plus1
