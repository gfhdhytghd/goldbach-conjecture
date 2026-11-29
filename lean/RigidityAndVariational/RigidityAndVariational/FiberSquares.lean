import RigidityAndVariational.FiniteSum

namespace TrackL.Maynard
open Lean.Grind
abbrev Vec := Nat → Rat

/-- The coordinate held fixed on a fiber; scale is the reciprocal outer weight.
The point masses may incorporate an arbitrary simplex support restriction. -/
structure Axis where
  label : Nat → Nat
  scale : Nat → Rat
  scale_nonneg : ∀ b, 0 ≤ scale b

def along (a : Axis) (m : Vec) (i j : Nat) : Rat :=
  if a.label i = a.label j then a.scale (a.label i) * m j else 0

def marginal (n) (a : Axis) (m F : Vec) (i : Nat) :=
  sum n fun j => along a m i j * F j

def T (n) (a b : Axis) (m F : Vec) (i) := marginal n a m F i + marginal n b m F i

def I (n) (m F : Vec) := sum n fun i => m i * (F i)^2

def J (n) (a : Axis) (m F : Vec) := sum n fun i => m i * F i * marginal n a m F i

def fiberTotal (n) (label : Nat → Nat) (m F : Vec) (t : Nat) :=
  sum n fun j => if label j = t then m j * F j else 0

theorem marginal_at (n) (a : Axis) (m F : Vec) (i) :
    marginal n a m F i = a.scale (a.label i)*fiberTotal n a.label m F (a.label i) := by
  unfold marginal fiberTotal
  rw [← sum_scale]
  apply sum_congr
  intro j _
  by_cases h : a.label j = a.label i
  · simp [along,h,Rat.mul_assoc]
  · simp [along,h,Ne.symm h]

/-- J is the sum of squared fiber integrals, with their outer quadrature weights. -/
theorem J_as_fiber_squares {n B} (a : Axis) (m F : Vec) (labels : ∀ i < n, a.label i < B) :
    J n a m F = sum B (fun t => a.scale t * (fiberTotal n a.label m F t)^2) := by
  apply Eq.trans (b := sum n fun i => sum B fun t => if a.label i=t then
    m i*F i*(a.scale t*fiberTotal n a.label m F t) else 0)
  · apply sum_congr
    intro i hi
    rw [marginal_at]
    symm
    apply Eq.trans _ ((sum_single B (a.label i) _).trans (ite_eq_left (labels i hi)))
    apply sum_congr
    intro t _
    by_cases h : t = a.label i <;> simp_all [eq_comm]
  · rw [sum_swap]
    apply sum_congr
    intro t _
    let y := fiberTotal n a.label m F t
    have h : (sum n fun i => if a.label i=t then m i*F i*(a.scale t*y) else 0) =
        y*(a.scale t*y) := by
      apply Eq.trans _ (sum_scale_right n (a.scale t*y) (fun i => if a.label i=t then m i*F i else 0))
      exact sum_congr fun i _ => by split <;> simp_all
    rw [h]; change y * (a.scale t * y) = a.scale t * y^2
    grind

def M₂ (n) (a b : Axis) (m F : Vec) := (J n a m F + J n b m F) / I n m F

private theorem symmetry (a : Axis) (m : Vec) (i j) :
    m i * along a m i j = m j * along a m j i := by
  unfold along
  by_cases h : a.label i = a.label j <;> simp [h,eq_comm] <;> grind

private def pairs (n) (f : Nat → Nat → Rat) := sum n fun i => sum n (f i)

private theorem pairs_congr {n} {f g : Nat → Nat → Rat}
    (h : ∀ i < n, ∀ j < n, f i j = g i j) : pairs n f = pairs n g :=
  sum_congr fun i hi => sum_congr (h i hi)

private theorem expand_difference (n) (k : Nat → Nat → Rat) (g : Vec)
    (hs : ∀ i j, k i j = k j i) :
    pairs n (fun i j => k i j * (g i - g j)^2) =
      2 * (pairs n (fun i j => k i j * (g i)^2) -
        pairs n (fun i j => k i j * g i * g j)) := by
  have hswap : pairs n (fun i j => k i j * (g j)^2) = pairs n (fun i j => k i j * (g i)^2) := by
    unfold pairs
    rw [sum_swap]
    exact sum_congr fun i _ => sum_congr fun j _ => by rw [hs j i]
  apply Eq.trans (b := pairs n (fun i j => (k i j * (g i)^2 + k i j * (g j)^2) -
        2 * (k i j * g i * g j)))
  · exact pairs_congr fun _ _ _ _ => by grind
  · simp only [pairs, sum_sub, sum_add, sum_scale] at hswap ⊢
    rw [hswap]
    exact (show ∀ x y : Rat, (x+x)-2*y=2*(x-y) by intro x y; grind) _ _

/-- The contribution of one fiber direction to the ground-state remainder. -/
def fiberSquares (n) (a : Axis) (m u g : Vec) :=
  pairs n (fun i j => (m i * along a m i j * u i * u j) * (g i - g j)^2) / 2

private def leading (n) (a : Axis) (m u g : Vec) :=
  sum n fun i => m i * u i * (g i)^2 * marginal n a m u i

private theorem fiber_identity (n) (a : Axis) (m u g : Vec) :
    fiberSquares n a m u g = leading n a m u g - J n a m (fun i => u i * g i) := by
  let K := fun i j => m i * along a m i j * u i * u j
  have hs (i j) : K i j = K j i := by dsimp [K]; rw [symmetry a m i j]; grind
  have first : pairs n (fun i j => K i j * g i ^ 2) = leading n a m u g := by
    apply sum_congr
    intro i _
    simp only [marginal, ← sum_scale]
    apply sum_congr
    intro j _
    dsimp [K]; grind
  have cross : pairs n (fun i j => K i j * g i * g j) = J n a m (fun i => u i * g i) := by
    apply sum_congr
    intro i _
    simp only [marginal, ← sum_scale]
    apply sum_congr
    intro j _
    dsimp [K]; grind
  unfold fiberSquares
  rw [expand_difference n K g hs, first, cross]
  grind

theorem fiberSquares_nonneg {n} (a : Axis) (m u g : Vec)
    (hm : ∀ i < n, 0 ≤ m i) (hu : ∀ i < n, 0 ≤ u i) : 0 ≤ fiberSquares n a m u g := by
  unfold fiberSquares
  rw [Rat.div_def]
  apply Rat.mul_nonneg _ (Rat.le_of_lt (Rat.inv_pos.mpr (by decide : (0 : Rat) < 2)))
  apply sum_nonneg
  intro i hi
  apply sum_nonneg
  intro j hj
  have hw : 0 ≤ along a m i j := by
    unfold along; split
    · exact Rat.mul_nonneg (a.scale_nonneg _) (hm j hj)
    · exact Rat.le_refl
  exact Rat.mul_nonneg (Rat.mul_nonneg (Rat.mul_nonneg (Rat.mul_nonneg (hm i hi) hw) (hu i hi))
    (hu j hj)) (by simpa only [Rat.pow_succ, Rat.pow_zero, Rat.one_mul] using square_nonneg (g i - g j))

/-- Finite rational quadrature form of the exact two-fiber identity (18). -/
theorem fiber_square_identity {n} (a b : Axis) (m u F : Vec) (lam : Rat)
    (hu : ∀ i < n, 0 < u i) (eigen : ∀ i < n, T n a b m u i = lam*u i) :
    lam * I n m F - (J n a m F + J n b m F) =
      fiberSquares n a m u (fun i => F i/u i) + fiberSquares n b m u (fun i => F i/u i) := by
  let g := fun i => F i / u i
  have point (i) (hi : i < n) : u i * g i = F i := by
    dsimp [g]
    have hn : u i ≠ 0 := Rat.ne_of_gt (hu i hi)
    rw [Rat.mul_comm, Rat.div_mul_cancel hn]
  have eqJ (c : Axis) : J n c m (fun i => u i*g i) = J n c m F := by
    apply sum_congr
    intro i hi
    simp only [point i hi]
    congr 1
    exact sum_congr fun j hj => by simp only [point j hj]
  have lead : leading n a m u g + leading n b m u g = lam * I n m F := by
    unfold leading I
    rw [← sum_add, ← sum_scale]
    apply sum_congr
    intro i hi
    have he := eigen i hi
    unfold T at he
    have hp := point i hi
    rw [← Rat.mul_add, he, ← hp]
    grind
  change _ = fiberSquares n a m u g + fiberSquares n b m u g
  rw [fiber_identity, fiber_identity, eqJ, eqJ, ← lead]
  grind

theorem fiber_square_positivity {n} (a b : Axis) (m u F : Vec) (lam : Rat)
    (hm : ∀ i < n, 0 ≤ m i) (hu : ∀ i < n, 0 < u i)
    (eigen : ∀ i < n, T n a b m u i = lam*u i) :
    0 ≤ lam * I n m F - (J n a m F + J n b m F) := by
  rw [fiber_square_identity a b m u F lam hu eigen]
  exact Rat.add_nonneg (fiberSquares_nonneg _ _ _ _ hm (fun i hi => Rat.le_of_lt (hu i hi)))
    (fiberSquares_nonneg _ _ _ _ hm (fun i hi => Rat.le_of_lt (hu i hi)))

/-- A simplex slice has length at most one. Its rational quadrature analogue
is the sum of the inner quadrature weights on the same slice. -/
def UnitFibers (n) (a : Axis) (m : Vec) := ∀ i < n, marginal n a m (fun _ => 1) i ≤ 1

theorem fiber_energy_bound {n} (a : Axis) (m F : Vec) (hm : ∀ i < n, 0 ≤ m i)
    (length : UnitFibers n a m) : J n a m F ≤ I n m F := by
  have h := fiberSquares_nonneg (n := n) a m (fun _ => 1) F hm (fun _ _ => by decide)
  rw [fiber_identity] at h
  simp only [Rat.one_mul, leading] at h
  have hl : (sum n fun i => m i * F i ^ 2 * marginal n a m (fun _ => 1) i) ≤ I n m F := by
    apply sum_mono
    intro i hi
    have hsq : 0 ≤ F i ^ 2 := by simpa only [Rat.pow_succ, Rat.pow_zero, Rat.one_mul] using square_nonneg (F i)
    have := Rat.mul_le_mul_of_nonneg_left (length i hi) (Rat.mul_nonneg (hm i hi) hsq)
    simpa using this
  grind

theorem maynard_tao_ceiling {n} (a b : Axis) (m F : Vec) (hm : ∀ i < n, 0 ≤ m i)
    (la : UnitFibers n a m) (lb : UnitFibers n b m) (mass : 0 < I n m F) :
    M₂ n a b m F ≤ 2 := by
  unfold M₂
  apply Rat.le_of_mul_le_mul_right (c := I n m F) _ mass
  rw [Rat.div_mul_cancel (Rat.ne_of_gt mass)]
  have := fiber_energy_bound a m F hm la
  have := fiber_energy_bound b m F hm lb
  grind

theorem maynard_tao_ceiling_all {n} (a b : Axis) (m F : Vec) (hm : ∀ i < n, 0 ≤ m i)
    (la : UnitFibers n a m) (lb : UnitFibers n b m) : M₂ n a b m F ≤ 2 := by
  have hI : 0 ≤ I n m F := sum_nonneg fun i hi =>
    Rat.mul_nonneg (hm i hi) (by simpa only [Rat.pow_succ,Rat.pow_zero,Rat.one_mul] using square_nonneg (F i))
  by_cases h : 0 < I n m F
  · exact maynard_tao_ceiling a b m F hm la lb h
  · have hz : I n m F = 0 := Rat.le_antisymm (Rat.not_lt.mp h) hI
    simp only [M₂,hz,Rat.div_def,Rat.inv_zero,Rat.mul_zero]
    decide

/-- Construct a quadrature rule from each slice length in [0,1].
Empty slices have zero marginal. A simplex grid uses the row and column
coordinates for the two labels and its rational slice lengths for len. -/
def sizedAxis (n : Nat) (label : Nat → Nat) (m len : Vec) (hn : ∀ t, 0 ≤ len t) : Axis where
  label := label
  scale t := let total := fiberTotal n label m (fun _ => 1) t
             if 0 < total then len t / total else 0
  scale_nonneg t := by
    dsimp only
    split
    · rename_i h
      rw [Rat.div_def]
      exact Rat.mul_nonneg (hn _) (Rat.le_of_lt (Rat.inv_pos.mpr h))
    · exact Rat.le_refl

theorem sizedAxis_unit (n) (label : Nat → Nat) (m len : Vec) (hn : ∀ t, 0 ≤ len t)
    (hl : ∀ t, len t ≤ 1) : UnitFibers n (sizedAxis n label m len hn) m := by
  intro i _
  rw [marginal_at]
  simp only [sizedAxis]
  split
  · rename_i h
    rw [Rat.div_mul_cancel (Rat.ne_of_gt h)]; exact hl _
  · rw [Rat.zero_mul]; decide

theorem two_dimensional_ceiling (n) (rows cols : Nat → Nat) (m r c F : Vec)
    (hm : ∀ i < n, 0 ≤ m i) (hr : ∀ i, 0 ≤ r i) (hc : ∀ i, 0 ≤ c i)
    (lr : ∀ i, r i ≤ 1) (lc : ∀ i, c i ≤ 1) :
    M₂ n (sizedAxis n rows m r hr) (sizedAxis n cols m c hc) m F ≤ 2 :=
  maynard_tao_ceiling_all _ _ _ _ hm (sizedAxis_unit _ _ _ _ hr lr) (sizedAxis_unit _ _ _ _ hc lc)

/-- Symmetric two-coordinate forms are encoded by their three entries. -/
def quadratic₂ (d₀₀ d₀₁ d₁₁ v₀ v₁ : Rat) :=
  d₀₀*v₀^2 + 2*d₀₁*v₀*v₁ + d₁₁*v₁^2

theorem typeII_schur_gap (d b c : Rat) (hd : d < 0) :
    (∃ x y : Rat, 0 < quadratic₂ d b c x y) ↔ 0 < c - b^2/d := by
  have dn : d ≠ 0 := Rat.ne_of_lt hd
  have hcan : (b/d)*d = b := Rat.div_mul_cancel dn
  have hcan₂ : (b^2/d)*d = b^2 := Rat.div_mul_cancel dn
  have identity (x y : Rat) : quadratic₂ d b c x y =
      d * (x + (b/d)*y)^2 + (c-b^2/d)*y^2 := by
    unfold quadratic₂
    have hs : d * (b/d)^2 = b^2/d := by
      have h₁ : (d*(b/d)^2)*d = b^2 := by
        calc
          _ = ((b/d)*d)^2 := by grind
          _ = _ := by rw [hcan]
      have h₂ := congrArg (· / d) (h₁.trans hcan₂.symm)
      simpa only [Rat.mul_div_cancel dn] using h₂
    grind
  constructor
  · rintro ⟨x,y,h⟩
    rw [identity] at h
    have hs (z : Rat) : 0 ≤ z^2 := by simpa only [Rat.pow_succ, Rat.pow_zero, Rat.one_mul] using square_nonneg z
    have hneg := Rat.mul_le_mul_of_nonneg_right (Rat.le_of_lt hd) (hs (x + b/d*y))
    apply Classical.byContradiction
    intro hh
    have := Rat.mul_le_mul_of_nonneg_right (Rat.not_lt.mp hh) (hs y)
    grind
  · intro h
    refine ⟨-(b/d),1,?_⟩
    rw [identity]
    grind

end TrackL.Maynard
