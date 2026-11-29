import BilinearParityBreak1Plus1.FactorLP

namespace BilinearParityBreak1Plus1

namespace FiniteLP
variable (P : FiniteLP ι α)

def Kernel (v : α → Rat) : Prop :=
  (∀ i ∈ P.rows, P.moment v i = 0) ∧ (∀ j ∈ P.atoms, P.hit j = true → v j = 0)

def dot (f x : α → Rat) := sumOn P.atoms fun j => f j * x j

def tensor (u v : α → Rat) (i j : α) := u i * v j

def form (f g : α → Rat) (X : α → α → Rat) : Rat :=
  sumOn P.atoms fun i => f i * P.dot g (X i)

def JointFeasible (X : α → α → Rat) : Prop :=
  (∀ i ∈ P.atoms, ∀ j ∈ P.atoms, 0 ≤ X i j) ∧
  (∀ i ∈ P.atoms, P.Kernel (fun j => X i j - tensor P.ref P.ref i j)) ∧
  (∀ j ∈ P.atoms, P.Kernel (fun i => X i j - tensor P.ref P.ref i j))

def JointPositive : Prop :=
  ∃ v : Rat, 0 < v ∧ ∀ X, P.JointFeasible X → v ≤ P.form P.cost P.cost X

theorem form_transpose (f g : α → Rat) (X : α → α → Rat) :
    P.form f g X = P.form g f (fun j i => X i j) := by
  unfold form dot
  simp only [mul_sum]
  rw [sum_swap]
  apply sum_congr; intro j _
  apply sum_congr; intro i _; grind

theorem form_tensor (f g u v : α → Rat) :
    P.form f g (tensor u v) = P.dot f u * P.dot g v := by
  unfold form dot tensor
  rw [sum_mul]
  apply sum_congr; intro i _
  rw [mul_sum, mul_sum]
  apply sum_congr; intro j _; grind

theorem sum_sub' (xs : List α) (f g : α → Rat) :
    sumOn xs (fun i => f i - g i) = sumOn xs f - sumOn xs g := by
  induction xs with
  | nil => change (0 : Rat) = 0-0; decide +kernel
  | cons i xs ih => simp only [sumOn, ih]; grind

theorem form_sub (f g : α → Rat) (X Y : α → α → Rat) :
    P.form f g (fun i j => X i j - Y i j) = P.form f g X - P.form f g Y := by
  unfold form dot
  have distribute (u v w : Rat) : u*(v-w) = u*v-u*w := by grind
  simp only [distribute, sum_sub']

theorem form_nonneg {f : α → Rat} {X : α → α → Rat}
    (hf : ∀ i ∈ P.atoms, 0 ≤ f i) (hX : ∀ i ∈ P.atoms, ∀ j ∈ P.atoms, 0 ≤ X i j) :
    0 ≤ P.form f f X := by
  unfold form dot
  rw [← sum_zero P.atoms]
  apply sum_mono; intro i hi
  apply Rat.mul_nonneg (hf i hi)
  rw [← sum_zero P.atoms]
  exact sum_mono fun j hj => Rat.mul_nonneg (hf j hj) (hX i hi j hj)

theorem surplus_identity {v q : α → Rat} {y : ι → Rat} (hv : P.Kernel v)
    (hy : ∀ j ∈ P.atoms, P.hit j = false → P.price y j = P.cost j + q j) :
    P.dot P.cost v = -(P.dot q v) := by
  have h : P.dot P.cost v + P.dot q v = 0 := by
    unfold dot
    rw [← sum_add]
    apply Eq.trans (b := sumOn P.atoms (fun j => P.price y j * v j))
    · apply sum_congr; intro j hj
      cases hit : P.hit j with
      | true => simp [hv.2 j hj hit,Rat.mul_zero,Rat.zero_add]
      | false => rw [hy j hj hit,Rat.add_mul]
    · rw [← P.transpose]
      exact (sum_congr (fun i hi => by rw [hv.1 i hi,Rat.mul_zero])).trans (sum_zero _)
  grind

private theorem flip_right {D : α → α → Rat} (f q : α → Rat) (y : ι → Rat)
    (ker : ∀ i ∈ P.atoms, P.Kernel (D i))
    (hy : ∀ j ∈ P.atoms, P.hit j = false → P.price y j = P.cost j + q j) :
    P.form f P.cost D + P.form f q D = 0 := by
  unfold form
  rw [← sum_add]
  apply Eq.trans _ (sum_zero P.atoms)
  apply sum_congr; intro i hi
  rw [P.surplus_identity (ker i hi) hy]
  grind

/-- Bidirectional conditional testing admits the product of a one-sided upper
surplus with itself. A positive joint lower bound can survive a zero 1D minimum. -/
theorem joint_lower {X : α → α → Rat} (q : α → Rat) (y : ι → Rat)
    (hx : P.JointFeasible X) (hq : ∀ j ∈ P.atoms, 0 ≤ q j)
    (hy : ∀ j ∈ P.atoms, P.hit j = false → P.price y j = P.cost j + q j) :
    P.dot P.cost P.ref * P.dot P.cost P.ref - P.dot q P.ref * P.dot q P.ref ≤
      P.form P.cost P.cost X := by
  let D := fun i j => X i j - tensor P.ref P.ref i j
  have a := P.flip_right P.cost q y (D := D) hx.2.1 hy
  have b := P.flip_right q q y (D := fun j i => D i j) hx.2.2 hy
  rw [← P.form_transpose P.cost q D, ← P.form_transpose q q D] at b
  have eq : P.form P.cost P.cost D = P.form q q D := by grind
  dsimp [D] at eq
  rw [P.form_sub, P.form_sub, P.form_tensor, P.form_tensor] at eq
  have pos := P.form_nonneg hq hx.1
  grind

theorem kernel_scale {d : α → Rat} (h : P.Kernel d) (t : Rat) :
    P.Kernel (fun j => t*d j) := by
  refine ⟨?_,?_⟩
  · intro i hi
    change sumOn P.atoms _ = 0
    rw [← Rat.mul_zero t, ← h.1 i hi]
    unfold moment
    rw [mul_sum]
    apply sum_congr; intro j _; grind
  · intro j hj hit; change t*d j = 0; rw [h.2 j hj hit, Rat.mul_zero]

/-- Each row with positive reference mass, after normalization, satisfies the
one-dimensional constraints. The hypotheses condition on the opposite atom. -/
theorem joint_row_primal {X : α → α → Rat} (hx : P.JointFeasible X)
    {i : α} (hi : i ∈ P.atoms) (hr : 0 < P.ref i) :
    P.Primal (fun j => (P.ref i)⁻¹ * X i j) := by
  let x := fun j => (P.ref i)⁻¹ * X i j
  have inv := Rat.inv_mul_cancel _ (Rat.ne_of_gt hr)
  have eq : (fun j => (P.ref i)⁻¹ * (X i j - tensor P.ref P.ref i j)) =
      (fun j => x j - P.ref j) := by
    funext j
    dsimp [x, tensor]
    grind
  have ker := P.kernel_scale (hx.2.1 i hi) (P.ref i)⁻¹
  rw [eq] at ker
  refine ⟨fun j hj => Rat.mul_nonneg (Rat.le_of_lt (Rat.inv_pos.mpr hr)) (hx.1 i hi j hj), ?_, ?_⟩
  · intro r hr'
    have h := ker.1 r hr'
    have distr (u v w : Rat) : u * (v-w) = u*v-u*w := by grind
    simp only [moment, distr, sum_sub'] at h
    change P.moment x r = P.moment P.ref r
    unfold moment
    grind
  · intro j hj hit
    have h := ker.2 j hj hit
    change x j = P.ref j
    grind

/-- For nonnegative cost and positive reference atoms the conditional joint
objective inherits a one-dimensional bound times the reference cost. -/
theorem joint_lower_of_one_dimensional {X : α → α → Rat} (hx : P.JointFeasible X)
    (hr : ∀ i ∈ P.atoms, 0 < P.ref i) (hc : ∀ i ∈ P.atoms, 0 ≤ P.cost i)
    {v : Rat} (lower : ∀ x, P.Primal x → v ≤ P.objective x) :
    v * P.dot P.cost P.ref ≤ P.form P.cost P.cost X := by
  unfold form dot
  rw [mul_sum]
  apply sum_mono
  intro i hi
  have bound := Rat.mul_le_mul_of_nonneg_left
    (lower _ (P.joint_row_primal hx hi (hr i hi))) (Rat.le_of_lt (hr i hi))
  have cancel := Rat.mul_inv_cancel _ (Rat.ne_of_gt (hr i hi))
  have collapse : P.ref i * P.objective (fun j => (P.ref i)⁻¹ * X i j) =
      sumOn P.atoms (fun j => P.cost j * X i j) := by
    rw [objective, mul_sum]
    apply sum_congr
    intro j _
    grind
  rw [collapse] at bound
  have h := Rat.mul_le_mul_of_nonneg_left bound (hc i hi)
  grind

/-- The square of a signed perturbation has both required conditional kernels. -/
theorem joint_witness {d : α → Rat} (hd : P.Kernel d)
    (cap : ∀ i ∈ P.atoms, -P.ref i ≤ d i ∧ d i ≤ P.ref i) :
    P.JointFeasible (fun i j => tensor P.ref P.ref i j - tensor d d i j) := by
  unfold JointFeasible tensor
  constructor
  · intro i hi j hj
    have a := cap i hi; have b := cap j hj
    have x := Rat.mul_nonneg (a := P.ref i-d i) (b := P.ref j+d j) (by grind) (by grind)
    have y := Rat.mul_nonneg (a := P.ref i+d i) (b := P.ref j-d j) (by grind) (by grind)
    grind
  · constructor
    · intro i hi
      have eq : (fun j => P.ref i*P.ref j-d i*d j-P.ref i*P.ref j) = (fun j => -d i*d j) := by funext j; grind
      exact eq.symm ▸ P.kernel_scale hd (-d i)
    · intro j hj
      have eq : (fun i => P.ref i*P.ref j-d i*d j-P.ref i*P.ref j) = (fun i => -d j*d i) := by funext i; grind
      exact eq.symm ▸ P.kernel_scale hd (-d j)

end FiniteLP

theorem grid_joint_positive_mono {L T U a b c d : Nat}
    (levels : T ≤ U) (windows : ∀ k, a ≤ k → k ≤ b → c ≤ k ∧ k ≤ d)
    (hp : (grid L T a b).JointPositive) : (grid L U c d).JointPositive := by
  have restrict {v : Partition → Rat} (hv : (grid L U c d).Kernel v) :
      (grid L T a b).Kernel v :=
    ⟨fun i hi => hv.1 i (patterns_mono levels hi), fun j hj h => hv.2 j hj (window_mono windows h)⟩
  obtain ⟨v, pos, lower⟩ := hp
  refine ⟨v, pos, fun X hx => lower X ?_⟩
  exact ⟨hx.1, fun i hi => restrict (hx.2.1 i hi), fun j hj => restrict (hx.2.2 j hj)⟩

end BilinearParityBreak1Plus1
