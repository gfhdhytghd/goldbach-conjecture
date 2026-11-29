import AsymmetricHarmanShort1Plus1.Fourier

namespace AsymmetricHarmanShort1Plus1
open Std Lean.Grind
attribute [local instance] Semiring.natCast

variable {K : Type} [Field K] [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]

private def modes : List Nat → List Nat
  | [] => []
  | n :: ns => 2*n :: (2*n+1) :: modes ns

private theorem mem_modes {i : Nat} (xs : List Nat) :
    i ∈ modes xs ↔ ∃ n ∈ xs, i = 2*n ∨ i = 2*n+1 := by
  induction xs with
  | nil => simp [modes]
  | cons n ns ih =>
    simp only [modes, List.mem_cons, ih]
    constructor
    · rintro (h|h|⟨j,hj,h⟩)
      · exact ⟨n,.inl rfl,.inl h⟩
      · exact ⟨n,.inl rfl,.inr h⟩
      · exact ⟨j,.inr hj,h⟩
    · rintro ⟨j,(rfl|hj),h⟩
      · rcases h with h|h
        · exact .inl h
        · exact .inr (.inl h)
      · exact .inr (.inr ⟨j,hj,h⟩)

private theorem modes_nodup (xs : List Nat) (h : xs.Nodup) : (modes xs).Nodup := by
  induction xs with
  | nil => simp [modes]
  | cons n ns ih =>
    obtain ⟨hn,ht⟩ := List.nodup_cons.mp h
    simp only [modes, List.nodup_cons, List.mem_cons, mem_modes]
    exact ⟨by grind, by grind, ih ht⟩

def reCoeff (s : FourierSpace K) (v : s.V) (n : Nat) := s.inner v (s.basis (2*n))
def imCoeff (s : FourierSpace K) (v : s.V) (n : Nat) := s.inner v (s.basis (2*n+1))

/-- In the realification of a complex Hilbert space the two orthogonal vectors at n
are e(n·) and i e(n·). This accounts for both parts of a complex Fourier coefficient. -/
theorem complex_bessel (s : FourierSpace K) (v : s.V) (xs : List Nat) (h : xs.Nodup) :
    total xs (fun n => (reCoeff s v n)^2 + (imCoeff s v n)^2) ≤ s.inner v v := by
  have unpack : total (modes xs) (fun i => (s.inner v (s.basis i))^2) =
      total xs (fun n => (reCoeff s v n)^2 + (imCoeff s v n)^2) := by
    clear h
    induction xs with
    | nil => rfl
    | cons n ns ih =>
      simp only [modes, total, List.map_cons, List.sum_cons, reCoeff, imCoeff] at *
      grind
  rw [← unpack]
  exact finite_bessel s _ (modes_nodup xs h) v

/-- Synthesis of a finite trigonometric polynomial with real coefficients. The even
indices of the real basis stand for the characters, the odd ones for their multiples by i. -/
def synthesis (s : FourierSpace K) (w : Nat → K) : List Nat → s.V
  | [] => s.scale 0 (s.basis 0)
  | i :: xs => s.sub (synthesis s w xs) (s.scale (-w i) (s.basis (2*i)))

omit [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K] in
private theorem synthesis_orthogonal (s : FourierSpace K) (w : Nat → K) (xs : List Nat)
    (i : Nat) (hi : i ∉ xs) : s.inner (synthesis s w xs) (s.basis (2*i)) = 0 := by
  induction xs with
  | nil => simp [synthesis, s.scale_left, Semiring.zero_mul]
  | cons j js ih =>
    have distinct : 2*j ≠ 2*i := by
      intro equal
      have same : i=j := by omega
      exact hi (List.mem_cons.mpr (.inl same))
    have rest := ih (fun h => hi (List.mem_cons_of_mem _ h))
    simp [synthesis, s.sub_left, s.scale_left, s.orthonormal, distinct, rest, Semiring.mul_zero]
    <;> grind

theorem finite_parseval (s : FourierSpace K) (w : Nat → K) (xs : List Nat) (nd : xs.Nodup) :
    s.inner (synthesis s w xs) (synthesis s w xs) = total xs (fun i => (w i)^2) := by
  induction xs with
  | nil => simp [synthesis, s.scale_left, Semiring.zero_mul, total]
  | cons i xs ih =>
    obtain ⟨notMem,tail⟩ := List.nodup_cons.mp nd
    let v := synthesis s w xs
    let u := synthesis s w (i::xs)
    have orth : s.inner v (s.basis (2*i)) = 0 := synthesis_orthogonal s w xs i notMem
    have vu : s.inner u v = s.inner v v := by
      change s.inner (s.sub v _) v = _
      rw [s.sub_left, s.scale_left, s.symmetric (s.basis (2*i)) v, orth]
      grind
    have ui : s.inner u (s.basis (2*i)) = w i := by
      change s.inner (s.sub v _) _ = _
      rw [s.sub_left, s.scale_left, s.orthonormal, orth]
      simp <;> grind
    have norm : s.inner u u = s.inner v v + (w i)^2 := by
      change s.inner (s.sub v _) u = _
      rw [s.sub_left, s.scale_left, s.symmetric v u, s.symmetric (s.basis (2*i)) u, ui, vu]
      grind
    change s.inner u u = (w i)^2 + total xs _
    have vv : s.inner v v = total xs (fun i => (w i)^2) := ih tail
    grind

/-- Integration laws on an admissible algebra, e.g. bounded measurable functions on the circle. -/
structure PositiveIntegral (T K : Type) [Field K] [LE K] where
  sum : (T → K) → K
  valid : (T → K) → Prop
  valid_mul : ∀ {f g}, valid f → valid g → valid (fun t => f t * g t)
  valid_scale : ∀ c {f}, valid f → valid (fun t => c * f t)
  valid_plus : ∀ {f g}, valid f → valid g → valid (fun t => f t + g t)
  monotone : ∀ {f g}, valid f → valid g → (∀ t, f t ≤ g t) → sum f ≤ sum g
  smul : ∀ c {f}, valid f → sum (fun t => c * f t) = c * sum f
  add : ∀ {f g}, valid f → valid g → sum (fun t => f t + g t) = sum f + sum g

omit [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K] in
theorem PositiveIntegral.valid_sq {T : Type} (m : PositiveIntegral T K) {f : T → K}
    (hf : m.valid f) : m.valid (fun t => (f t)^2) := by
  simpa only [Semiring.pow_succ, Semiring.pow_zero, Semiring.one_mul] using m.valid_mul hf hf

/-- AC4.1. The product-norm and Parseval identities specialize the abstract integrals.
There is no supremum bound on the transform represented by f2. -/
theorem asymmetric_bessel_parseval {T : Type} (s : FourierSpace K) (v : s.V)
    (m : PositiveIntegral T K) (xs : List Nat) (nd : xs.Nodup)
    (f2 rho2 : T → K) (peak mass : K)
    (valid_f : m.valid f2) (valid_g : m.valid rho2)
    (product_norm : s.inner v v = m.sum (fun t => rho2 t * f2 t))
    (nonneg : ∀ t, 0 ≤ f2 t) (peak_bound : ∀ t, rho2 t ≤ peak^2)
    (parseval_cap : m.sum f2 ≤ mass) :
    total xs (fun n => (reCoeff s v n)^2 + (imCoeff s v n)^2) ≤ peak^2 * mass := by
  have integrand := m.monotone (m.valid_mul valid_g valid_f) (m.valid_scale (peak^2) valid_f) (fun t =>
    OrderedRing.mul_le_mul_of_nonneg_right (peak_bound t) (nonneg t))
  rw [m.smul _ valid_f] at integrand
  rw [← product_norm] at integrand
  exact Std.le_trans (complex_bessel s v xs nd)
    (Std.le_trans integrand (OrderedRing.mul_le_mul_of_nonneg_left parseval_cap OrderedRing.sq_nonneg))

/-- Restrict the energy of the first trigonometric polynomial to the minor arcs.
Its full-circle norm is evaluated here from orthogonality. -/
theorem asymmetric_minor_arc_cauchy_parseval {T : Type} (s : FourierSpace K) (v : s.V)
    (m : PositiveIntegral T K) (xs support : List Nat) (nd : xs.Nodup) (ns : support.Nodup)
    (f2 g2 : T → K) (weight : Nat → K) (peak : K) (hf : m.valid f2) (hg : m.valid g2)
    (product : s.inner v v = m.sum (fun t => g2 t * f2 t))
    (positive : ∀ t, 0 ≤ f2 t) (sup : ∀ t, g2 t ≤ peak^2)
    (restrict : m.sum f2 ≤ s.inner (synthesis s weight support) (synthesis s weight support)) :
    total xs (fun n => (reCoeff s v n)^2 + (imCoeff s v n)^2) ≤
      peak^2 * total support (fun n => (weight n)^2) := by
  rw [finite_parseval s weight support ns] at restrict
  exact asymmetric_bessel_parseval s v m xs nd f2 g2 peak _ hf hg product positive sup restrict

/-- Cauchy–Schwarz with strictly positive norm caps. Caps may be increased arbitrarily. -/
theorem integral_product_cap {T : Type} (m : PositiveIntegral T K) (f g : T → K)
    (hf : m.valid f) (hg : m.valid g) {a b : K} (pa : 0 < a) (pb : 0 < b)
    (ha : m.sum (fun t => (f t)^2) ≤ a^2) (hb : m.sum (fun t => (g t)^2) ≤ b^2) :
    m.sum (fun t => f t*g t) ≤ a*b := by
  have hi (t : T) : (2*a*b)*(f t*g t) ≤ b^2*(f t)^2 + a^2*(g t)^2 := by
    have := OrderedRing.sq_nonneg (a := b*f t-a*g t)
    grind
  have fg := m.valid_mul hf hg
  have sf := m.valid_sq hf
  have sg := m.valid_sq hg
  have term₁ := m.valid_scale (b^2) sf
  have term₂ := m.valid_scale (a^2) sg
  have key := m.monotone (m.valid_scale (2*a*b) fg) (m.valid_plus term₁ term₂) hi
  rw [m.smul _ fg, m.add term₁ term₂, m.smul _ sf, m.smul _ sg] at key
  have one := OrderedRing.mul_le_mul_of_nonneg_left ha (OrderedRing.sq_nonneg (a := b))
  have two := OrderedRing.mul_le_mul_of_nonneg_left hb (OrderedRing.sq_nonneg (a := a))
  have pos : 0 < 2*a*b := OrderedRing.mul_pos (OrderedRing.mul_pos (by grind) pa) pb
  apply (Field.IsOrdered.mul_le_mul_iff_of_pos_left pos).mp
  grind

/-- The smoothed output-window kernel bound followed by the two Cauchy inequalities.
bf, bg and jf are positive square roots of caps for B_F, B_G and J_F respectively.
Only F requires a local saving. Absolute transforms are nonnegative. -/
theorem localized_asymmetric_bound {T : Type} (m : PositiveIntegral T K)
    (near : T → PositiveIntegral T K) (f g : T → K) {bf bg jf k h energy : K}
    (hf : m.valid f) (hg : m.valid g)
    (compatible : ∀ t u, m.valid u → (near t).valid u)
    (valid_near : m.valid (fun t => (near t).sum (fun u => f u*g u)))
    (pbf : 0 < bf) (pbg : 0 < bg) (pjf : 0 < jf) (pk : 0 ≤ k*h)
    (pf : ∀ t, 0 ≤ f t) (pg : ∀ t, 0 ≤ g t)
    (global_f : m.sum (fun t => (f t)^2) ≤ bf^2)
    (global_g : m.sum (fun t => (g t)^2) ≤ bg^2)
    (near_subset : ∀ t, (near t).sum (fun u => (g u)^2) ≤ m.sum (fun u => (g u)^2))
    (local_f : ∀ t, (near t).sum (fun u => (f u)^2) ≤ jf^2)
    (kernel : energy ≤ k*h*m.sum (fun t => f t*g t*(near t).sum (fun u => f u*g u))) :
    energy ≤ k*h*(bf*bg)*(jf*bg) := by
  have cap (t : T) := integral_product_cap (near t) f g (compatible t f hf) (compatible t g hg) pjf pbg (local_f t)
    (Std.le_trans (near_subset t) global_g)
  have fg := m.valid_mul hf hg
  have key := m.monotone (m.valid_mul fg valid_near) (m.valid_scale (jf*bg) fg) (fun t => by
    have := OrderedRing.mul_le_mul_of_nonneg_left (cap t) (OrderedRing.mul_nonneg (pf t) (pg t))
    grind)
  rw [m.smul _ fg] at key
  have totalCap := integral_product_cap m f g hf hg pbf pbg global_f global_g
  have allCap := OrderedRing.mul_le_mul_of_nonneg_left totalCap
    (Std.le_of_lt (OrderedRing.mul_pos pjf pbg))
  have bound := OrderedRing.mul_le_mul_of_nonneg_left (Std.le_trans key allCap) pk
  exact Std.le_trans kernel (by grind)

end AsymmetricHarmanShort1Plus1
