import Std

/-! Finite rational second moments on an interval with an arbitrary involution. -/
namespace LinnikGoldbach

def total : {M : Nat} → (Fin M → Rat) → Rat
  | 0, _ => 0
  | _ + 1, f => f 0 + total (fun i => f i.succ)

private theorem total_const (M : Nat) (c : Rat) :
    total (fun _ : Fin M => c) = (M : Rat) * c := by
  induction M with
  | zero => simp [total]
  | succ M ih => simp only [total, ih, Rat.natCast_add, Rat.natCast_ofNat]; grind

private theorem total_add {M} (f g : Fin M → Rat) :
    total (fun i => f i + g i) = total f + total g := by
  induction M with
  | zero => simp only [total]; grind
  | succ M ih => simp only [total, ih]; grind

private theorem total_sub {M} (f g : Fin M → Rat) :
    total (fun i => f i - g i) = total f - total g := by
  induction M with
  | zero => simp only [total]; grind
  | succ M ih => simp only [total, ih]; grind

private theorem total_scale {M} (c : Rat) (f : Fin M → Rat) :
    total (fun i => c * f i) = c * total f := by
  induction M with
  | zero => simp [total]
  | succ M ih => simp only [total, ih]; grind

theorem total_nonneg {M} {f : Fin M → Rat} (h : ∀ i, 0 ≤ f i) : 0 ≤ total f := by
  induction M with
  | zero => exact Rat.le_refl
  | succ M ih => exact Rat.add_nonneg (h 0) (ih (fun i => h i.succ))

theorem positive_summand {M} {f : Fin M → Rat} (h : 0 < total f) : ∃ i, 0 < f i := by
  induction M with
  | zero => exact False.elim (Rat.lt_irrefl h)
  | succ M ih =>
    by_cases h₀ : 0 < f 0
    · exact ⟨0, h₀⟩
    · have ht : 0 < total (fun i => f i.succ) := by unfold total at h; grind
      obtain ⟨i, hi⟩ := ih ht
      exact ⟨i.succ, hi⟩

private theorem total_swap {M K} (f : Fin M → Fin K → Rat) :
    total (fun i => total (f i)) = total (fun j => total (fun i => f i j)) := by
  induction M with
  | zero => simp [total, total_const]
  | succ M ih =>
    change total (f 0) + total (fun i => total (f i.succ)) =
      total (fun j => f 0 j + total (fun i => f i.succ j))
    rw [total_add, ih]

private theorem total_at {M} (k : Fin M) (f : Fin M → Rat) :
    total (fun i => if i = k then f i else 0) = f k := by
  induction M with
  | zero => exact k.elim0
  | succ M ih =>
    refine Fin.cases ?_ (fun j => ?_) k
    · simp [total, Fin.succ_ne_zero, total_const, Rat.add_zero]
    · simpa [total, Ne.symm (Fin.succ_ne_zero j), Rat.zero_add] using ih j (fun i => f i.succ)

/-- Sum the matrix with one selected entry in each row, then in each column. -/
theorem total_involution {M} (σ : Fin M → Fin M) (inv : ∀ i, σ (σ i) = i)
    (f : Fin M → Rat) : total (fun i => f (σ i)) = total f := by
  have flip (i j : Fin M) : (j = σ i) ↔ (i = σ j) :=
    ⟨fun h => by rw [h, inv], fun h => by rw [h, inv]⟩
  calc
    _ = total (fun i => total (fun j => if j = σ i then f j else 0)) :=
      congrArg total (funext (fun i => (total_at (σ i) f).symm))
    _ = _ := total_swap _
    _ = total f := by
      apply congrArg total
      funext j
      calc
        _ = total (fun i => if i = σ j then f j else 0) := by
          apply congrArg total
          funext i
          by_cases h : j = σ i
          · rw [ite_eq_left h, ite_eq_left ((flip i j).mp h)]
          · rw [ite_eq_right h, ite_eq_right (mt (flip i j).mpr h)]
        _ = _ := total_at (σ j) (fun _ => f j)

def deviation {M} (r : Fin M → Rat) (μ : Rat) (i : Fin M) := r i - μ

def energy {M} (u : Fin M → Rat) := total (fun i => u i ^ 2)

def convolution {M} (σ : Fin M → Fin M) (u v : Fin M → Rat) :=
  total (fun i => u i * v (σ i))

def mainTerm {M} (r₁ r₂ : Fin M → Rat) (μ₁ μ₂ : Rat) :=
  (M : Rat) * μ₁ * μ₂ + μ₂ * total (deviation r₁ μ₁) + μ₁ * total (deviation r₂ μ₂)

theorem antipodal_expansion {M} (σ : Fin M → Fin M) (inv : ∀ i, σ (σ i) = i)
    (r₁ r₂ : Fin M → Rat) (μ₁ μ₂ : Rat) :
    convolution σ r₁ r₂ = mainTerm r₁ r₂ μ₁ μ₂ +
      convolution σ (deviation r₁ μ₁) (deviation r₂ μ₂) := by
  have term (i : Fin M) : r₁ i * r₂ (σ i) = μ₁ * μ₂ + μ₂ * deviation r₁ μ₁ i +
      μ₁ * deviation r₂ μ₂ (σ i) + deviation r₁ μ₁ i * deviation r₂ μ₂ (σ i) := by
    unfold deviation
    grind
  unfold convolution mainTerm
  simp only [term, total_add, total_scale, total_const, total_involution σ inv]
  grind

theorem energy_nonneg {M} (u : Fin M → Rat) : 0 ≤ energy u :=
  total_nonneg (fun _ => Lean.Grind.OrderedRing.sq_nonneg)

/-- Lagrange's identity, proved by summing squares of two-by-two minors. -/
private theorem cauchy {M} (u v : Fin M → Rat) :
    (total (fun i => u i * v i)) ^ 2 ≤ energy u * energy v := by
  let d := total (fun i => u i * v i)
  have row (a b : Rat) : 0 ≤ energy v * a^2 + energy u * b^2 - (2*d) * (a*b) := by
    have non := total_nonneg (f := fun j => (a*v j - b*u j)^2)
      (fun _ => Lean.Grind.OrderedRing.sq_nonneg)
    have term (j : Fin M) : (a*v j - b*u j)^2 =
        a^2 * (v j)^2 + b^2 * (u j)^2 - (2*a*b) * (u j * v j) := by grind
    simp only [term, total_sub, total_add, total_scale] at non
    change 0 ≤ a^2 * energy v + b^2 * energy u - (2*a*b) * d at non
    grind
  have non := total_nonneg (fun i => row (u i) (v i))
  simp only [total_sub, total_add, total_scale] at non
  change 0 ≤ energy v * energy u + energy u * energy v - (2*d) * d at non
  change d^2 ≤ energy u * energy v
  grind

theorem antipodal_cauchy {M} (σ : Fin M → Fin M) (inv : ∀ i, σ (σ i) = i)
    (u v : Fin M → Rat) : (convolution σ u v)^2 ≤ energy u * energy v := by
  have h := cauchy u (fun i => v (σ i))
  have he := total_involution σ inv (fun j => (v j)^2)
  unfold energy at h ⊢
  rw [he] at h
  exact h

theorem convolution_positive {M} (σ : Fin M → Fin M) (inv : ∀ i, σ (σ i) = i)
    (r₁ r₂ : Fin M → Rat) (μ₁ μ₂ : Rat)
    (hm : 0 < mainTerm r₁ r₂ μ₁ μ₂)
    (hgap : energy (deviation r₁ μ₁) * energy (deviation r₂ μ₂) < (mainTerm r₁ r₂ μ₁ μ₂)^2) :
    0 < convolution σ r₁ r₂ := by
  let c := mainTerm r₁ r₂ μ₁ μ₂
  let z := convolution σ (deviation r₁ μ₁) (deviation r₂ μ₂)
  have hs : z^2 < c^2 := Std.lt_of_le_of_lt (antipodal_cauchy σ inv _ _) hgap
  rw [antipodal_expansion σ inv]
  change 0 < c + z
  change 0 < c at hm
  apply Classical.byContradiction
  intro h
  have hp := Rat.mul_nonneg (a := -(c+z)) (b := c-z) (by grind) (by grind)
  grind

theorem positive_antipodal_pair {M} (σ : Fin M → Fin M) (inv : ∀ i, σ (σ i) = i)
    (r₁ r₂ : Fin M → Rat) (μ₁ μ₂ : Rat) (h₁ : ∀ i, 0 ≤ r₁ i) (h₂ : ∀ i, 0 ≤ r₂ i)
    (hm : 0 < mainTerm r₁ r₂ μ₁ μ₂)
    (hgap : energy (deviation r₁ μ₁) * energy (deviation r₂ μ₂) < (mainTerm r₁ r₂ μ₁ μ₂)^2) :
    ∃ i, 0 < r₁ i ∧ 0 < r₂ (σ i) := by
  obtain ⟨i, hp⟩ := positive_summand (convolution_positive σ inv r₁ r₂ μ₁ μ₂ hm hgap)
  change 0 < r₁ i * r₂ (σ i) at hp
  refine ⟨i, Rat.lt_of_le_of_ne (h₁ i) ?_, Rat.lt_of_le_of_ne (h₂ (σ i)) ?_⟩
  · intro hz
    rw [← hz, Rat.zero_mul] at hp
    exact Rat.lt_irrefl hp
  · intro hz
    rw [← hz, Rat.mul_zero] at hp
    exact Rat.lt_irrefl hp

end LinnikGoldbach
