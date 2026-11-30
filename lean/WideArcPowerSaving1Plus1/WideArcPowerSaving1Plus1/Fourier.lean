import Std
import Init.Grind.Ordered.Field

namespace WideArcPowerSaving1Plus1
open Std Lean.Grind

variable {K : Type} [Field K] [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]

def total {R : Type} [Zero R] [Add R] (xs : List Nat) (f : Nat → R) : R :=
  (xs.map f).sum

section Algebra
omit [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]

theorem total_congr {s : List Nat} {f g : Nat → K} (eq : ∀ i ∈ s, f i = g i) :
    total s f = total s g := congrArg List.sum (List.map_congr_left eq)

@[simp] theorem total_nil (f : Nat → K) : total [] f = 0 := rfl
@[simp] theorem total_cons (i : Nat) (s : List Nat) (f : Nat → K) :
    total (i :: s) f = f i + total s f := by simp [total]

@[simp] theorem total_zero (s : List Nat) : total s (fun _ => (0 : K)) = 0 := by
  induction s <;> simp [*] <;> grind

theorem total_add (s : List Nat) (f g : Nat → K) :
    total s (fun i => f i + g i) = total s f + total s g := by
  induction s <;> simp [*] <;> grind

theorem total_mul (s : List Nat) (c : K) (f : Nat → K) :
    total s (fun i => c * f i) = c * total s f := by
  induction s <;> simp [*] <;> grind

theorem total_swap (s t : List Nat) (f : Nat → Nat → K) :
    total s (fun i => total t (f i)) = total t (fun j => total s (fun i => f i j)) := by
  induction s with
  | nil => simp
  | cons i s ih => simp only [total_cons, ih, total_add]

theorem total_point (s : List Nat) (nd : s.Nodup) (i : Nat) (f : Nat → K) :
    total s (fun j => if i=j then f j else 0) = if i ∈ s then f i else 0 := by
  induction s with
  | nil => simp
  | cons j s ih =>
    obtain ⟨hj,tailNd⟩ := List.nodup_cons.mp nd
    by_cases h : i = j
    · subst j; simp [ih tailNd, hj, Semiring.add_zero]
    · simp [h, ih tailNd] <;> grind

/-- Row coordinates of a finite realification of complex Fourier synthesis. -/
def coord (s : List Nat) (z : Nat → K) (c : Nat → Nat → K) (n : Nat) :=
  total s (fun i => z i * c n i)

def sqCoeff (s : List Nat) (z : Nat → K) (c t : Nat → Nat → K) (n : Nat) :=
  (coord s z c n)^2 + (coord s z t n)^2

def gram (rows : List Nat) (v : Nat → K) (c t : Nat → Nat → K) (i j : Nat) :=
  total rows (fun n => v n * (c n i*c n j + t n i*t n j))

/-- Exact finite kernel expansion before taking absolute values. -/
theorem gram_energy (rows s : List Nat) (v z : Nat → K) (c t : Nat → Nat → K) :
    total rows (fun n => v n * sqCoeff s z c t n) =
      total s (fun i => total s (fun j => z i*z j*gram rows v c t i j)) := by
  have single (a : Nat → Nat → K) (n : Nat) :
      total s (fun i => total s (fun j => z i*z j*(a n i*a n j))) = (coord s z a n)^2 := by
    unfold coord
    calc
      _ = total s (fun i => z i*a n i * total s (fun j => z j*a n j)) := by
        apply total_congr
        intro i _
        rw [← total_mul]
        exact total_congr (by intros; grind)
      _ = (total s (fun j => z j*a n j)) * total s (fun j => z j*a n j) := by
        rw [← total_mul]
        exact total_congr (by intros; grind)
      _ = _ := by grind
  calc
    _ = total rows (fun n => total s (fun i =>
        total s (fun j => v n * (z i*z j*(c n i*c n j + t n i*t n j))))) := by
      apply total_congr
      intro n _
      simp only [total_mul, sqCoeff, ← single]
      apply congrArg (fun k => v n*k)
      rw [← total_add]
      apply total_congr
      intro i _
      rw [← total_add]
      exact total_congr (by intros; grind)
    _ = _ := by
      rw [total_swap]
      apply total_congr
      intro i _
      rw [total_swap]
      apply total_congr
      intro j _
      unfold gram
      rw [← total_mul]
      exact total_congr (by intros; grind)

/-- Parseval for any finite grid with the stated character orthogonality and normalization. -/
theorem finite_parseval (rows s : List Nat) (nd : s.Nodup) (v z : Nat → K)
    (c t : Nat → Nat → K)
    (orth : ∀ i ∈ s, ∀ j ∈ s, gram rows v c t i j = if i=j then 1 else 0) :
    total rows (fun n => v n * sqCoeff s z c t n) = total s (fun i => (z i)^2) := by
  rw [gram_energy]
  apply total_congr
  intro i hi
  calc
    _ = total s (fun j => if i=j then (z j)^2 else 0) := by
      apply total_congr
      intro j hj
      rw [orth i hi j hj]
      by_cases e : i=j <;> simp [e] <;> grind
    _ = _ := by simp [total_point s nd, hi]

end Algebra

theorem total_le {s : List Nat} {f g : Nat → K} (le : ∀ i ∈ s, f i ≤ g i) :
    total s f ≤ total s g := by
  induction s with
  | nil => simp
  | cons i s ih =>
    have h := ih (fun j hj => le j (List.mem_cons_of_mem _ hj))
    have h₁ := le i (by simp)
    simp only [total_cons]
    grind

theorem total_nonneg {s : List Nat} {f : Nat → K} (h : ∀ i ∈ s, 0 ≤ f i) :
    0 ≤ total s f := by simpa using total_le h

/-- A nonnegative symmetric kernel costs only one local mass. The cross product
splits into f(i)g(j) and f(j)g(i), and exchanging i,j gives identical costs. -/
theorem symmetric_local_energy (s : List Nat) (w f g : Nat → K)
    (mask : Nat → Nat → K) (J : K) (hw : ∀ i ∈ s, 0 ≤ w i)
    (hm : ∀ i ∈ s, ∀ j ∈ s, 0 ≤ mask i j)
    (sym : ∀ i ∈ s, ∀ j ∈ s, mask i j = mask j i)
    (localMass : ∀ i ∈ s, total s (fun j => w j*mask i j*(f j)^2) ≤ J) :
    total s (fun i => total s (fun j => w i*w j*mask i j*(f i*g i)*(f j*g j))) ≤
      J * total s (fun i => w i*(g i)^2) := by
  let cross := fun i j => w i*w j*mask i j*(f j)^2*(g i)^2
  let prod := fun i j => w i*w j*mask i j*(f i*g i)*(f j*g j)
  have two : total s (fun i => total s (fun j => 2*prod i j)) ≤
      total s (fun i => total s (fun j => cross i j + cross j i)) := by
    apply total_le
    intro i hi
    apply total_le
    intro j hj
    have sq := OrderedRing.sq_nonneg (a := f i*g j - f j*g i)
    have weight := OrderedRing.mul_nonneg (OrderedRing.mul_nonneg (hw i hi) (hw j hj)) (hm i hi j hj)
    have := OrderedRing.mul_nonneg weight sq
    dsimp [prod, cross]
    rw [← sym i hi j hj]
    grind
  simp only [total_mul, total_add] at two
  have swap := total_swap s s cross
  have half : total s (fun i => total s (prod i)) ≤ total s (fun i => total s (cross i)) := by
    grind
  apply Std.le_trans half
  rw [← total_mul]
  apply total_le
  intro i hi
  have pos := OrderedRing.mul_nonneg (hw i hi) (OrderedRing.sq_nonneg (a := g i))
  calc
    _ = (w i*(g i)^2) * total s (fun j => w j*mask i j*(f j)^2) := by
      rw [← total_mul]
      exact total_congr (by intros; dsimp [cross]; grind)
    _ ≤ (w i*(g i)^2)*J := OrderedRing.mul_le_mul_of_nonneg_left (localMass i hi) pos
    _ = _ := by grind

/-- Localized two-scale Bessel estimate. The pointwise input is a majorant
of the output-window Gram kernel, not a bound on the resulting energy. -/
theorem localized_bessel (rows s : List Nat) (v w f g : Nat → K) (c t mask : Nat → Nat → K)
    {k J : K} (hk : 0 ≤ k) (hw : ∀ i ∈ s, 0 ≤ w i) (hf : ∀ i ∈ s, 0 ≤ f i)
    (hg : ∀ i ∈ s, 0 ≤ g i) (hm : ∀ i ∈ s, ∀ j ∈ s, 0 ≤ mask i j)
    (sym : ∀ i ∈ s, ∀ j ∈ s, mask i j = mask j i)
    (kernel : ∀ i ∈ s, ∀ j ∈ s, gram rows v c t i j ≤ k * mask i j)
    (localMass : ∀ i ∈ s, total s (fun j => w j*mask i j*(f j)^2) ≤ J) :
    total rows (fun n => v n * sqCoeff s (fun i => w i*f i*g i) c t n) ≤
      k * J * total s (fun i => w i*(g i)^2) := by
  rw [gram_energy]
  have zpos (i : Nat) (hi : i ∈ s) :=
    OrderedRing.mul_nonneg (OrderedRing.mul_nonneg (hw i hi) (hf i hi)) (hg i hi)
  calc
    _ ≤ total s (fun i => total s (fun j => k*(w i*w j*mask i j*(f i*g i)*(f j*g j)))) := by
      apply total_le
      intro i hi
      apply total_le
      intro j hj
      have := OrderedRing.mul_le_mul_of_nonneg_left (kernel i hi j hj)
        (OrderedRing.mul_nonneg (zpos i hi) (zpos j hj))
      grind
    _ = _ := by
      simp only [total_mul]
    _ ≤ k*(J*total s (fun i => w i*(g i)^2)) :=
      OrderedRing.mul_le_mul_of_nonneg_left (symmetric_local_energy s w f g mask J hw hm sym localMass) hk
    _ = _ := by grind

end WideArcPowerSaving1Plus1
