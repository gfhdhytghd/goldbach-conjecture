import SubLiEffectiveGoldbach1Plus1.Divisors

namespace SubLiEffectiveGoldbach1Plus1
open Lean.Grind
attribute [local instance] Semiring.natCast
variable {R : Type} [Field R] [LE R] [LT R] [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [OrderedRing R]

theorem total_le {ι : Type} (xs : List ι) (f g : ι → R) (h : ∀ x ∈ xs, f x ≤ g x) :
    total xs f ≤ total xs g := by
  induction xs with
  | nil => exact Std.le_refl _
  | cons x xs ih =>
    have h₁ := h x (by simp)
    have h₂ := ih (fun y hy => h y (by simp [hy]))
    change f x + total xs f ≤ g x + total xs g
    grind only

theorem total_nonneg {ι : Type} (xs : List ι) (f : ι → R) (h : ∀ x ∈ xs, 0 ≤ f x) :
    0 ≤ total xs f := by
  induction xs with
  | nil => exact Std.le_refl _
  | cons x xs ih =>
    have h₁ := h x (by simp)
    have h₂ := ih (fun y hy => h y (by simp [hy]))
    change 0 ≤ f x + total xs f
    grind only

noncomputable def peak (xs : List Nat) (f : Nat → R) : R := by
  classical
  exact xs.foldr (fun k m => if f k ≤ m then m else f k) 0

theorem peak_ge (xs : List Nat) (f : Nat → R) :
    0 ≤ peak xs f ∧ ∀ k ∈ xs, f k ≤ peak xs f := by
  classical
  induction xs with
  | nil => simp [peak]
  | cons i xs ih =>
    change 0 ≤ (if f i ≤ peak xs f then _ else _) ∧ _
    change 0 ≤ _ ∧ ∀ k ∈ i :: xs, f k ≤ (if f i ≤ peak xs f then _ else _)
    by_cases h : f i ≤ peak xs f <;> simp only [h,ite_true,ite_false,List.mem_cons]
    · exact ⟨ih.1, fun k hk => hk.elim (fun e => e ▸ h) (ih.2 k)⟩
    · constructor
      · grind only
      · intro k hk
        rcases hk with rfl | hk
        · exact Std.le_refl _
        · have := ih.2 k hk; grind only

def tauTo (P d : Nat) := ((List.range' 1 P).filter (fun k => decide (k ∣ d))).length

private theorem count_weight (ks : List Nat) (d : Nat) (v : R) :
    total ks (fun k => if k ∣ d then v else 0) =
      (((ks.filter (fun k => decide (k ∣ d))).length : Nat) : R)*v := by
  induction ks with
  | nil => simp [total,Semiring.natCast_zero,Semiring.zero_mul]
  | cons k ks ih => by_cases h : k ∣ d <;>
      simp [total,h,Semiring.natCast_succ] at ih ⊢ <;> grind only

/-- w is the nonnegative square root on conductors. Inputs a are V/sqrt(d).
The right hand side is the actual finite maximum times the divisor-weighted mass. -/
theorem asymmetric_supremum {ι : Type} (P : Nat) (xs : List ι) (d : ι → Nat)
    (a : ι → R) (ha : ∀ i ∈ xs, 0 ≤ a i) (w : Nat → R)
    (hw : ∀ k, 0 ≤ w k) (hsq : ∀ k, w k*w k = (k : R))
    (hmon : ∀ i ∈ xs, ∀ k, k ∣ d i → w k ≤ w (d i)) :
    let ks := List.range' 1 P
    let S := multiples xs d a
    total ks (fun k => (phi k : R)*S k*S k) ≤
      peak ks (fun k => w k*S k) * total xs (fun i => (tauTo P (d i) : R)*w (d i)*a i) := by
  let ks := List.range' 1 P
  let S := multiples xs d a
  let M := peak ks (fun k => w k*S k)
  have positive k : 0 ≤ S k := total_nonneg xs _ (fun i hi => by
    by_cases h : k ∣ d i <;> simp [h,ha i hi])
  obtain ⟨hM, hm⟩ := peak_ge ks (fun k => w k*S k)
  change 0 ≤ M at hM
  change ∀ k ∈ ks, w k*S k ≤ M at hm
  have first := total_le ks (fun k => (phi k : R)*S k*S k) (fun k => M*(w k*S k))
    (fun k hk => by
      have hn : phi k ≤ k := by simpa [phi,residues] using
        (List.length_filter_le (p := fun x => x.gcd k == 1) (l := List.range k))
      have hp := OrderedRing.natCast_le_natCast_of_le (R := R) _ _ hn
      have h₁ := OrderedRing.mul_le_mul_of_nonneg_right hp (OrderedRing.mul_nonneg (positive k) (positive k))
      have h₂ := OrderedRing.mul_le_mul_of_nonneg_right (hm k hk) (OrderedRing.mul_nonneg (hw k) (positive k))
      rw [← hsq k] at h₁
      change (w k*S k)*(w k*S k) ≤ M*(w k*S k) at h₂
      grind only)
  rw [total_scale] at first
  apply Std.le_trans first
  apply OrderedRing.mul_le_mul_of_nonneg_left _ hM
  change total ks (fun k => w k*total xs _) ≤ _
  have eqn : total ks (fun k => w k*multiples xs d a k) =
      total xs (fun i => total ks (fun k => w k*(if k ∣ d i then a i else 0))) := by
    rw [← total_swap]
    apply congrArg List.sum; apply List.map_congr_left
    intro k _; exact (total_scale xs _ _).symm
  change total ks (fun k => w k*multiples xs d a k) ≤ _
  rw [eqn]
  apply total_le
  intro i hi
  have hi' := total_le ks (fun k => w k*(if k ∣ d i then a i else 0))
    (fun k => if k ∣ d i then w (d i)*a i else 0) (fun k _ => by
      by_cases h : k ∣ d i
      · simpa [h] using OrderedRing.mul_le_mul_of_nonneg_right (hmon i hi k h) (ha i hi)
      · simp [h,Semiring.mul_zero])
  rw [count_weight] at hi'
  change _ ≤ ((ks.filter _).length : R)*w (d i)*a i
  grind only

/-- A finite feature vector for each conductor. The two lists are split
using the actual depth of each zero, with equality assigned to the low part. -/
theorem two_zone_gram (points coords : List Nat) (depth : Nat → Rat) (cut : Rat)
    (feature : Nat → Nat → R) :
    let lo := fun j => total points (fun i => if depth i ≤ cut then feature i j else 0)
    let hi := fun j => total points (fun i => if cut < depth i then feature i j else 0)
    let all := fun j => total points (fun i => feature i j)
    total coords (fun j => (all j)^2) =
      total coords (fun j => (lo j)^2) + 2*total coords (fun j => lo j*hi j) +
      total coords (fun j => (hi j)^2) ∧
    total coords (fun j => (all j)^2) ≤
      2*(total coords (fun j => (lo j)^2) + total coords (fun j => (hi j)^2)) := by
  intro lo hi all
  have split (j : Nat) : all j = lo j + hi j := by
    dsimp [all,lo,hi]
    rw [← total_add]
    apply congrArg List.sum; apply List.map_congr_left
    intro i _; by_cases h : depth i ≤ cut
    · simp [h,Rat.not_lt.mpr h] <;> grind only
    · simp [h,(show cut < depth i by grind)] <;> grind only
  have expand (j) : (all j)^2 = ((lo j)^2+2*(lo j*hi j))+(hi j)^2 := by rw [split]; grind only
  constructor
  · have h := funext expand
    rw [h,total_add,total_add,total_scale]
  · rw [← total_add, ← total_scale]
    apply total_le
    intro j _
    have := OrderedRing.sq_nonneg (a := lo j-hi j)
    rw [split]; grind only

theorem absorb_divisors {ν slope cut u : Rat} (hs : 0 ≤ slope)
    (hν : ν ≤ slope*cut) (hu : cut ≤ u) : ν ≤ slope*u :=
  Rat.le_trans hν (Rat.mul_le_mul_of_nonneg_left hu hs)

/-- Powers of P after summing both real-slot tails and the high zeros. -/
theorem real_ordinate_budget {s j f : Rat} (hs : 0 < s) (hj : 10 < s*(j-1))
    (hf : f ≤ 1) : 2-s*j < -f/2 ∧ 5/2-s*(j-1) < -f/2 := by grind only

end SubLiEffectiveGoldbach1Plus1
