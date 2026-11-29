import RoughChowlaGoldbach1Plus1.Master

namespace RoughChowlaGoldbach1Plus1

/-- Sum of the two squared errors for the dyadic target asymptotics. -/
noncomputable def correlationError (N z : Nat) (I W : Rat) : Rat :=
  (conv (r N z) (r N z) - (1+I)^2*W)^2 +
  (conv (signedR N z) (signedR N z) - (1-I)^2*W)^2

/-- A weighted sum of the genuine prime, mixed, and product-pair squared errors. -/
noncomputable def componentError (N z : Nat) (I W : Rat) : Rat :=
  4*(conv (a N z) (a N z)-W)^2 + 8*(conv (a N z) (b N z)-I*W)^2 +
  4*(conv (b N z) (b N z)-I^2*W)^2

theorem square_transfer {N z : Nat} (hz : 2 ≤ z) (hN : N < z^3) (I W : Rat) :
    correlationError N z I W ≤ componentError N z I W := by
  let A := conv (a N z) (a N z)
  let B := conv (a N z) (b N z)
  let C := conv (b N z) (b N z)
  have h₁ := (master_identities hz hN).1
  have h₂ := mixed_identity hz hN
  have hr : conv (r N z) (r N z) = A+2*B+C := by dsimp [A,B,C]; grind
  have hs : conv (signedR N z) (signedR N z) = A-2*B+C := by dsimp [A,B,C]; grind
  unfold correlationError componentError
  rw [hr,hs]
  change _ ≤ 4*(A-W)^2+8*(B-I*W)^2+4*(C-I^2*W)^2
  have convex : 0 ≤ ((A-W)-(C-I^2*W))^2 := by
    exact Lean.Grind.OrderedRing.sq_nonneg
  grind

private theorem total_mono {n : Nat} (f g : Fin n → Rat) (h : ∀ i, f i ≤ g i) :
    total f ≤ total g := by
  induction n with
  | zero => simp [total]
  | succ n ih =>
    have t := ih (fun i => f i.succ) (fun i => g i.succ) (fun i => h i.succ)
    have h₀ := h 0
    simp only [total,List.ofFn_succ,List.sum_cons] at t ⊢
    grind

/-- Arbitrary targets, moving cutoffs, and nonnegative weights (including 1/N).
    The circle-method estimates on the three component errors are analytic inputs. -/
theorem target_mean_square {k : Nat} (N z : Fin k → Nat) (w W : Fin k → Rat) (I : Rat)
    (hz : ∀ i, 2 ≤ z i) (hN : ∀ i, N i < z i ^ 3) (hw : ∀ i, 0 ≤ w i) :
    total (fun i => w i * correlationError (N i) (z i) I (W i)) ≤
    total (fun i => w i * componentError (N i) (z i) I (W i)) :=
  total_mono _ _ fun i =>
    Rat.mul_le_mul_of_nonneg_left (square_transfer (hz i) (hN i) I (W i)) (hw i)

end RoughChowlaGoldbach1Plus1
