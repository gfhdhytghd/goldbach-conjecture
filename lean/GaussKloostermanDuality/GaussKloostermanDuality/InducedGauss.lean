import GaussKloostermanDuality.PrimitiveGauss

namespace TrackQ
open Lean.Grind Dirichlet
attribute [local instance] Semiring.natCast Ring.intCast
variable {R : Type} {f t : Nat}

section Ring
variable [CommRing R]

private theorem lift_blocks {h} (E : AdditivePhase (f*h) R) (X : DirichletChar f R) (k : Int) :
    sum (f*h) (fun a => X.val a * E.e (a*k)) =
      if (h : Int) ∣ k then (h : R)*gauss (E.restrict h f (Nat.mul_comm ..)) X (k/h) else 0 := by
  rw [sum_blocks,sum_swap]
  let W := fun a : Nat => X.val a * E.e (a*k)
  have term (a y : Nat) : X.val (f*y+a : Nat)*E.e ((f*y+a : Nat)*k) = W a * E.e ((f : Int)*y*k) := by
    have hp : Cong f (f*y+a : Nat) a := by simp [Cong]
    rw [X.periodic hp]
    simp only [W, Int.natCast_add,Int.add_mul,Int.natCast_mul,E.add]
    grind
  simp only [term,sum_scale,E.orthogonal f h rfl]
  by_cases hk : (h : Int) ∣ k
  · simp only [ite_eq_left hk]
    unfold gauss fourier
    rw [← sum_scale]
    apply sum_congr
    intro a _
    have he : ((h : Int)*(a*(k/h))) = a*k := by have := Int.mul_ediv_cancel' hk; grind
    change W a * _ = _ * (X.val a * E.e ((h : Int)*(a*(k/h))))
    rw [he]; dsimp [W]; grind
  · simp [hk,Semiring.mul_zero]

/-- Induction from f to f*t, before invoking primitivity at the small modulus. -/
theorem gauss_induced (E : AdditivePhase (f*t) R) (X : DirichletChar f R) (k : Int) :
    gauss E (X.induce (f*t) (Nat.dvd_mul_right ..)) k = divisorSum t (fun j h =>
      if (h : Int) ∣ k then muR j * X.val j * (h : R) *
        gauss (E.restrict t f (Nat.mul_comm ..)) X (k/h) else 0) := by
  let F := fun a : Nat => X.val a * E.e (a*k)
  have ht := Nat.pos_of_mul_pos_left E.positive
  have hs := sieve_lifts ht f F
  rw [Nat.mul_comm t f] at hs
  apply Eq.trans _ (hs.trans _)
  · apply sum_congr
    intro a _
    change (if UnitAt (f*t) a then X.val a else 0) * _ = (if UnitAt t a then F a else _)
    by_cases hf : UnitAt f a <;> by_cases ht' : UnitAt t a <;>
      simp [unitAt_product,F, *,X.off,Semiring.zero_mul]
  · apply divisor_congr ht
    intro j h _ _ hjh
    let A := E.restrict j (f*h) (by rw [← hjh]; grind)
    have hw : sum (h*f) (fun x => F (j*x)) =
        X.val j * sum (f*h) (fun x => X.val x * A.e (x*k)) := by
      rw [Nat.mul_comm h f,← sum_scale]
      apply sum_congr
      intro x _
      simp only [F,Int.natCast_mul,X.mul,A,AdditivePhase.restrict,Semiring.mul_assoc]
    rw [hw,lift_blocks A X k]
    split <;> rename_i hk
    · have he : A.restrict h f (Nat.mul_comm ..) = E.restrict t f (Nat.mul_comm ..) := by
        cases hjh
        cases E
        simp only [A,AdditivePhase.restrict,Int.natCast_mul,Int.mul_assoc]
      rw [he]; grind
    · grind

theorem tau_induced (E : AdditivePhase (f*t) R) (X : DirichletChar f R) :
    tau E (X.induce (f*t) (Nat.dvd_mul_right ..)) =
      muR t * X.val t * tau (E.restrict t f (Nat.mul_comm ..)) X := by
  unfold tau
  rw [gauss_induced,divisor_flip (Nat.pos_of_mul_pos_left E.positive)]
  have ht := Nat.pos_of_mul_pos_left E.positive
  have hd := divisor_pick (R := R) ht (Nat.one_dvd t)
    (fun _ j => muR j * X.val j * gauss (E.restrict t f (Nat.mul_comm ..)) X 1)
  simp only [Nat.div_one] at hd
  apply Eq.trans _ hd
  apply divisor_congr ht
  intro h j _ _ _
  have hh : (h : Int) ∣ 1 ↔ h = 1 := by
    change (h : Int) ∣ ((1 : Nat) : Int) ↔ _
    rw [Int.natCast_dvd_natCast,Nat.dvd_one]
  by_cases he : h = 1 <;> simp [he,hh,Semiring.natCast_one,Semiring.mul_one]

end Ring

/-- F14 with a signed twist and no coprimality restriction between f and t. -/
theorem trackF_F14 [Field R] (E : AdditivePhase (f*t) R) (X : DirichletChar f R)
    (hp : Primitive X) (k : Int) :
    gauss E (X.induce (f*t) (Nat.dvd_mul_right ..)) k =
      tau (E.restrict t f (Nat.mul_comm ..)) X * divisorSum t (fun h j =>
        if (h : Int) ∣ k then (h : R) * muR j * X.val j * X.bar.val (k/h) else 0) := by
  let A := E.restrict t f (Nat.mul_comm ..)
  rw [gauss_induced,divisor_flip (Nat.pos_of_mul_pos_left E.positive)]
  unfold divisorSum
  rw [← sum_scale]
  apply sum_congr
  intro h _
  split <;> (try split) <;> (try simp only [primitive_gauss_twist _ X hp]) <;> grind

end TrackQ
