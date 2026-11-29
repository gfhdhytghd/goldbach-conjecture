import GaussKloostermanDuality.CRT

namespace TrackQ
open Lean.Grind Dirichlet
attribute [local instance] Semiring.natCast Ring.intCast
variable {R : Type} {q : Nat}

section Ring
variable [CommRing R]

theorem sum_unit_permutation {q} (hq : 0 < q) {u : Int} (hu : UnitAt q u)
    (f : Int → R) (hf : ∀ {a b}, Cong q a b → f a = f b) :
    sum q (fun a => f (u*a)) = sum q (fun a => f a) := by
  let v := inverse q u
  let to := fun a : Nat => rep q (u*a)
  let inv := fun a : Nat => rep q (v*a)
  have cancel (c d : Int) (h : Cong q (c*d) 1) (i : Nat) (hi : i < q) :
      rep q (c*(rep q (d*i) : Int)) = i := by
    have hc := (show Cong q c c from rfl).mul (rep_cong hq (d*i))
    have hd := h.mul (show Cong q (i : Int) i from rfl)
    rw [Int.mul_assoc,Int.one_mul] at hd
    exact (cong_rep_eq (hc.trans hd)).trans (rep_small hi)
  have h := inverse_spec hu
  have h' : Cong q (v*u) 1 := by simpa only [v,Int.mul_comm (inverse q u) u] using h
  exact (sum_congr fun a _ => (hf (rep_cong hq (u*a))).symm).trans
    (sum_bijection (fun a => f a) to inv (fun _ _ => rep_lt hq _) (fun _ _ => rep_lt hq _)
      (cancel v u h') (cancel u v h))

theorem gauss_unit_change (E : AdditivePhase q R) (X : DirichletChar q R) {u : Int}
    (hu : UnitAt q u) (k : Int) : X.val u * gauss E X (u*k) = gauss E X k := by
  let f := fun a : Int => X.val a * E.e (a*k)
  apply Eq.trans _ (sum_unit_permutation E.positive hu f (fun h => by
    dsimp only [f]; rw [X.periodic h, E.periodic (h.mul (show Cong q k k from rfl))]))
  unfold gauss fourier
  rw [← sum_scale]
  apply sum_congr
  intro a _
  simp only [f,X.mul,Int.mul_left_comm (a : Int) u,Semiring.mul_assoc]

/-- Kernel criterion for a primitive character. A unit in each proper reduction
kernel distinguishes the character from a character at that lower modulus. -/
def Primitive (X : DirichletChar q R) := ∀ d, d ∣ q → d < q →
  ∃ u : Int, UnitAt q u ∧ Cong d u 1 ∧ X.val u ≠ 1

theorem gauss_congr (E : AdditivePhase q R) (X : DirichletChar q R) {s k}
    (h : Cong q s k) : gauss E X s = gauss E X k := by
  apply sum_congr
  intro a _
  rw [E.periodic ((show Cong q (a : Int) a from rfl).mul h)]

end Ring

section Field
variable [Field R]

theorem primitive_gauss_twist (E : AdditivePhase q R) (X : DirichletChar q R)
    (hp : Primitive X) (k : Int) : gauss E X k = X.bar.val k * tau E X := by
  by_cases h : UnitAt q k
  · have hχ := X.value_bar h
    have ht := gauss_unit_change E X h 1
    rw [Int.mul_one] at ht
    unfold tau
    rw [← ht]
    grind
  · let g := Int.gcd k q
    let d := q/g
    have hg : 0 < g := Nat.gcd_pos_of_pos_right _ E.positive
    have hbig : 1 < g := by change Int.gcd k q ≠ 1 at h; omega
    have hd : g ∣ q := Nat.gcd_dvd_right ..
    have he : d*g = q := Nat.div_mul_cancel hd
    have hlt : d < q := Nat.div_lt_self E.positive hbig
    obtain ⟨u,hu,heq,hχ⟩ := hp d (he ▸ Nat.dvd_mul_right ..) hlt
    have hk : (g : Int) ∣ k := Int.gcd_dvd_left ..
    have hc : Cong q (u*k) k := by
      obtain ⟨z,hz⟩ := cong_iff.mp heq
      obtain ⟨v,hv⟩ := hk
      apply cong_iff.mpr
      exact ⟨z*v,by rw [← he,Int.natCast_mul]; grind⟩
    have H := gauss_unit_change E X hu k
    rw [gauss_congr E X hc] at H
    have hn : X.val u - 1 ≠ 0 := by grind
    have hi := Field.mul_inv_cancel hn
    have hz : (X.val u-1)*gauss E X k = 0 := by grind
    have hz' := congrArg (· * (X.val u-1)⁻¹) hz
    rw [X.bar.off h,Semiring.zero_mul]
    grind

/-- Fourier recovery at -1 supplies the Gauss product, including conductor one. -/
theorem primitive_tau_product (E : AdditivePhase q R) (X : DirichletChar q R)
    (hp : Primitive X) : tau E X * tau E X.bar = X.val (-1) * (q : R) := by
  have H := fourier_recover E X.val X.periodic (-1)
  calc
    _ = sum q (fun s => E.e (-(s : Int)*(-1)) * fourier E X.val s) := by
      change tau E X * sum q (fun s => X.bar.val s * E.e ((s : Int)*1)) = _
      rw [← sum_scale]
      apply sum_congr
      intro s _
      change _ = _ * gauss E X s
      rw [primitive_gauss_twist E X hp]
      simp only [Int.neg_mul_neg,Int.mul_one]
      grind
    _ = _ := H.trans (CommSemiring.mul_comm ..)

end Field
end TrackQ
