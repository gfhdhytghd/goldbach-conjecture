import GaussKloostermanDuality.Characters

namespace TrackQ
open Lean.Grind
variable {R : Type} [CommRing R]

private theorem sum_solve {m} (hm : 0 < m) (u c : Int) (hu : UnitAt m u) (z : R) :
    sum m (fun x => if Cong m (u*x) c then z else 0) = z := by
  let j := rep m (inverse m u*c)
  have hj := rep_lt hm (inverse m u*c)
  have hx {x : Nat} (h : x < m) : Cong m (u*x) c ↔ x = j := by
    rw [solve_unit hu, ← cong_small h hj]
    change _ = _ ↔ _ = _
    rw [rep_cong hm]
  exact (sum_congr fun x h => by simp only [hx h]).trans
    ((sum_single m j z).trans (ite_eq_left hj))

/-- CRT coordinates are n*x+m*y. Both additive local phases are restrictions of E. -/
theorem sum_crt {m n : Nat} (hm : 0 < m) (hn : 0 < n) (hc : m.Coprime n) (f : Int → R)
    (hf : ∀ {a b}, Cong (m*n) a b → f a = f b) :
    sum (m*n) (fun a => f a) = sum m (fun x => sum n (fun y => f (n*(x : Int)+m*(y : Int)))) := by
  let Q := m*n
  have hQ := Nat.mul_pos hm hn
  let loc := fun (a x y : Nat) => Cong m (n*(x : Int)) a ∧ Cong n (m*(y : Int)) a
  have selected (a : Nat) : f a = sum m (fun x => sum n (fun y => if loc a x y then f a else 0)) := by
    apply (sum_solve hm n a (show UnitAt m n from hc.symm) (f a)).symm.trans
    apply sum_congr
    intro x _
    by_cases h : Cong m (n*(x : Int)) a
    · simp only [h,ite_true,loc,true_and]
      exact (sum_solve hn m a hc (f a)).symm
    · simp [loc,h]
  have assembled (a x y : Nat) : loc a x y ↔ Cong Q a (n*(x : Int)+m*(y : Int)) := by
    have h₁ : Cong m (n*(x : Int)+m*(y : Int)) (n*(x : Int)) := by simp [Cong]
    have h₂ : Cong n (n*(x : Int)+m*(y : Int)) (m*(y : Int)) := by simp [Cong]
    constructor
    · rintro ⟨e₁,e₂⟩
      exact Cong.crt hc (e₁.symm.trans h₁.symm) (e₂.symm.trans h₂.symm)
    · intro h
      exact ⟨h₁.symm.trans (h.reduce (Nat.dvd_mul_right ..)).symm,
        h₂.symm.trans (h.reduce (Nat.dvd_mul_left ..)).symm⟩
  calc
    _ = _ := sum_congr (n := Q) fun a _ => selected a
    _ = _ := sum_swap Q m _
    _ = _ := by
      apply sum_congr
      intro x _
      rw [sum_swap Q n]
      apply sum_congr
      intro y _
      let c := n*(x : Int)+m*(y : Int)
      have hj := rep_lt hQ c
      have hsel {a : Nat} (ha : a < Q) : loc a x y ↔ a = rep Q c := by
        rw [assembled, ← cong_small ha hj]
        change _ = _ ↔ _ = _
        rw [rep_cong hQ]
      exact (sum_congr fun a ha => by simp only [hsel ha]; rfl).trans
        ((sum_pick hj (fun a => f a)).trans (hf (rep_cong hQ c)))

theorem gauss_crt {m n} (E : AdditivePhase (m*n) R) (X : DirichletChar m R)
    (Y : DirichletChar n R) (hc : m.Coprime n) (k : Int) :
    gauss E (X.tensor Y) k =
      X.val n * Y.val m *
      gauss (E.restrict n m (Nat.mul_comm ..)) X k * gauss (E.restrict m n rfl) Y k := by
  let A := E.restrict n m (Nat.mul_comm ..)
  let B := E.restrict m n rfl
  let f := fun a : Int => (X.tensor Y).val a * E.e (a*k)
  have hs := sum_crt (Nat.pos_of_mul_pos_right E.positive) (Nat.pos_of_mul_pos_left E.positive) hc f
    (fun h => by dsimp only [f]; rw [(X.tensor Y).periodic h,E.periodic (h.mul (show Cong (m*n) k k from rfl))])
  change sum (m*n) (fun a => f a) = _
  rw [hs]
  let F := fun x : Nat => X.val x * A.e (x*k)
  let G := fun y : Nat => Y.val y * B.e (y*k)
  have hab (x y : Nat) : f (n*(x : Int)+m*(y : Int)) =
      (X.val n * Y.val m * F x) * G y := by
    have hx : Cong m (n*(x : Int)+m*(y : Int)) (n*(x : Int)) := by simp [Cong]
    have hy : Cong n (n*(x : Int)+m*(y : Int)) (m*(y : Int)) := by simp [Cong]
    dsimp [f,DirichletChar.tensor,F,G,A,B,AdditivePhase.restrict]
    rw [X.periodic hx,Y.periodic hy,X.mul,Y.mul,Int.add_mul,E.add,Int.mul_assoc,Int.mul_assoc]
    grind
  simp only [hab, sum_scale, sum_scale_right]
  rfl

theorem tau_crt {m n} (E : AdditivePhase (m*n) R) (X : DirichletChar m R)
    (Y : DirichletChar n R) (hc : m.Coprime n) :
    tau E (X.tensor Y) = X.val n * Y.val m *
      tau (E.restrict n m (Nat.mul_comm ..)) X * tau (E.restrict m n rfl) Y :=
  gauss_crt E X Y hc 1

private noncomputable def localLift (m n : Nat) (a : Int) :=
  1 + n*inverse m n*(a-1)

private theorem localLift_left {m n} (hc : m.Coprime n) (a : Int) :
    Cong m (localLift m n a) a := by
  have h := (inverse_spec (show UnitAt m n from hc.symm)).mul (show Cong m (a-1) (a-1) from rfl)
  have H := (show Cong m 1 1 from rfl).add h
  have he : 1 + 1*(a-1) = a := by grind
  exact H.trans (congrArg (· % (m : Int)) he)

private theorem localLift_right (m n : Nat) (a : Int) : Cong n (localLift m n a) 1 := by
  simp [localLift,Cong,Int.mul_assoc]

/-- Restriction to the factor (a,1) in CRT coordinates, with no choice of local character. -/
noncomputable def DirichletChar.component {Q} (X : DirichletChar Q R) (m n : Nat)
    (he : m*n = Q) (hc : m.Coprime n) : DirichletChar m R where
  val a := X.val (localLift m n a)
  periodic := by
    intro a b h
    apply X.periodic
    rw [← he]
    exact Cong.crt hc ((localLift_left hc a).trans (h.trans (localLift_left hc b).symm))
      ((localLift_right m n a).trans (localLift_right m n b).symm)
  one := by simp [localLift,X.one]
  mul a b := by
    rw [← X.mul]
    apply X.periodic
    rw [← he]
    apply Cong.crt hc
    · exact (localLift_left hc _).trans (((localLift_left hc a).mul (localLift_left hc b)).symm)
    · have h := (localLift_right m n a).mul (localLift_right m n b)
      simp only [Int.one_mul] at h
      exact (localLift_right m n _).trans h.symm
  off := by
    intro a ha
    apply X.off
    rw [← he]
    intro hu
    exact ha ((unitAt_congr (localLift_left hc a)).mp (unitAt_product.mp hu).1)

theorem DirichletChar.crt_components {m n} (X : DirichletChar (m*n) R) (hc : m.Coprime n) :
    (X.component m n rfl hc).tensor (X.component n m (Nat.mul_comm ..) hc.symm) = X := by
  apply DirichletChar.ext
  intro a
  change X.val (localLift m n a) * X.val (localLift n m a) = X.val a
  rw [← X.mul]
  apply X.periodic
  apply Cong.crt hc
  · simpa only [Int.mul_one] using (localLift_left hc a).mul (localLift_right n m a)
  · simpa only [Int.one_mul] using (localLift_right m n a).mul (localLift_left hc.symm a)

theorem gauss_crt_character {m n} (E : AdditivePhase (m*n) R) (Z : DirichletChar (m*n) R)
    (hc : m.Coprime n) (k : Int) :
    let X := Z.component m n rfl hc
    let Y := Z.component n m (Nat.mul_comm ..) hc.symm
    gauss E Z k = X.val n * Y.val m *
      gauss (E.restrict n m (Nat.mul_comm ..)) X k * gauss (E.restrict m n rfl) Y k := by
  dsimp only
  exact (congrArg (fun χ => gauss E χ k) (Z.crt_components hc)).symm.trans (gauss_crt _ _ _ hc k)

end TrackQ
