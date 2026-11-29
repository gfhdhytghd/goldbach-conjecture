import CharacterQuotientExceptional1Plus1.Orthogonality

namespace CharacterQuotientExceptional1Plus1.Character
open Lean.Grind
variable {F : Type} [Field F] {q : Nat} {J : Conjugation F}

/-- A character descends when it is constant on the fibers of the reduction of units. -/
def Descends (X : Character q J) (d : Nat) : Prop :=
  d ∣ q ∧ ∀ a b : Int, UnitAt q a → UnitAt q b → Cong d a b → X.val a = X.val b

def IsConductor (X : Character q J) (d : Nat) : Prop :=
  0 < d ∧ X.Descends d ∧ ∀ t, 0 < t → X.Descends t → d ≤ t

private theorem least_level (X : Character q J) (k : Nat) (pos : 0 < k) (hk : X.Descends k) :
    ∃ d, X.IsConductor d := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    by_cases low : ∃ t, 0 < t ∧ t < k ∧ X.Descends t
    · obtain ⟨t,ht,lt,desc⟩ := low
      exact ih t lt ht desc
    · refine ⟨k,pos,hk,?_⟩
      intro t ht desc
      exact Nat.le_of_not_gt (fun lt => low ⟨t,ht,lt,desc⟩)

theorem exists_conductor (X : Character q J) (hq : 0 < q) : ∃ d, X.IsConductor d :=
  least_level X q hq ⟨Nat.dvd_refl q,fun _ _ _ _ h => X.periodic h⟩

theorem conductor_unique {X : Character q J} {d e : Nat} (hd : X.IsConductor d)
    (he : X.IsConductor e) : d = e :=
  Nat.le_antisymm (hd.2.2 _ he.1 he.2.1) (he.2.2 _ hd.1 hd.2.1)

theorem bar_descends (X : Character q J) (d : Nat) : X.bar.Descends d ↔ X.Descends d := by
  constructor
  · rintro ⟨dvd,fn⟩
    refine ⟨dvd,fun a b ua ub h => ?_⟩
    have eqn := congrArg J.adj (fn a b ua ub h)
    simpa only [bar,J.twice] using eqn
  · rintro ⟨dvd,fn⟩
    exact ⟨dvd,fun a b ua ub h => congrArg J.adj (fn a b ua ub h)⟩

theorem bar_conductor (X : Character q J) (d : Nat) : X.bar.IsConductor d ↔ X.IsConductor d := by
  simp only [IsConductor,bar_descends]

theorem conductor_one_iff (X : Character q J) : X.IsConductor 1 ↔ X = principal q J := by
  constructor
  · rintro ⟨_,⟨_,fn⟩,_⟩
    apply ext
    intro a
    by_cases u : UnitAt q a
    · have e := fn a 1 u (by simp [UnitAt]) (by simp [Cong])
      simpa [principal,u,X.one] using e
    · rw [X.off u,(principal q J).off u]
  · rintro rfl
    refine ⟨by decide,⟨Nat.one_dvd _,?_⟩,fun t ht _ => ht⟩
    intro a b ha hb _
    simp [principal,ha,hb]

/-- Primitive conductor test on any common modulus. Equal lifted characters
have identical values on every fiber of reduction to their common conductor. -/
theorem product_conductor_one_iff (X Y : Character q J) {d₁ d₂ : Nat}
    (hX : X.IsConductor d₁) (hY : Y.IsConductor d₂) :
    (X.product Y).IsConductor 1 ↔ d₁ = d₂ ∧ Y = X.bar := by
  rw [conductor_one_iff,product_eq_principal_iff]
  constructor
  · rintro rfl
    exact ⟨conductor_unique hX ((bar_conductor X d₂).mp hY), rfl⟩
  · exact And.right

end CharacterQuotientExceptional1Plus1.Character

namespace CharacterQuotientExceptional1Plus1
open Lean.Grind

private theorem unit_of_dvd {d q : Nat} {a : Int} (h : d ∣ q) (u : UnitAt q a) : UnitAt d a := by
  obtain ⟨k,rfl⟩ := h
  exact (unitAt_product.mp u).1

/-- General (possibly noncoprime) Chinese remainder compatibility. -/
theorem compatible_representative {d t : Nat} {a b : Int} (h : Cong (d.gcd t) a b) :
    ∃ z : Int, Cong d z a ∧ Cong t z b := by
  obtain ⟨m,hm⟩ := cong_iff.mp h
  obtain ⟨x,y,hxy⟩ := bezout_nat d t
  rw [hxy,Int.add_mul] at hm
  refine ⟨a-(d : Int)*x*m,cong_iff.mpr ⟨-x*m, by grind⟩,cong_iff.mpr ⟨y*m,by grind⟩⟩

/-- A residue prime to d has a representative prime to any positive q. -/
theorem lift_unit_residue (q : Nat) (hq : 0 < q) {d : Nat} {a : Int} (u : UnitAt d a) :
    ∃ z : Int, UnitAt q z ∧ Cong d z a := by
  induction q using Nat.strongRecOn generalizing d a with
  | ind q ih =>
    by_cases uq : UnitAt q a
    · exact ⟨a,uq,rfl⟩
    let b := a.natAbs.gcd q
    have bq : b ∣ q := Nat.gcd_dvd_right ..
    have ba : b ∣ a.natAbs := Nat.gcd_dvd_left ..
    have bp : 0 < b := Nat.gcd_pos_of_pos_right _ hq
    have big : 1 < b := by
      change ¬ a.natAbs.gcd q = 1 at uq
      omega
    have db : d.gcd b = 1 := by
      have h := Nat.gcd_dvd_gcd_of_dvd_right d ba
      have co : d.gcd a.natAbs = 1 := Nat.Coprime.symm u
      exact Nat.dvd_one.mp (co ▸ h)
    have compat : Cong (d.gcd b) a 1 := by simp [db,Cong]
    obtain ⟨z,za,zb⟩ := compatible_representative compat
    have uz : UnitAt (d*b) z := unitAt_product.mpr
      ⟨(unitAt_congr za).mpr u,(unitAt_congr zb).mpr (by simp [UnitAt])⟩
    have fact := Nat.mul_div_cancel' bq
    have cp : 0 < q/b := Nat.div_pos (Nat.le_of_dvd hq bq) bp
    obtain ⟨v,vc,vz⟩ := ih (q/b) (Nat.div_lt_self hq big) cp uz
    have ub := (unitAt_product.mp ((unitAt_congr vz).mpr uz)).2
    exact ⟨v,fact ▸ unitAt_product.mpr ⟨ub,vc⟩,(vz.reduce (Nat.dvd_mul_right ..)).trans za⟩

namespace Character
variable {F : Type} [Field F] {q d e : Nat} {J : Conjugation F}

/-- The usual induction relation, stated on units of the target modulus. -/
def Induces (V : Character d J) (X : Character q J) :=
  d ∣ q ∧ ∀ a : Int, UnitAt q a → X.val a = V.val a

private theorem primitive_level_dvd (hq : 0 < q) {V : Character d J} {X : Character q J}
    (v : V.IsConductor d) (lift : V.Induces X) {t : Nat} (xt : X.Descends t) : d ∣ t := by
  have desc : V.Descends (d.gcd t) := by
    refine ⟨Nat.gcd_dvd_left ..,?_⟩
    intro a b ua ub ab
    obtain ⟨x,ux,xa⟩ := lift_unit_residue q hq ua
    have xb : Cong (d.gcd t) b x := ab.symm.trans (xa.reduce (Nat.gcd_dvd_left ..)).symm
    obtain ⟨z,zb,zx⟩ := compatible_representative xb
    have uz : UnitAt (d*t) z := unitAt_product.mpr
      ⟨(unitAt_congr zb).mpr ub,(unitAt_congr zx).mpr (unit_of_dvd xt.1 ux)⟩
    obtain ⟨y,uy,yz⟩ := lift_unit_residue q hq uz
    have yb := (yz.reduce (Nat.dvd_mul_right d t)).trans zb
    have yx := (yz.reduce (Nat.dvd_mul_left t d)).trans zx
    exact (V.periodic xa).symm.trans ((lift.2 x ux).symm.trans
      ((xt.2 x y ux uy yx.symm).trans ((lift.2 y uy).trans (V.periodic yb))))
  have eqn := Nat.le_antisymm (v.2.2 _ (Nat.gcd_pos_of_pos_left _ v.1) desc)
    (Nat.le_of_dvd v.1 (Nat.gcd_dvd_left d t))
  exact eqn ▸ Nat.gcd_dvd_right d t

theorem lift_conductor (hq : 0 < q) {V : Character d J} {X : Character q J}
    (v : V.IsConductor d) (lift : V.Induces X) : X.IsConductor d := by
  refine ⟨v.1,⟨lift.1,fun a b ua ub h =>
    (lift.2 _ ua).trans ((V.periodic h).trans (lift.2 _ ub).symm)⟩,?_⟩
  exact fun _ ht xt => Nat.le_of_dvd ht (primitive_level_dvd hq v lift xt)

theorem product_conductor_dvd_lcm {k : Nat} (hq : 0 < q)
    {V : Character d J} {W : Character e J} {Z : Character k J}
    {X Y : Character q J} (vx : V.Induces X) (wy : W.Induces Y)
    (z : Z.IsConductor k) (prodLift : Z.Induces (X.product Y)) : k ∣ d.lcm e := by
  apply primitive_level_dvd hq z prodLift
  refine ⟨Nat.lcm_dvd vx.1 wy.1,?_⟩
  intro a b ua ub h
  change X.val a * Y.val a = X.val b * Y.val b
  rw [vx.2 a ua,vx.2 b ub,wy.2 a ua,wy.2 b ub,
      V.periodic (h.reduce (Nat.dvd_lcm_left d e)),
      W.periodic (h.reduce (Nat.dvd_lcm_right d e))]

/-- The primitive inverse criterion, including equality on the original, possibly
different conductor moduli. Equality of the two functions compares their zero extensions. -/
theorem primitive_product_iff (hq : 0 < q) {V : Character d J} {W : Character e J}
    {X Y : Character q J} (v : V.IsConductor d) (w : W.IsConductor e)
    (vx : V.Induces X) (wy : W.Induces Y) :
    (X.product Y).IsConductor 1 ↔ d = e ∧ ∀ a : Int, W.val a = J.adj (V.val a) := by
  have equiv := product_conductor_one_iff X Y (lift_conductor hq v vx) (lift_conductor hq w wy)
  constructor
  · intro h
    obtain ⟨hde,hxy⟩ := equiv.mp h
    subst e
    refine ⟨rfl,?_⟩
    intro a
    by_cases u : UnitAt d a
    · obtain ⟨z,uz,za⟩ := lift_unit_residue q hq u
      have h := congrArg (fun A : Character q J => A.val z) hxy
      change Y.val z = J.adj (X.val z) at h
      rwa [wy.2 z uz,vx.2 z uz,W.periodic za,V.periodic za] at h
    · rw [W.off u,V.off u,J.zero]
  · rintro ⟨hde,h⟩
    apply equiv.mpr
    refine ⟨hde,ext (fun a => ?_)⟩
    by_cases u : UnitAt q a
    · change Y.val a = J.adj (X.val a)
      rw [wy.2 a u,vx.2 a u,h a]
    · rw [Y.off u,X.bar.off u]

private theorem phase_congr (E : Phase q J) {a b : Int} (h : Cong q a b) : E.e a = E.e b := by
  obtain ⟨k,hk⟩ := cong_iff.mp h
  have he := (E.kernel ((q : Int)*k)).mpr (Int.dvd_mul_right _ _)
  rw [show a = b+(q : Int)*k by omega,E.add,he,Semiring.mul_one]

private theorem gauss_scale_unit (E : Phase q J) (X : Character q J) {a : Int}
    (u : UnitAt q a) (k : Int) : X.val a * gauss E X (a*k) = gauss E X k := by
  let f := fun b : Int => X.val b * E.e (b*k)
  have periodic : ∀ {b c}, Cong q b c → f b = f c := by
    intro b c h
    change X.val b * E.e (b*k) = X.val c * E.e (c*k)
    rw [X.periodic h,phase_congr E (h.mul (show Cong q k k from rfl))]
  have h := sum_unit_permutation E.positive u f periodic
  rw [gauss,← sum_scale]
  refine Eq.trans ?_ h
  apply sum_congr; intro b _
  simp only [f,X.mul]
  rw [show (b : Int)*(a*k) = (a*b)*k by grind]; grind only

/-- A nonzero induced Gauss sum at k forces its primitive conductor to
divide every divisor t of q with q dividing t*k. Take t=q/gcd(q,k). -/
theorem gauss_support {V : Character d J} {X : Character q J} (E : Phase q J)
    (v : V.IsConductor d) (vx : V.Induces X) {t : Nat} {k : Int}
    (tq : t ∣ q) (period : (q : Int) ∣ (t : Int)*k) (nz : gauss E X k ≠ 0) : d ∣ t := by
  apply primitive_level_dvd E.positive v vx
  refine ⟨tq,?_⟩
  intro a b ua ub ab
  obtain ⟨m,hm⟩ := cong_iff.mp ab
  obtain ⟨p,hp⟩ := period
  have eqfreq : Cong q (a*k) (b*k) := by
    apply cong_iff.mpr
    exact ⟨p*m,by grind only⟩
  have eqg : gauss E X (a*k) = gauss E X (b*k) := by
    apply sum_congr; intro z _
    rw [phase_congr E ((show Cong q (z : Int) z from rfl).mul eqfreq)]
  have x := gauss_scale_unit E X ua k
  have y := gauss_scale_unit E X ub k
  rw [eqg] at x
  have gn : gauss E X (b*k) ≠ 0 := by
    intro hz
    rw [hz,Semiring.mul_zero] at y
    exact nz y.symm
  have inv := Field.mul_inv_cancel gn
  have hxy := congrArg (fun z : F => z*(gauss E X (b*k))⁻¹) (x.trans y.symm)
  grind only

end Character
end CharacterQuotientExceptional1Plus1
