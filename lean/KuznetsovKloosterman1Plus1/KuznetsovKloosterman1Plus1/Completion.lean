import KuznetsovKloosterman1Plus1.Foundation.Dispersion
import KuznetsovKloosterman1Plus1.Foundation.CyclotomicPhase

namespace AA1
open Lean.Grind TrackQ Dispersion
attribute [local instance] Semiring.natCast

variable {R : Type} [CommRing R] {p r L : Nat}

noncomputable def freq (q : Nat) (i : KlIndex) (x : Nat) := i.h*i.k*inverse q x
noncomputable def base (q : Nat) (i : KlIndex) (N : Int) (x : Nat) :=
  i.s*x+N*i.h*inverse q x

noncomputable def productAt (E₁ : AdditivePhase p R) (E₂ : AdditivePhase r R)
    (i j : KlIndex) (N m : Int) : R :=
  kloosterman E₁ i.s (i.h*(N-m*i.k)) * kloosterman E₂ (-j.s) (-(j.h*(N-m*j.k)))

/-- a=L/p, b=L/r. The two local characters are restrictions of a single
primitive L-character. This fixes their relative twists even on common factors. -/
noncomputable def complete (E : AdditivePhase L R) (a b : Nat) (ha : a*p=L) (hb : b*r=L)
    (i j : KlIndex) (ell N : Int) : R :=
  sum L fun m => productAt (E.restrict a p ha) (E.restrict b r hb) i j N m * E.e (ell*m)

noncomputable def fibre (E : AdditivePhase L R) (a b p r : Nat) (i j : KlIndex) (ell N : Int) : R :=
  (L:R) * sum p (fun x => sum r fun y =>
    if x.Coprime p ∧ y.Coprime r ∧ (L:Int) ∣ ell-a*freq p i x+b*freq r j y
    then E.e (a*base p i N x-b*base r j N y) else 0)

theorem completion (E : AdditivePhase L R) (a b : Nat) (ha : a*p=L) (hb : b*r=L)
    (i j : KlIndex) (ell N : Int) :
    complete E a b ha hb i j ell N = fibre E a b p r i j ell N := by
  let f := fun (x y m : Nat) => if x.Coprime p ∧ y.Coprime r then
    E.e (a*base p i N x-b*base r j N y) * E.e (m*(ell-a*freq p i x+b*freq r j y)) else 0
  calc
    _ = sum L (fun m => sum p fun x => sum r fun y => f x y m) := by
      apply sum_congr
      intro m _
      unfold productAt kloosterman
      simp only [← sum_scale_right]
      apply sum_congr
      intro x _
      rw [← sum_scale,← sum_scale_right]
      apply sum_congr
      intro y _
      by_cases hx : x.Coprime p <;> by_cases hy : y.Coprime r
      · dsimp only [f]
        rw [ite_eq_left hx,ite_eq_left hy,ite_eq_left ⟨hx,hy⟩]
        simp only [AdditivePhase.restrict,← E.add]
        congr 1
        dsimp [base,freq]; grind
      all_goals simp [hx,hy,f,Semiring.mul_zero,Semiring.zero_mul]
    _ = sum p (fun x => sum r fun y => sum L fun m => f x y m) := by
      rw [sum_swap]
      exact sum_congr fun _ _ => sum_swap ..
    _ = _ := by
      unfold fibre
      rw [← sum_scale]
      apply sum_congr
      intro x _
      rw [← sum_scale]
      apply sum_congr
      intro y _
      by_cases h : x.Coprime p ∧ y.Coprime r
      · simp only [f,ite_eq_left h, sum_scale,E.full]
        split <;> grind
      · have hh : ¬ (x.Coprime p ∧ y.Coprime r ∧ (L:Int) ∣ ell-a*freq p i x+b*freq r j y) :=
          fun H => h ⟨H.1,H.2.1⟩
        simp [f,h,hh,Semiring.mul_zero]

def finSum (n : Nat) (f : Fin n → R) : R :=
  sum n fun m => if hm : m < n then f ⟨m,hm⟩ else 0

private theorem lcm_lift_left (p r : Nat) : (p.lcm r / p)*p = p.lcm r :=
  Nat.div_mul_cancel (Nat.dvd_lcm_left ..)
private theorem lcm_lift_right (p r : Nat) : (p.lcm r / r)*r = p.lcm r :=
  Nat.div_mul_cancel (Nat.dvd_lcm_right ..)

/-- Literal correlation over Fin(lcm p r), with all repeated prime factors. -/
theorem lcm_completion (E : AdditivePhase (p.lcm r) R) (i j : KlIndex) (ell N : Int) :
    let L := p.lcm r
    let E₁ := E.restrict (L/p) p (lcm_lift_left p r)
    let E₂ := E.restrict (L/r) r (lcm_lift_right p r)
    finSum L (fun m => productAt E₁ E₂ i j N m.val * E.e (ell*m.val)) =
      fibre E (L/p) (L/r) p r i j ell N := by
  apply Eq.trans _ (completion E _ _ (lcm_lift_left p r) (lcm_lift_right p r) i j ell N)
  exact sum_congr fun m hm => dite_eq_left hm

private theorem prod_periodic (E₁ : AdditivePhase p R) (E₂ : AdditivePhase r R)
    (i j : KlIndex) (N : Int) {m n : Int} (h₁ : Cong p m n) (h₂ : Cong r m n) :
    productAt E₁ E₂ i j N m = productAt E₁ E₂ i j N n := by
  have each {q : Nat} (E : AdditivePhase q R) (s h k : Int) (hc : Cong q m n) :
      kloosterman E s (h*(N-m*k)) = kloosterman E s (h*(N-n*k)) := by
    apply sum_congr
    intro x _
    split
    next =>
      apply E.periodic
      exact (show Cong q (s*x) (s*x) from rfl).add
        (((show Cong q h h from rfl).mul ((show Cong q N N from rfl).add
          (hc.mul (show Cong q k k from rfl)).neg)).mul (show Cong q (inverse q x) _ from rfl))
    next => rfl
  unfold productAt
  simp only [← Int.neg_mul]
  rw [each E₁ _ _ _ h₁, each E₂ _ _ _ h₂]

/-- Exact finite-window Fourier completion. The unrestricted smooth Poisson
version with its rapidly decaying integer dual is stated in the manuscript. -/
theorem window_completion (E : AdditivePhase (p.lcm r) R) (T : Nat) (W : Nat → R)
    (i j : KlIndex) (N : Int) :
    let L := p.lcm r
    let E₁ := E.restrict (L/p) p (lcm_lift_left p r)
    let E₂ := E.restrict (L/r) r (lcm_lift_right p r)
    (L:R) * sum T (fun m => W m * productAt E₁ E₂ i j N m) =
      sum L (fun ell => (sum T fun m => W m * E.e (-(ell:Int)*m)) *
        fibre E (L/p) (L/r) p r i j ell N) := by
  dsimp only
  rw [finite_poisson E T W _ (fun h => prod_periodic _ _ _ _ _
    (h.reduce (Nat.dvd_lcm_left ..)) (h.reduce (Nat.dvd_lcm_right ..)))]
  apply sum_congr
  intro ell _
  apply congrArg ((sum T fun m => W m * E.e (-(ell:Int)*m)) * ·)
  simpa only [fourier,complete, Int.mul_comm (ell:Int)] using
    completion E _ _ (lcm_lift_left p r) (lcm_lift_right p r) i j ell N

/-- Local restricted phase, including empty and nonunit fibres. A negative
sign supplies complex conjugation without imposing an involution on R. -/
noncomputable def localG (E : AdditivePhase p R) (sign : Int) (i : KlIndex) (N t : Int) : R :=
  sum p fun x => if x.Coprime p ∧ Cong p (freq p i x) t then E.e (sign*base p i N x) else 0

private theorem split_slope (hc : p.Coprime r) (u v e : Int) :
    ((p*r:Nat):Int) ∣ e-r*u+p*v ↔
      Cong p u (inverse p r*e) ∧ Cong r v (inverse r p*(-e)) := by
  rw [← solve_unit (show UnitAt p r from hc.symm), ← solve_unit (show UnitAt r p from hc)]
  let z := e-r*u+p*v
  have hp : Cong p z 0 ↔ Cong p (r*u) e := by
    have he : Cong p z (e-r*u) := by simp [Cong,z]
    change z % (p:Int) = 0 % (p:Int) ↔ (r*u) % p = e % p
    rw [he,Int.zero_emod]
    exact Int.emod_eq_emod_iff_emod_sub_eq_zero.symm.trans eq_comm
  have hr : Cong r z 0 ↔ Cong r (p*v) (-e) := by
    have eqn : z = p*v-(-e)-r*u := by dsimp [z]; grind
    have he : Cong r z (p*v-(-e)) := by simp [Cong,eqn,Int.sub_emod]
    change z % (r:Int) = 0 % (r:Int) ↔ (p*v) % r = (-e) % r
    rw [he,Int.zero_emod]
    exact Int.emod_eq_emod_iff_emod_sub_eq_zero.symm
  have eqv : Cong (p*r) z 0 ↔ Cong p z 0 ∧ Cong r z 0 :=
    ⟨fun h => ⟨h.reduce (Nat.dvd_mul_right ..),h.reduce (Nat.dvd_mul_left ..)⟩,
     fun h => Cong.crt hc h.1 h.2⟩
  simpa only [cong_iff,Int.sub_zero] using (eqv.trans (and_congr hp hr))

theorem coprime_factorization (E : AdditivePhase (p*r) R) (hc : p.Coprime r)
    (i j : KlIndex) (ell N : Int) :
    complete E r p (Nat.mul_comm ..) rfl i j ell N =
      ((p*r:Nat):R) * (localG (E.restrict r p (Nat.mul_comm ..)) 1 i N (inverse p r*ell) *
      localG (E.restrict p r rfl) (-1) j N (inverse r p*(-ell))) := by
  rw [completion]
  unfold fibre localG
  congr 1
  rw [← sum_scale_right]
  apply sum_congr
  intro x _
  rw [← sum_scale]
  apply sum_congr
  intro y _
  simp only [split_slope hc]
  by_cases hx : x.Coprime p ∧ Cong p (freq p i x) (inverse p r*ell) <;>
    by_cases hy : y.Coprime r ∧ Cong r (freq r j y) (inverse r p*(-ell))
  · rw [ite_eq_left ⟨hx.1,hy.1,hx.2,hy.2⟩,ite_eq_left hx,ite_eq_left hy]
    simp only [AdditivePhase.restrict,← E.add]
    congr 1
    grind
  all_goals
    grind

theorem local_unit_zero (E : AdditivePhase p R) (hp : 1 < p) (i : KlIndex)
    (hu : UnitAt p (i.h*i.k)) (N sign : Int) : localG E sign i N 0 = 0 := by
  apply Eq.trans _ (sum_zero p)
  apply sum_congr
  intro x _
  apply ite_eq_right
  intro h
  have hprod := unitAt_mul.mp ((unitAt_congr (inverse_spec (show UnitAt p (x:Int) from h.1))).mpr
    (show UnitAt p 1 by simp [UnitAt]))
  have hfreq : UnitAt p (freq p i x) := unitAt_mul.mpr ⟨hu,hprod.2⟩
  have hz := (unitAt_congr h.2).mp hfreq
  simp [UnitAt] at hz
  omega

theorem coprime_unit_zero (E : AdditivePhase (p*r) R) (hc : p.Coprime r)
    (hp : 1 < p) (i j : KlIndex) (hu : UnitAt p (i.h*i.k)) (N : Int) :
    complete E r p (Nat.mul_comm ..) rfl i j 0 N = 0 := by
  rw [coprime_factorization E hc,Int.mul_zero,local_unit_zero _ hp i hu]
  grind

end AA1
