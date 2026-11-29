import KroneckerAntipodal1Plus1.Goldbach

namespace KroneckerAntipodal1Plus1
open Lean.Grind

/-- Dependence only on x mod d when x ranges over the units mod q.
    This definition retains the distinction between conductor and modulus at nonunits. -/
def FactorsOnUnits {K : Type} (q d : Nat) (f : Int → K) : Prop :=
  ∀ x y, UnitAt q x → UnitAt q y → (d : Int) ∣ x-y → f x = f y

structure HasConductor {K : Type} (q : Nat) (f : Int → K) (d : Nat) : Prop where
  divides : d ∣ q
  factors : FactorsOnUnits q d f
  least : ∀ e, e ∣ q → FactorsOnUnits q e f → d ∣ e

private theorem bezout (a b : Nat) : ∃ s t : Int, (a.gcd b : Int) = a*s+b*t := by
  induction a, b using Nat.gcd.induction with
  | H0 n => exact ⟨0,1,by simp⟩
  | H1 a b _ ih =>
    obtain ⟨s,t,h⟩ := ih
    refine ⟨t-(b/a : Nat)*s,s,?_⟩
    rw [Nat.gcd_rec, h, Int.natCast_emod, Int.natCast_ediv]
    have := Int.mul_ediv_add_emod (b : Int) a
    grind

private theorem transport_unit {q : Nat} {x y : Int} (h : (q : Int) ∣ x-y) :
    UnitAt q x ↔ UnitAt q y := by
  obtain ⟨v,hv⟩ := h
  have e : x = y+v*q := by grind
  simp [UnitAt, e]

private theorem join_units {q r : Nat} {x : Int} (a : UnitAt q x) (b : UnitAt r x) :
    UnitAt (q*r) x := Nat.coprime_mul_iff_right.mpr ⟨a,b⟩

private theorem split_units {q r : Nat} {x : Int} (a : UnitAt (q*r) x) :
    UnitAt q x ∧ UnitAt r x := Nat.coprime_mul_iff_right.mp a

private theorem restrict_div {a b : Nat} (dvd : a ∣ b) {x : Int} (h : (b : Int) ∣ x) :
    (a : Int) ∣ x := Int.dvd_trans (Int.natCast_dvd_natCast.mpr dvd) h

/-- Vary the first CRT coordinate while holding the second at the unit 1. -/
private theorem factor_left {K : Type} [CommRing K] {q r e : Nat} {f g : Int → K}
    (cop : q.Coprime r) (he : e ∣ q*r)
    (fq : FactorsOnUnits q q f) (gr : FactorsOnUnits r r g) (one : g 1 = 1)
    (prod : FactorsOnUnits (q*r) e (fun x => f x*g x)) :
    FactorsOnUnits q (e.gcd q) f := by
  obtain ⟨s,t,h⟩ := bezout q r
  rw [cop.gcd_eq_one] at h
  let lift := fun x : Int => 1+r*t*(x-1)
  have left (x : Int) : (q : Int) ∣ lift x-x := by
    refine ⟨-s*(x-1),?_⟩
    have eq : (r : Int)*t = 1-q*s := by grind
    dsimp [lift]; rw [eq]; grind
  have right (x : Int) : (r : Int) ∣ lift x-1 := ⟨t*(x-1),by dsimp [lift]; grind⟩
  have rightUnit (x : Int) : UnitAt r (lift x) := (transport_unit (right x)).mpr (by simp [UnitAt])
  have leftUnit (x : Int) (u : UnitAt q x) := (transport_unit (left x)).mpr u
  intro x y ux uy xy
  obtain ⟨k,hk⟩ := xy
  obtain ⟨j,hj⟩ := Nat.dvd_gcd_mul_iff_dvd_mul.mpr he
  have multiple : ((e.gcd q : Nat) : Int)*r = (e : Int)*j := by exact_mod_cast hj
  have diff : (e : Int) ∣ lift x-lift y := by
    refine ⟨j*t*k,?_⟩
    calc
      _ = (r : Int)*t*(x-y) := by dsimp [lift]; grind
      _ = (((e.gcd q : Nat) : Int)*r)*t*k := by rw [hk]; grind
      _ = _ := by rw [multiple]; grind
  have eq := prod _ _ (join_units (leftUnit x ux) (rightUnit x))
    (join_units (leftUnit y uy) (rightUnit y)) diff
  change f (lift x)*g (lift x) = f (lift y)*g (lift y) at eq
  have u1 : UnitAt r 1 := by simp [UnitAt]
  rw [fq _ _ (leftUnit x ux) ux (left x), fq _ _ (leftUnit y uy) uy (left y),
      gr _ _ (rightUnit x) u1 (right x), gr _ _ (rightUnit y) u1 (right y), one] at eq
  grind

/-- The product of characters on coprime moduli has exactly the product conductor.
    The proof needs only normalized unit-class functions, hence also applies to
    complex-valued characters without choosing generators of their unit groups. -/
theorem coprime_product_conductor {K : Type} [CommRing K] {q r d b : Nat} {f g : Int → K}
    (cop : q.Coprime r) (hf : HasConductor q f d) (hg : HasConductor r g b)
    (oneF : f 1 = 1) (oneG : g 1 = 1) :
    HasConductor (q*r) (fun x => f x*g x) (d*b) := by
  have fq : FactorsOnUnits q q f := fun x y hx hy eq =>
    hf.factors x y hx hy (restrict_div hf.divides eq)
  have gr : FactorsOnUnits r r g := fun x y hx hy eq =>
    hg.factors x y hx hy (restrict_div hg.divides eq)
  refine ⟨Nat.mul_dvd_mul hf.divides hg.divides, ?_, ?_⟩
  · intro x y hx hy dvd
    obtain ⟨xq,xr⟩ := split_units hx
    obtain ⟨yq,yr⟩ := split_units hy
    have a := hf.factors x y xq yq (restrict_div (Nat.dvd_mul_right d b) dvd)
    have b' := hg.factors x y xr yr (restrict_div (Nat.dvd_mul_left b d) dvd)
    simp only [a,b']
  · intro e he product
    have h₁ := hf.least _ (Nat.gcd_dvd_right ..) (factor_left cop he fq gr oneG product)
    have swapped : FactorsOnUnits (r*q) e (fun x => g x*f x) := by
      rw [Nat.mul_comm r q]
      intro x y ux uy xy
      have h := product x y ux uy xy
      change f x*g x = f y*g y at h
      grind
    have h₂ := hg.least _ (Nat.gcd_dvd_right ..)
      (factor_left cop.symm (Nat.mul_comm q r ▸ he) gr fq oneF swapped)
    have eq : e.gcd q * e.gcd r = e :=
      (cop.gcd_mul e).symm.trans (Nat.gcd_eq_left he)
    rw [← eq]
    exact Nat.mul_dvd_mul h₁ h₂

private theorem char_factors {D g} (c : OddQuadratic D g) : FactorsOnUnits D D g := by
  intro x y _ _ eq
  apply c.congruent
  exact Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.dvd_iff_emod_eq_zero.mp eq)

theorem odd_prime_character_primitive {p g} (hp : TruePrime p) (c : OddQuadratic p g) :
    HasConductor p g p := by
  refine ⟨Nat.dvd_refl _,char_factors c,?_⟩
  intro e he factors
  by_cases same : e = p
  · exact same ▸ Nat.dvd_refl _
  · have small : e < p := by have := Nat.le_of_dvd (by have := hp.1; omega) he; omega
    have one : e = 1 := hp.2 ⟨e,small⟩ he
    subst e
    have bad := factors 1 (-1) (by simp [UnitAt]) (by simp [UnitAt]) (by decide)
    rw [c.one, c.odd] at bad
    omega

theorem jacobi15_primitive :
    HasConductor 15 (fun n => jacobi15 (residue 15 n)) 15 := by
  have c := table_character jacobi15_laws
  refine ⟨Nat.dvd_refl _,char_factors c,?_⟩
  intro e he fac
  by_cases h : e = 15
  · exact h ▸ Nat.dvd_refl _
  · have cases : ∀ k : Fin 16, k.val ∣ 15 → k.val = 1 ∨ k.val = 3 ∨ k.val = 5 ∨ k.val = 15 := by decide
    rcases cases ⟨e,by have := Nat.le_of_dvd (by decide : 0 < 15) he; omega⟩ he with a | a | a | a
    · change e = 1 at a
      subst e
      have bad := fac 1 7 (by decide) (by decide) (by decide)
      exact False.elim ((by decide : jacobi15 (residue 15 1) ≠ jacobi15 (residue 15 7)) bad)
    · change e = 3 at a
      subst e
      have bad := fac 1 7 (by decide) (by decide) (by decide)
      exact False.elim ((by decide : jacobi15 (residue 15 1) ≠ jacobi15 (residue 15 7)) bad)
    · change e = 5 at a
      subst e
      have bad := fac 1 11 (by decide) (by decide) (by decide)
      exact False.elim ((by decide : jacobi15 (residue 15 1) ≠ jacobi15 (residue 15 11)) bad)
    · exact a ▸ Nat.dvd_refl _

/-- Every smaller positive modulus is coprime to the prime defining the model. -/
theorem prime_modulus_twist {K : Type} [CommRing K] {q p d : Nat} {f g : Int → K}
    (hp : TruePrime p) (hq : 0 < q) (lt : q < p)
    (hf : HasConductor q f d) (hg : HasConductor p g p) (oneF : f 1 = 1) (oneG : g 1 = 1) :
    HasConductor (q*p) (fun x => f x*g x) (d*p) ∧ 1 < d*p := by
  have small : q.gcd p < p := Nat.lt_of_le_of_lt (Nat.le_of_dvd hq (Nat.gcd_dvd_left ..)) lt
  have cop : q.Coprime p := hp.2 ⟨q.gcd p,small⟩ (Nat.gcd_dvd_right ..)
  have hd : 0 < d := Nat.pos_of_dvd_of_pos hf.divides hq
  have big : 1*p ≤ d*p := Nat.mul_le_mul_right p hd
  have := hp.1
  exact ⟨coprime_product_conductor cop hf hg oneF oneG,by omega⟩

end KroneckerAntipodal1Plus1
