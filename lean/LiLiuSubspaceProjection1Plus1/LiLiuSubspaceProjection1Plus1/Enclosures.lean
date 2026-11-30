import LiLiuSubspaceProjection1Plus1.Natural
import LiLiuSubspaceProjection1Plus1.Quadrature

namespace Window.Quadrature

theorem ceil_encloses (a b : Nat) (hb : 0<b) :
    a≤ceilQ a b*b ∧ ceilQ a b*b<a+b := by
  have qr := Nat.mod_add_div (a+b-1) b
  have rem := Nat.mod_lt (a+b-1) hb
  simp only [ceilQ,Nat.mul_comm ((a+b-1)/b) b]
  omega

/-- The two subtractions are saturated on Nat, exactly as in diffBound.
The assertion includes cells where one signed endpoint is negative. -/
theorem signed_cell_square (aL aU mL mU : Nat) {a m : Rat}
    (incA : (aL:Rat)≤a ∧ a≤aU) (incM : (mL:Rat)≤m ∧ m≤mU) :
    (a-m)^2 ≤ (((max (aU-mL) (mU-aL):Nat):Rat))^2 := by
  let d := max (aU-mL) (mU-aL)
  have bd (x y : Nat) : (x:Rat)≤((x-y:Nat):Rat)+(y:Rat) := by
    exact_mod_cast (show x≤x-y+y by omega)
  have lp : (((aU-mL):Nat):Rat)≤(d:Rat) := by exact_mod_cast (show aU-mL≤d from Nat.le_max_left ..)
  have rp : (((mU-aL):Nat):Rat)≤(d:Rat) := by exact_mod_cast (show mU-aL≤d from Nat.le_max_right ..)
  have l := bd aU mL
  have r := bd mU aL
  have pos := Rat.mul_nonneg (show 0≤(d:Rat)-(a-m) by grind) (show 0≤(d:Rat)+(a-m) by grind)
  change _≤(d:Rat)^2
  grind

end Window.Quadrature

namespace Window.Sieve

private theorem rectangle_mass {X : Type} (xs : List X) (w f : X→Rat) {B : Rat}
    (nonneg : ∀ x∈xs, 0≤w x) (cap : totalOn xs w≤1) (fb : ∀ x∈xs, f x≤B) (bp : 0≤B) :
    totalOn xs (fun x => w x*f x)≤B := by
  have m := sum_le xs (f:=fun x => w x*f x) (g:=fun x => B*w x) (by
    intro x hx
    have := Rat.mul_le_mul_of_nonneg_left (fb x hx) (nonneg x hx)
    grind only)
  rw [sum_scale] at m
  have := Rat.mul_le_mul_of_nonneg_left cap bp
  grind only

/-- Arbitrary cell measures and signed kernels, including the measures
obtained by exactly integrating w/(9/8) on each physical bin. -/
theorem natural_step_operator (N : Nat) (even : 2∣N) (nn : 1<N)
    {X Z : Type} (xs : List X) (ys : List Z)
    (p : X→Rat) (q f : Z→Rat) (K : X→Z→Rat)
    (px : ∀ x∈xs, 0≤p x) (qy : ∀ y∈ys, 0≤q y)
    (pc : totalOn xs p≤1) (qc : totalOn ys q≤1)
    (entry : ∀ x∈xs, ∀ y∈ys, (K x y).abs≤operatorMajor N even) :
    let H := totalOn xs (fun x => p x*totalOn ys (fun y => q y*(K x y)^2))
    totalOn xs (fun x => p x*(totalOn ys (fun y => q y*K x y*f y))^2)
        ≤ H*totalOn ys (fun y => q y*(f y)^2) ∧ H≤761^2 := by
  refine ⟨finite_op_le_hs_sq xs ys p q f K px qy,?_⟩
  have bp := square_nonneg 761
  apply rectangle_mass xs p _ px pc _ bp
  intro x hx
  apply rectangle_mass ys q _ qy qc _ bp
  intro y hy
  have cap := Rat.le_trans (entry x hx y hy) (all_even_natural N even nn)
  obtain ⟨l,r⟩ := (abs_le_iff _ _).mp cap
  have := Rat.mul_nonneg (show 0≤761-K x y by grind) (show 0≤761+K x y by grind)
  grind

end Window.Sieve

namespace Window

theorem trial_recognizes_prime {p : Nat} (hp : Nat.Prime p) : trialPrime p=true := by
  have two := hp.1
  simp only [trialPrime,two,decide_true,Bool.true_and,List.all_eq_true]
  intro d hd
  have le := List.mem_range.mp hd
  by_cases sm : d<2
  · simp [sm]
  · have nd : p%d≠0 := by
      intro h
      rcases hp.2 d (Nat.dvd_of_mod_eq_zero h) with eq | eq
      · omega
      · have : p.sqrt < p := by
          have sq := Nat.sqrt_le p
          change p.sqrt*p.sqrt≤p at sq
          apply Classical.byContradiction; intro h
          have low := Nat.mul_le_mul (show p≤p.sqrt by omega) (show 2≤p.sqrt by omega)
          omega
        omega
    simp [sm,nd]

theorem trial_prime_iff (p : Nat) : trialPrime p=true ↔ Nat.Prime p :=
  ⟨prime_of_trial,trial_recognizes_prime⟩

end Window
