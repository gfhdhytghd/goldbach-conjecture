import Std

namespace KroneckerAntipodal1Plus1

/-- Integer unit criterion, including negative representatives and even units for odd D. -/
def UnitAt (D : Nat) (x : Int) : Prop := Int.gcd x D = 1

def SignValue (v : Int) : Prop := v = -1 ∨ v = 0 ∨ v = 1

instance (v : Int) : Decidable (SignValue v) := inferInstanceAs (Decidable (_ ∨ _ ∨ _))
instance (D : Nat) (x : Int) : Decidable (UnitAt D x) := inferInstanceAs (Decidable (_ = _))

/-- Real odd Dirichlet character with its exact zero set; the modulus may be imprimitive. -/
structure OddQuadratic (D : Nat) (g : Int → Int) : Prop where
  congruent : ∀ x y : Int, x % D = y % D → g x = g y
  mul : ∀ x y, g (x*y) = g x * g y
  one : g 1 = 1
  range : ∀ x, SignValue (g x)
  support : ∀ x, g x ≠ 0 ↔ UnitAt D x
  odd : g (-1) = -1

theorem OddQuadratic.reflect {D g} (h : OddQuadratic D g) (x : Int) :
    g (2*(D : Int)-x) = -g x := by
  calc
    _ = g (-1*x) := h.congruent _ _ (by
      rw [show 2*(D : Int)-x = -1*x+2*D by grind, Int.add_mul_emod_self_right])
    _ = _ := by rw [h.mul, h.odd]; grind

private theorem extend_reflection {D : Nat} {g : Int → Int}
    (hs : ∀ x, g x ≠ 0 ↔ UnitAt D x)
    (ha : ∀ x, UnitAt D x → g (2*(D : Int)-x) = -g x) (x : Int) :
    g (2*(D : Int)-x) = -g x := by
  by_cases u : UnitAt D x
  · exact ha x u
  · have v : ¬UnitAt D (2*(D : Int)-x) := by
      simpa [UnitAt, show 2*(D : Int)-x = -x+2*D by omega] using u
    have hx : g x = 0 := Classical.byContradiction (fun h => u ((hs x).mp h))
    have hy : g (2*(D : Int)-x) = 0 := Classical.byContradiction (fun h => v ((hs _).mp h))
    omega

/-- Period D follows from the two reflections at 2D and D. Periodicity is not an input. -/
theorem period_of_antipodal {D : Nat} {g : Int → Int}
    (mul : ∀ x y, g (x*y) = g x * g y) (two : g 2 ≠ 0)
    (anti : ∀ x, g (2*(D : Int)-x) = -g x) (x : Int) :
    g (x+D) = g x := by
  have h := anti (2*x)
  rw [show 2*(D : Int)-2*x = 2*(D-x) by grind, mul, mul] at h
  have half : g ((D : Int)-x) = -g x := by
    apply Int.eq_of_mul_eq_mul_left two
    grind
  have full := anti ((D : Int)-x)
  rw [show 2*(D : Int)-(D-x) = x+D by omega, half] at full
  omega

private theorem period_congr {D : Nat} {g : Int → Int} (period : ∀ x, g (x+D) = g x)
    {x y : Int} (eq : x % D = y % D) : g x = g y := by
  have pos (z : Int) (k : Nat) : g (z+(k : Int)*D) = g z := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [show z+((k+1 : Nat) : Int)*D = (z+(k : Int)*D)+D by grind,
          period, ih]
  have shift (z k : Int) : g (z+k*D) = g z := by
    cases k with
    | ofNat n => exact pos z n
    | negSucc n =>
      have h := pos (z+Int.negSucc n*D) (n+1)
      rw [show (z+Int.negSucc n*D)+((n+1 : Nat) : Int)*D = z by
        rw [Int.negSucc_eq, Int.natCast_add]; grind] at h
      exact h.symm
  calc
    g x = g (x % D) := by simpa only [Int.emod_add_ediv_mul] using shift (x % D) (x / D)
    _ = g (y % D) := congrArg g eq
    _ = g y := by simpa only [Int.emod_add_ediv_mul] using (shift (y % D) (y / D)).symm

theorem multiplicative_antipodal_rigidity {D : Nat} {g : Int → Int} (hD : D % 2 = 1)
    (mul : ∀ x y, g (x*y) = g x * g y) (sign : ∀ x, SignValue (g x))
    (supp : ∀ x, g x ≠ 0 ↔ UnitAt D x)
    (anti : ∀ x, UnitAt D x → g (2*(D : Int)-x) = -g x) :
    OddQuadratic D g := by
  have htwo : UnitAt D 2 := by
    change Nat.gcd 2 D = 1
    rw [Nat.gcd_rec, hD]; decide
  have full := extend_reflection supp anti
  have per := period_of_antipodal mul ((supp 2).mpr htwo) full
  have congr := fun x y => @period_congr D g per x y
  have hn : g 1 ≠ 0 := (supp 1).mpr (by simp [UnitAt])
  have one : g 1 = 1 := by
    have h := mul 1 1
    simp only [Int.one_mul] at h
    rcases sign 1 with h' | h' | h' <;> grind
  refine ⟨congr, mul, one, sign, supp, ?_⟩
  have h := full 1
  have hc := congr (2*(D : Int)-1) (-1) (by
    rw [show 2*(D : Int)-1 = -1+2*D by omega, Int.add_mul_emod_self_right])
  omega

theorem square_minus_one_excludes_odd {D : Nat} {g : Int → Int} (u : Int)
    (sq : (u*u) % D = (-1 : Int) % D) : ¬OddQuadratic D g := by
  intro h
  have bad := h.congruent _ _ sq
  rw [h.mul, h.odd] at bad
  rcases h.range u with v | v | v <;> grind

/-- Finite residue model for a positive modulus, using canonical representatives. -/
abbrev ZMod (D : Nat) := Fin D

def residue (D : Nat) [NeZero D] (x : Int) : ZMod D :=
  ⟨(x % D).toNat, by
    have hn : (0 : Int) < D := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne D)
    have := Int.emod_lt_of_pos x hn
    omega⟩

private theorem residue_val (D : Nat) [NeZero D] (x : Int) :
    ((residue D x).val : Int) = x % D := by
  exact Int.toNat_of_nonneg (Int.emod_nonneg _ (by exact_mod_cast NeZero.ne D))

/-- Finite table laws can be checked by kernel reduction. -/
structure TableLaws (D : Nat) [NeZero D] (c : ZMod D → Int) : Prop where
  mul : ∀ x y, c (residue D ((x.val : Int)*y.val)) = c x*c y
  one : c (residue D 1) = 1
  range : ∀ x, SignValue (c x)
  support : ∀ x, c x ≠ 0 ↔ UnitAt D x.val
  odd : c (residue D (-1)) = -1

theorem table_character {D : Nat} [NeZero D] {c : ZMod D → Int} (h : TableLaws D c) :
    OddQuadratic D (fun n => c (residue D n)) := by
  refine ⟨fun x y e => congrArg c (Fin.ext (congrArg Int.toNat e)), ?_, h.one,
    fun x => h.range _, ?_, h.odd⟩
  · intro x y
    have he : residue D (x*y) =
        residue D (((residue D x).val : Int)*(residue D y).val) := by
      apply Fin.ext
      change (x*y % D).toNat = _
      rw [residue_val, residue_val, Int.mul_emod]
      rfl
    rw [he, h.mul]
  · intro x
    rw [h.support, UnitAt, residue_val, UnitAt]
    have e := Int.gcd_add_mul_right_left (D : Int) (x % D) (x / D)
    simpa only [Int.emod_add_ediv_mul] using (congrArg (· = 1) e).symm |> Iff.of_eq

/-- Euler's finite quadratic-residue test at an odd prime. -/
def legendreValue (p n : Nat) : Int :=
  if n % p = 0 then 0 else if n^((p-1)/2) % p = 1 then 1 else -1

def legendre7 (x : ZMod 7) : Int := legendreValue 7 x.val

def jacobi15 (x : ZMod 15) : Int := legendreValue 3 x.val * legendreValue 5 x.val

theorem legendre7_laws : TableLaws 7 legendre7 := by
  constructor <;> decide +kernel

theorem jacobi15_laws : TableLaws 15 jacobi15 := by
  constructor <;> decide +kernel

theorem no_odd_five (g : Int → Int) : ¬OddQuadratic 5 g :=
  square_minus_one_excludes_odd 2 (by decide)

/-- Dropping even units gives a normalized, multiplicative counterexample to
    the converse with mere containment of support. -/
def oddOnly7 (x : ZMod 14) : Int :=
  if x.val % 2 = 0 then 0 else legendreValue 7 x.val

theorem weak_support_counterexample :
    ∃ g : Int → Int, g 1 = 1 ∧ (∀ x y, g (x*y) = g x*g y) ∧
      (∀ x, SignValue (g x)) ∧ (∀ x, g x ≠ 0 → UnitAt 7 x) ∧
      (∀ x, g (14-x) = -g x) ∧ ¬OddQuadratic 7 g := by
  have table : TableLaws 14 oddOnly7 := by constructor <;> decide +kernel
  let g := fun x => oddOnly7 (residue 14 x)
  have h : OddQuadratic 14 g := table_character table
  refine ⟨g, h.one, h.mul, h.range, ?_, ?_, ?_⟩
  · intro x hx
    have hu : x.natAbs.Coprime 14 := (h.support x).mp hx
    exact Nat.Coprime.coprime_dvd_right (by decide : 7 ∣ 14) hu
  · intro x
    calc
      _ = g (28-x) := h.congruent _ _ (by omega)
      _ = _ := h.reflect x
  · intro full
    have bad := full.congruent 2 9 (by decide)
    have h2 : g 2 = 0 := by decide
    have h9 : g 9 = 1 := by decide
    omega

end KroneckerAntipodal1Plus1
