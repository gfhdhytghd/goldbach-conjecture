import Std

namespace ShortGap1Plus1RH

/-- Standard divisor definition, with 1 excluded. -/
def IsPrime (p : Nat) : Prop := 2 ≤ p ∧ ∀ d, d ∣ p → d = 1 ∨ d = p

def primeTest (p : Nat) : Bool :=
  decide (2 ≤ p) && (List.range (p-2)).all (fun j => decide (¬ j+2 ∣ p))

theorem primeTest_iff (p : Nat) : primeTest p = true ↔ IsPrime p := by
  simp only [primeTest, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range, IsPrime]
  constructor
  · rintro ⟨hp, h⟩
    refine ⟨hp, fun d hd => ?_⟩
    have upper := Nat.le_of_dvd (by omega : 0 < p) hd
    have nonzero : d ≠ 0 := by rintro rfl; simp_all
    by_cases h₁ : d = 1
    · exact Or.inl h₁
    · right
      apply Classical.byContradiction
      intro hn
      have hdiv := h (d-2) (by omega)
      rw [show d-2+2=d by omega] at hdiv
      exact hdiv hd
  · rintro ⟨hp, hd⟩
    refine ⟨hp, fun j hj h => ?_⟩
    have := hd (j+2) h
    omega

instance (p : Nat) : Decidable (IsPrime p) :=
  decidable_of_iff (primeTest p = true) (primeTest_iff p)

def Goldbach (g : Nat) : Prop :=
  2 ∣ g ∧ ∃ p q : Nat, IsPrime p ∧ IsPrime q ∧ g = p + q

def VerifiedThrough (limit : Nat) : Prop :=
  ∀ g, 4 ≤ g → g ≤ limit → 2 ∣ g → Goldbach g

def limit : Nat := 4 * 10^18
def analyticStart : Nat := 2^60
def width (n : Nat) : Nat := 2 * n.log2 ^ 2

theorem goldbach_at_least_four {g : Nat} (hg : Goldbach g) : 4 ≤ g := by
  obtain ⟨_, p, q, hp, hq, rfl⟩ := hg
  have := hp.1
  have := hq.1
  omega

theorem two_prime : IsPrime 2 := by
  refine ⟨by decide, fun d hd => ?_⟩
  have := Nat.le_of_dvd (by decide : 0 < 2) hd
  have hn : d ≠ 0 := by rintro rfl; simp at hd
  omega

theorem four_goldbach : Goldbach 4 := ⟨by decide, 2, 2, two_prime, two_prime, rfl⟩

theorem endpoint_requires_two {h : Rat}
    (hit : ∃ g, Goldbach g ∧ (2 : Rat) < g ∧ (g : Rat) ≤ 2 + h) : 2 ≤ h := by
  obtain ⟨g, hg, _, hub⟩ := hit
  have h4 : (4 : Rat) ≤ g := Rat.natCast_le_natCast.mpr (goldbach_at_least_four hg)
  grind

def OddHit (y h : Rat) : Prop :=
  ∃ p : Nat, IsPrime p ∧ p % 2 = 1 ∧ y < (p : Rat) ∧ (p : Rat) ≤ y + h

theorem add_hits {x y h₁ h₂ : Rat} (left : OddHit y h₁) (right : OddHit (x-y) h₂) :
    ∃ g, Goldbach g ∧ x < (g : Rat) ∧ (g : Rat) ≤ x + (h₁ + h₂) := by
  obtain ⟨p, hp, hpo, hpl, hpu⟩ := left
  obtain ⟨q, hq, hqo, hql, hqu⟩ := right
  refine ⟨p+q, ⟨by omega, p, q, hp, hq, rfl⟩, ?_, ?_⟩ <;>
    rw [Rat.natCast_add] <;> grind

theorem width_two {n : Nat} (hn : 2 ≤ n) : 2 ≤ width n := by
  have hk := (Nat.le_log2 (k := 1) (by omega : n ≠ 0)).2 hn
  exact Nat.mul_le_mul_left 2 (Nat.one_le_pow _ _ (by omega))

/-- Includes the first even integer strictly to the right of an even n. -/
theorem small_bridge {n : Nat} (hn : 2 ≤ n) (hlim : n + 2 ≤ limit)
    (verified : VerifiedThrough limit) :
    ∃ g, Goldbach g ∧ n < g ∧ g ≤ n + 2 := by
  let g := 2 * (n/2 + 1)
  have h : 4 ≤ g ∧ n < g ∧ g ≤ n+2 := by dsimp [g]; omega
  exact ⟨g, verified g h.1 (Nat.le_trans h.2.2 hlim) ⟨_, rfl⟩, h.2⟩

/-- Rational upper cuts of nonnegative reals with their integer floor.
    The fields are satisfied by U(q) := x < q and floor := ⌊x⌋. -/
structure RealPoint where
  upper : Rat → Prop
  floor : Nat
  upper_nat : ∀ n : Nat, upper n ↔ floor < n
  upward : ∀ {a b}, upper a → a ≤ b → upper b
  rounded : ∀ {b}, upper b → ∃ a, upper a ∧ a < b

/-- The weak comparison x ≤ r expressed using strict upper cuts. -/
def RealPoint.atMost (x : RealPoint) (r : Rat) : Prop :=
  ∀ s : Rat, r < s → x.upper s

/-- For den > 0 and x ≥ 2 this is g ≤ x + (num/den) log₂(x)².
    Use every rational u/v ≥ x and p/b ≥ log₂(u/v), including equality.
    Upper bounds arbitrarily close to both real quantities exist by density. -/
def WithinScaledWidth (x : RealPoint) (g num den : Nat) : Prop :=
  ∀ u v p b : Nat, 0 < v → 0 < b → x.atMost ((u : Rat)/v) →
    u^b ≤ 2^p * v^b → den*g*v*b^2 ≤ den*u*b^2 + num*p^2*v

abbrev WithinSharpWidth (x : RealPoint) (g : Nat) := WithinScaledWidth x g 2 1

theorem floor_transfer {x : RealPoint} {g : Nat} (hfloor : 2 ≤ x.floor)
    (hlo : x.floor < g) (hhi : g ≤ x.floor + width x.floor) :
    x.upper g ∧ WithinSharpWidth x g := by
  refine ⟨(x.upper_nat g).2 hlo, ?_⟩
  intro u v p b hv _ hupper hpow
  have hvq : (0 : Rat) < v := Rat.natCast_lt_natCast.mpr hv
  have huf : (x.floor : Rat) ≤ (u : Rat)/v := Rat.not_lt.mp (fun lt =>
    Nat.lt_irrefl _ ((x.upper_nat _).1 (hupper x.floor lt)))
  have hru := Rat.mul_le_mul_of_nonneg_right huf (Rat.le_of_lt hvq)
  rw [Rat.div_mul_cancel (Rat.ne_of_gt hvq), ← Rat.natCast_mul] at hru
  have hnu := Rat.natCast_le_natCast.mp hru
  have hdy := Nat.log2_self_le (by omega : x.floor ≠ 0)
  have prod := Nat.le_trans (Nat.mul_le_mul_right v hdy) hnu
  have hp := Nat.le_trans (Nat.pow_le_pow_left prod b) hpow
  rw [Nat.mul_pow, ← Nat.pow_mul] at hp
  have hexp : x.floor.log2*b ≤ p :=
    (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).1
      (Nat.le_of_mul_le_mul_right hp (Nat.pow_pos hv))
  have hs := Nat.pow_le_pow_left hexp 2
  rw [Nat.mul_pow] at hs
  have h₁ := Nat.mul_le_mul_right (v*b^2) hhi
  have h₂ := Nat.mul_le_mul_right (b^2) hnu
  have h₃ := Nat.mul_le_mul_left (2*v) hs
  unfold width at h₁
  grind

def integerPoint (n : Nat) : RealPoint where
  upper s := (n : Rat) < s
  floor := n
  upper_nat _ := Rat.natCast_lt_natCast
  upward := by intros; grind
  rounded := by
    intro b hb
    exact ⟨((n : Rat)+b)/2, by grind, by grind⟩

theorem scaled_necessary {num den : Nat}
    (global : ∀ x : RealPoint, 2 ≤ x.floor →
      ∃ g, Goldbach g ∧ x.upper g ∧ WithinScaledWidth x g num den) :
    2*den ≤ num := by
  obtain ⟨g, hg, _, hub⟩ := global (integerPoint 2) (by decide)
  have ha : (integerPoint 2).atMost ((2 : Rat)/1) := by
    intro s hs; change (2 : Rat) < s; grind
  have h := hub 2 1 1 1 (by decide) (by decide) ha (by decide)
  have hl := Nat.mul_le_mul_left den (goldbach_at_least_four hg)
  grind

theorem scaled_monotone {x : RealPoint} {g num den : Nat}
    (h : WithinSharpWidth x g) (hc : 2*den ≤ num) : WithinScaledWidth x g num den := by
  intro u v p b hv hb hup hpow
  have h₁ := Nat.mul_le_mul_left den (h u v p b hv hb hup hpow)
  have h₂ := Nat.mul_le_mul_right (p^2*v) hc
  grind

end ShortGap1Plus1RH
