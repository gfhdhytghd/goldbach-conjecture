import Std
import Init.Grind.Ordered.Field

namespace WideArcPowerSaving1Plus1
open Lean.Grind Std
attribute [local instance] Semiring.natCast Ring.intCast

variable {K : Type} [Field K] [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]

/-- Integer lifts implement distance on R/Z. Both factors in the radius
are cleared, so the definition makes sense over any ordered field. -/
def OnArc (α : K) (a : Int) (q Q : Nat) : Prop :=
  ∃ z : Int,
    let offset := (Q : K) * ((q : K)*α - ((a + z*q : Int) : K))
    (-1 : K) ≤ offset ∧ offset ≤ 1

def Major (α : K) (P Q : Nat) : Prop :=
  ∃ a q : Nat, 0 < q ∧ q ≤ P ∧ a.gcd q = 1 ∧ OnArc α a q Q

private theorem separated_lifts {α : K} {a b : Int} {q s Q : Nat}
    (order : a*(s : Int) < b*(q : Int)) (space : q+s < Q)
    (ha : (Q : K)*((q : K)*α-(a : K)) ≤ 1)
    (hb : -1 ≤ (Q : K)*((s : K)*α-(b : K))) : False := by
  have natSpace := OrderedRing.natCast_lt_natCast_of_lt (R := K) _ _ space
  rw [Semiring.natCast_add] at natSpace
  have step : a*(s : Int)+1 ≤ b*(q : Int) := by omega
  have cast : ((a*(s : Int)+1 : Int) : K) ≤ ((b*(q : Int) : Int) : K) := by
    apply Classical.byContradiction
    intro bad
    have := OrderedRing.lt_of_intCast_lt_intCast (R := K) (b*q) (a*s+1) (by grind)
    omega
  simp only [Ring.intCast_add, Ring.intCast_mul, Ring.intCast_natCast, Ring.intCast_one] at cast
  have h₁ := OrderedRing.mul_le_mul_of_nonneg_right ha (OrderedRing.natCast_nonneg (R := K) (a := s))
  have h₂ := OrderedRing.mul_le_mul_of_nonneg_right hb (OrderedRing.natCast_nonneg (R := K) (a := q))
  have h₃ := OrderedRing.mul_le_mul_of_nonneg_right cast (OrderedRing.natCast_nonneg (R := K) (a := Q))
  grind

/-- Different centers modulo one cannot have intersecting closed arcs. -/
theorem farey_disjoint {α : K} {a b : Int} {q s P Q : Nat}
    (hq : q ≤ P) (hs : s ≤ P) (room : 2*P < Q)
    (distinct : ∀ z : Int, a*s ≠ b*q + z*q*s) :
    ¬ (OnArc α a q Q ∧ OnArc α b s Q) := by
  rintro ⟨⟨i,hl,hu⟩,⟨j,kl,ku⟩⟩
  have ne : (a+i*q)*(s : Int) ≠ (b+j*s)*(q : Int) := by
    intro eq
    apply distinct (j-i)
    grind
  by_cases lt : (a+i*q)*(s : Int) < (b+j*s)*(q : Int)
  · exact separated_lifts lt (by omega) hu kl
  · exact separated_lifts (show (b+j*s)*(q : Int) < (a+i*q)*(s : Int) by omega)
      (by omega) ku hl

private theorem reduced_ends {a b c d : Nat} (det : c*b = a*d+1) :
    a.gcd b = 1 ∧ c.gcd d = 1 := by
  have dividesOne (g : Nat) (h₁ : g ∣ c*b) (h₂ : g ∣ a*d) : g = 1 := by
    rw [det] at h₁
    exact Nat.dvd_one.mp ((Nat.dvd_add_iff_right h₂).mpr h₁)
  exact ⟨dividesOne _ (Nat.dvd_trans (Nat.gcd_dvd_right ..) (Nat.dvd_mul_left ..))
      (Nat.dvd_trans (Nat.gcd_dvd_left ..) (Nat.dvd_mul_right ..)),
    dividesOne _ (Nat.dvd_trans (Nat.gcd_dvd_left ..) (Nat.dvd_mul_right ..))
      (Nat.dvd_trans (Nat.gcd_dvd_right ..) (Nat.dvd_mul_left ..))⟩

private theorem bracket_hit {α : K} {Q a b c d : Nat}
    (hb : 0 < b) (hd : 0 < d) (bQ : b ≤ Q) (dQ : d ≤ Q)
    (lo : (a : K) ≤ (b : K)*α) (hi : (d : K)*α ≤ (c : K))
    (det : c*b = a*d+1) (stop : Q < b+d) : Major α Q Q := by
  have detK := congrArg (fun n : Nat => (n : K)) det
  simp only [Semiring.natCast_mul, Semiring.natCast_add, Semiring.natCast_one] at detK
  have space := OrderedRing.natCast_lt_natCast_of_lt (R := K) _ _ stop
  rw [Semiring.natCast_add] at space
  have bpos := OrderedRing.natCast_lt_natCast_of_lt (R := K) _ _ hb
  have dpos := OrderedRing.natCast_lt_natCast_of_lt (R := K) _ _ hd
  simp only [Semiring.natCast_zero] at bpos dpos
  have Qnon := OrderedRing.natCast_nonneg (R := K) (a := Q)
  have reduced := reduced_ends det
  by_cases left : (Q : K)*((b : K)*α-(a : K)) ≤ 1
  · refine ⟨a,b,hb,bQ,reduced.1,0,?_⟩
    simp only [Int.zero_mul, Int.add_zero, Ring.intCast_natCast]
    have := OrderedRing.mul_nonneg Qnon (show 0 ≤ (b : K)*α-(a : K) by grind)
    grind
  · refine ⟨c,d,hd,dQ,reduced.2,0,?_⟩
    simp only [Int.zero_mul, Int.add_zero, Ring.intCast_natCast]
    have pos := OrderedRing.mul_nonneg Qnon (show 0 ≤ (c : K)-(d : K)*α by grind)
    have paid := OrderedRing.mul_lt_mul_of_pos_right
      (show (1 : K) < (Q : K)*((b : K)*α-(a : K)) by grind) dpos
    have hdet := congrArg (fun k : K => k*(Q : K)) detK
    constructor
    · apply Classical.byContradiction
      intro neg
      have bad := OrderedRing.mul_lt_mul_of_pos_right
        (show (1 : K) < (Q : K)*((c : K)-(d : K)*α) by grind) bpos
      grind
    · grind

/-- Finite mediant search, starting at adjacent fractions. Each subdivision
increases the denominator sum and preserves the unit determinant. -/
private theorem bracket_search (α : K) (Q fuel : Nat) {a b c d : Nat}
    (hb : 0 < b) (hd : 0 < d) (bQ : b ≤ Q) (dQ : d ≤ Q)
    (lo : (a : K) ≤ (b : K)*α) (hi : (d : K)*α ≤ (c : K))
    (det : c*b = a*d+1) (budget : 2*Q ≤ b+d+fuel) : Major α Q Q := by
  by_cases stop : Q < b+d
  · exact bracket_hit hb hd bQ dQ lo hi det stop
  induction fuel generalizing a b c d with
  | zero => omega
  | succ f ih =>
    have next (a' b' c' d' : Nat) (bp : 0 < b') (dp : 0 < d') (bq : b' ≤ Q) (dq : d' ≤ Q)
        (l : (a' : K) ≤ (b' : K)*α) (r : (d' : K)*α ≤ (c' : K))
        (u : c'*b' = a'*d'+1) (inc : b+d < b'+d') : Major α Q Q := by
      by_cases done : Q < b'+d'
      · exact bracket_hit bp dp bq dq l r u done
      · exact ih bp dp bq dq l r u (by omega) done
    by_cases before : (((b+d : Nat) : K)*α) ≤ ((a+c : Nat) : K)
    · exact next a b (a+c) (b+d) hb (by omega) bQ (by omega) lo before (by grind) (by omega)
    · exact next (a+c) (b+d) c d (by omega) hd (by omega) dQ (by grind) hi (by grind) (by omega)

theorem finite_dirichlet {α : K} {Q : Nat} (pos : 0 < Q) (lo : 0 ≤ α) (hi : α ≤ 1) :
    Major α Q Q := by
  apply bracket_search α Q (2*Q) (a:=0) (b:=1) (c:=1) (d:=1) (by decide) (by decide)
    (by omega) (by omega) _ _ (by decide) (by omega)
  · simpa [Semiring.natCast_zero, Semiring.natCast_one, Semiring.one_mul] using lo
  · simpa [Semiring.natCast_one, Semiring.one_mul] using hi

theorem minor_dirichlet {α : K} {P Q : Nat} (pos : 0 < Q) (lo : 0 ≤ α) (hi : α ≤ 1)
    (minor : ¬ Major α P Q) :
    ∃ a q : Nat, P < q ∧ q ≤ Q ∧ a.gcd q = 1 ∧ OnArc α a q Q := by
  obtain ⟨a,q,hq,b,g,arc⟩ := finite_dirichlet pos lo hi
  refine ⟨a,q,?_,b,g,arc⟩
  by_cases h : q ≤ P
  · exact False.elim (minor ⟨a,q,hq,h,g,arc⟩)
  · omega

end WideArcPowerSaving1Plus1
