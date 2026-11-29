import SiegelZeroGoldbach1Plus1.SignedSeries

namespace SiegelZeroGoldbach1Plus1
open Std Lean.Grind
attribute [local instance] Semiring.natCast

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

/-- Ramanujan sum divided by the number of admissible local residues.
    The first input is used at odd prime divisors of the conductor. -/
def oddLocal (R : Type) [Field R] (p n : Nat) : R :=
  (if p ∣ n then ((p-1 : Nat) : R) else -1) /
    ((if p ∣ n then p-1 else p-2 : Nat) : R)

/-- The sum over units modulo 2^a is the full sum minus the sum over even residues. -/
def twoLocal (R : Type) [Field R] (t : TwoPart) (n : Nat) : R :=
  match t with
  | .one => 1
  | .four => ((if 4 ∣ n then 4 else 0) - (if 2 ∣ n then 2 else 0)) / 2
  | .eight => ((if 8 ∣ n then 8 else 0) - (if 4 ∣ n then 4 else 0)) / 4

def Parity.value {R : Type} [Field R] : Parity → R
  | .even => 1 | .odd => -1

def ramanujanProduct (R : Type) [Field R] (c : Conductor) (parity : Parity) (n : Nat) : R :=
  parity.value * twoLocal R c.two n * (if c.hasThree then oddLocal R 3 n else 1) *
    (c.largePrimes.map (fun p => oddLocal R p n)).prod

private theorem two_eval (t : TwoPart) (n : Nat) (he : n % 2 = 0) :
    twoLocal R t n = (twoPhase t n).value := by
  cases t <;> simp only [twoLocal, twoPhase, Nat.dvd_iff_mod_eq_zero, he] <;>
    (repeat' split) <;> simp [Phase.value] <;> first | omega | grind

private theorem odd_eval (p n : Nat) (hp : 3 ≤ p) :
    oddLocal R p n = if p ∣ n then 1 else -1 / ((p-2 : Nat) : R) := by
  by_cases h : p ∣ n
  · simp only [oddLocal, h, ↓reduceIte]
    have pos := OrderedRing.natCast_lt_natCast_of_lt (R := R) 0 (p-1) (by omega)
    have nz : ((p-1 : Nat) : R) ≠ 0 := by grind
    rw [Field.div_eq_mul_inv, Field.mul_inv_cancel nz]
  · simp [oddLocal, h]

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
private theorem flip_value (s : Phase) : (s.flip.value : R) = -s.value := by
  cases s <;> simp only [Phase.flip, Phase.value] <;> grind

private def byLength (s : Phase) (k : Nat) := if k%2 = 0 then s else s.flip

private theorem next_flip (s : Phase) (k : Nat) : byLength s (k+1) = byLength s.flip k := by
  cases s <;> unfold byLength <;> (repeat' split) <;> first | rfl | omega

private theorem small_eval (c : Conductor) (parity : Parity) (n : Nat) (he : n%2 = 0) :
    parity.value * twoLocal R c.two n * (if c.hasThree then oddLocal R 3 n else 1) =
      (smallPhase c parity n).value := by
  rw [two_eval _ _ he, odd_eval _ _ (by decide)]
  cases parity <;> cases h : c.hasThree <;> by_cases d : 3 ∣ n <;>
    simp [h, d, smallPhase, Parity.value, flip_value] <;> grind

private theorem odd_cross (ps : List Nat) (n : Nat) (s : Phase) (hp : ∀ p ∈ ps, 5 ≤ p) :
    let ms := ps.filter fun p => decide (¬p ∣ n)
    (s.value : R) * (ps.map (fun p => oddLocal R p n)).prod * ((ms.map (· - 2)).prod : Nat) =
      (byLength s ms.length).value := by
  induction ps generalizing s with
  | nil => simp [byLength]; grind
  | cons p rest ih =>
    have big := hp p (by simp)
    have tail : ∀ q ∈ rest, 5 ≤ q := fun q hq => hp q (by simp [hq] : q ∈ p :: rest)
    have eval := odd_eval (R := R) p n (by omega)
    by_cases hd : p ∣ n
    · simpa [hd, eval, Semiring.one_mul] using ih s tail
    · let d : R := ((p-2 : Nat) : R)
      have dp := OrderedRing.natCast_lt_natCast_of_lt (R := R) 0 (p-2) (by omega)
      have cancel : (-1/d)*d = -(1:R) := Field.div_mul_cancel (by dsimp [d]; grind)
      have next := ih s.flip tail
      simp only [List.map_cons, List.prod_cons, List.filter_cons, hd, not_false_eq_true,
        decide_true, ↓reduceIte, List.length_cons, next_flip, Semiring.natCast_mul, eval] at ⊢
      rw [flip_value] at next
      calc
        _ = ((-1/d)*d) * s.value * (rest.map (fun q => oddLocal R q n)).prod *
            (((rest.filter (fun q => decide (¬q ∣ n))).map (· - 2)).prod : Nat) := by dsimp [d]; grind only
        _ = _ := by rw [cancel]; grind only

/-- The classification concerns the signed product of the normalized Ramanujan
    factors, including the global Gauss-square sign. -/
theorem ramanujan_product_eq_ratio (c : Conductor) (parity : Parity) (n : Nat)
    (he : n%2 = 0) : ramanujanProduct R c parity n = signedRatio R c parity n := by
  have pos := (denominator_bounds c n).1
  have cast := OrderedRing.natCast_lt_natCast_of_lt (R := R) 0 (denominator c n) (by omega)
  have dp : (0:R) < (denominator c n : R) := by grind
  have raw : ramanujanProduct R c parity n * (denominator c n : R) = (numerator c parity n).value := by
    unfold ramanujanProduct
    rw [small_eval c parity n he]
    exact odd_cross c.largePrimes n (smallPhase c parity n) c.large
  have norm : signedRatio R c parity n * (denominator c n : R) = (numerator c parity n).value :=
    Field.div_mul_cancel (Preorder.ne_of_gt dp)
  have same := raw.trans norm.symm
  exact Std.le_antisymm
    ((Field.IsOrdered.mul_le_mul_iff_of_pos_right dp).mp (Std.le_of_eq same))
    ((Field.IsOrdered.mul_le_mul_iff_of_pos_right dp).mp (Std.le_of_eq same.symm))

end SiegelZeroGoldbach1Plus1
