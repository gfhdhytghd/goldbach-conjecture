import MontgomeryVaughan1Plus1.SmallConductors

namespace MontgomeryVaughan1Plus1
open Std Lean.Grind

private def units (r : Nat) := (List.range' 1 r).filter (fun n => n.gcd r == 1)

/-- A bit for each unit in increasing order (true denotes -1). -/
private def primitiveMask (r code : Nat) : Bool := Id.run do
  let us := units r
  let neg := fun a : Nat => code.testBit (us.idxOf (a % r))
  let hom := us.all fun a => us.all fun b => neg (a*b) == xor (neg a) (neg b)
  let induced := (List.range' 1 (r-1)).any fun d =>
    r % d == 0 && us.all (fun a => us.all (fun b => a % d != b % d || neg a == neg b))
  return hom && !induced

def primitiveMasks (r : Nat) := (List.range (2^(units r).length)).filter (primitiveMask r)

def SmallD.mask : SmallD → Nat
  | .neg3 | .neg4 => 2 | .pos8 | .pos12 => 6 | .neg8 => 12 | .pos24 => 60 | .neg24 => 240

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem primitive24 :
    ([2,3,4,6,8,12,24] : List Nat).map primitiveMasks =
      [[], [2], [2], [], [6,12], [6], [60,240]] := by decide +kernel

/-- The full period with nonunits set to zero. -/
def wordFor (r mask : Nat) : List Int :=
  let us := units r
  (List.range' 1 r).map fun a =>
    if a.gcd r != 1 then 0 else if mask.testBit (us.idxOf a) then -1 else 1

def characterWord (d : SmallD) := wordFor d.modulus d.mask

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

def evaluateWord (w : Nat → R) (a : Nat) : List Int → R
  | [] => 0
  | h :: tail => (if h = 1 then w a else if h = -1 then -w a else 0) + evaluateWord w (a+1) tail

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem characterWord_period (d : SmallD) (w : Nat → R) (a : Nat) :
    evaluateWord w a (characterWord d) = period d w a := by
  cases d <;> simp only [period] <;> (conv => lhs; arg 3; cbv) <;>
    simp [evaluateWord, Nat.add_assoc] <;> grind


private theorem pow_inside {z : R} (lo : 0 < z) (hi : z < 1) (k : Nat) :
    0 < z^(k+1) ∧ z^(k+1) < 1 := by
  induction k with
  | zero => simpa [Semiring.pow_one] using And.intro lo hi
  | succ k ih =>
    have h := OrderedRing.mul_lt_mul_of_pos_right ih.2 lo
    rw [Semiring.pow_succ z (k+1)]
    exact ⟨OrderedRing.mul_pos ih.1 lo, Std.lt_trans (by simpa [Semiring.one_mul] using h) hi⟩

/-- Mellin-period polynomial evaluated on the whole open unit interval. -/
theorem positive_character_polynomial (d : SmallD) {z : R} (lo : 0 < z) (hi : z < 1) :
    0 < evaluateWord (fun n => z^(n-1)) 1 (characterWord d) := by
  rw [characterWord_period]
  have minus (k : Nat) : 0 < 1-z^(k+1) := by have := (pow_inside lo hi k).2; grind
  have plus (k : Nat) : 0 < 1+z^(k+1) := by have := (pow_inside lo hi k).1; grind
  cases d with
  | neg3 => have := minus 0; grind [period]
  | neg4 => have := minus 1; grind [period]
  | pos8 => have := OrderedRing.mul_pos (minus 1) (minus 3); grind [period]
  | neg8 => have := OrderedRing.mul_pos (plus 1) (minus 3); grind [period]
  | pos12 => have := OrderedRing.mul_pos (minus 3) (minus 5); grind [period]
  | pos24 => have := OrderedRing.mul_pos (OrderedRing.mul_pos (plus 3) (minus 5)) (minus 11); grind [period]
  | neg24 => have := OrderedRing.mul_pos (OrderedRing.mul_pos (plus 3) (plus 5)) (minus 11); grind [period]

private theorem mask_classified {r code : Nat} (hr : 1 < r) (divides : r ∣ 24)
    (primitive : code ∈ primitiveMasks r) : ∃ d : SmallD, d.modulus = r ∧ d.mask = code := by
  let moduli : List Nat := [2,3,4,6,8,12,24]
  have listEq : (List.range' 2 23).filter (fun a => decide (a ∣ 24)) = moduli := by decide
  have bound := Nat.le_of_dvd (by decide : 0 < 24) divides
  have rm : r ∈ moduli := listEq ▸ List.mem_filter.mpr
    ⟨List.mem_range'_1.mpr ⟨by omega, by omega⟩, decide_eq_true divides⟩
  have all := primitive24
  simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at all
  obtain ⟨a,b,c,d,e,f,g⟩ := all
  change r ∈ ([2,3,4,6,8,12,24] : List Nat) at rm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at rm
  rcases rm with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals simp_all only [List.mem_cons,List.not_mem_nil,or_false]
  all_goals first
    | exact ⟨.neg3, rfl, rfl⟩
    | exact ⟨.neg4, rfl, rfl⟩
    | exact ⟨.pos12, rfl, rfl⟩
    | rcases primitive with rfl | rfl
      first | exact ⟨.pos8, rfl, rfl⟩ | exact ⟨.pos24, rfl, rfl⟩
      first | exact ⟨.neg8, rfl, rfl⟩ | exact ⟨.neg24, rfl, rfl⟩

def characterPartial (r code : Nat) (w : Nat → R) : Nat → R
  | 0 => 0
  | k+1 => characterPartial r code w k + evaluateWord w (1+k*r) (wordFor r code)

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
private theorem partial_eq (d : SmallD) (w : Nat → R) (k : Nat) :
    characterPartial d.modulus d.mask w k = partialPeriods d w k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [characterPartial, partialPeriods, ih]
    exact congrArg (_ + ·) (characterWord_period d w _)

/-- Every primitive real character of nontrivial conductor dividing 24, in the bit encoding. -/
theorem no_real_zero_divisor24 {r code : Nat} (hr : 1 < r) (divides : r ∣ 24)
    (primitive : code ∈ primitiveMasks r) {w : Nat → R} (hw : PowerWeightWindow w) (L : R)
    (limit : ∀ e : R, 0 < e → ∃ K : Nat, ∀ k ≥ K, characterPartial r code w k < L+e) :
    1/16 ≤ L := by
  obtain ⟨d,rfl,rfl⟩ := mask_classified hr divides primitive
  apply smallConductor_L_positive hw d
  simpa only [partial_eq] using limit

end MontgomeryVaughan1Plus1
