import Std
import Init.Grind.Ordered.Field

namespace Sub055AlmostAllShort1Plus1.Polytope

/-- Indices of the four cells in the order chamber. -/
structure Cell where
  i : Nat
  j : Nat
  k : Nat
  l : Nat
deriving DecidableEq, Repr

structure V where
  a : Rat
  b : Rat
  c : Rat
  d : Rat
deriving DecidableEq

structure P where
  a : Rat
  b : Rat
  c : Rat
  d : Rat
  e : Rat
deriving DecidableEq

def cells (mesh : Nat) : List Cell :=
  (List.range mesh).flatMap fun l =>
    (List.range (l+1)).flatMap fun k =>
      (List.range (k+1)).flatMap fun j =>
        (List.range (j+1)).map fun i => ⟨i,j,k,l⟩

def chamber (v : V) := 0 ≤ v.a ∧ v.a ≤ v.b ∧ v.b ≤ v.c ∧ v.c ≤ v.d ∧ v.d ≤ 10

def inBox (v : V) (c : Cell) :=
  (c.i:Rat) ≤ v.a ∧ v.a ≤ c.i+1 ∧ (c.j:Rat) ≤ v.b ∧ v.b ≤ c.j+1 ∧
  (c.k:Rat) ≤ v.c ∧ v.c ≤ c.k+1 ∧ (c.l:Rat) ≤ v.d ∧ v.d ≤ c.l+1

/-- Numerators of the ordered factor exponents in units of 1/6000. -/
def profile (v : V) : P :=
  ⟨1080+12*v.a, 1080+15*v.b-3*v.a, 1080+20*v.c-5*v.b-3*v.a,
   1080+30*v.d-10*v.c-5*v.b-3*v.a, 1680-30*v.d-10*v.c-5*v.b-3*v.a⟩

def admissible (p : P) :=
  1080 ≤ p.a ∧ p.a ≤ p.b ∧ p.b ≤ p.c ∧ p.c ≤ p.d ∧ p.d ≤ p.e ∧
  p.a+p.b+p.c+p.d+p.e=6000

def inverse (p : P) : V :=
  let a := (p.a-1080)/12
  let b := a+(p.b-p.a)/15
  let c := b+(p.c-p.b)/20
  ⟨a,b,c,c+(p.d-p.c)/30⟩

theorem profile_admissible {v : V} (h : chamber v) : admissible (profile v) := by
  simp [admissible,profile,chamber] at *
  grind

theorem recover {p : P} (h : admissible p) :
    chamber (inverse p) ∧ profile (inverse p) = p := by
  cases p
  simp [admissible,profile,inverse,chamber] at *
  grind

private def index : Nat → Rat → Nat
  | 0, _ => 0
  | k+1, x => if (k:Rat)+1 ≤ x then k+1 else index k x

private theorem index_bound (k : Nat) (x : Rat) : index k x ≤ k := by
  induction k with
  | zero => simp [index]
  | succ k ih => simp only [index]; split <;> omega

private theorem index_mono (k : Nat) {x y : Rat} (h : x ≤ y) :
    index k x ≤ index k y := by
  induction k with
  | zero => simp [index]
  | succ k ih =>
    simp only [index]
    have := index_bound k x
    split <;> split <;> grind

private theorem index_contains (k : Nat) {x : Rat} (lo : 0 ≤ x) (hi : x ≤ (k:Rat)+1) :
    (index k x:Rat) ≤ x ∧ x ≤ (index k x:Rat)+1 := by
  induction k with
  | zero => simpa [index] using And.intro lo hi
  | succ k ih =>
    simp only [index]
    split
    · grind
    · exact ih (by grind)

theorem cover {v : V} (h : chamber v) : ∃ c ∈ cells 10, inBox v c := by
  obtain ⟨ha,hab,hbc,hcd,hd⟩ := h
  let c : Cell := ⟨index 9 v.a,index 9 v.b,index 9 v.c,index 9 v.d⟩
  refine ⟨c,?_,?_⟩
  · refine List.mem_flatMap.mpr ⟨c.l,List.mem_range.mpr (by
      have := index_bound 9 v.d; dsimp [c]; omega),?_⟩
    refine List.mem_flatMap.mpr ⟨c.k,List.mem_range.mpr (by
      have := index_mono 9 hcd; dsimp [c]; omega),?_⟩
    refine List.mem_flatMap.mpr ⟨c.j,List.mem_range.mpr (by
      have := index_mono 9 hbc; dsimp [c]; omega),?_⟩
    exact List.mem_map.mpr ⟨c.i,List.mem_range.mpr (by
      have := index_mono 9 hab; dsimp [c]; omega),rfl⟩
  · have a := index_contains 9 ha (by grind)
    have b := index_contains 9 (x:=v.b) (by grind) (by grind)
    have c' := index_contains 9 (x:=v.c) (by grind) (by grind)
    have d := index_contains 9 (x:=v.d) (by grind) (by grind)
    exact ⟨a.1,a.2,b.1,b.2,c'.1,c'.2,d⟩

def low (b : Cell) : P :=
  let i : Rat := b.i
  let j : Rat := b.j
  let k : Rat := b.k
  let l : Rat := b.l
  ⟨1080+12*i, max 1080 (1080+15*j-3*(i+1)), max 1080 (1080+20*k-5*(j+1)-3*(i+1)),
   max 1080 (1080+30*l-10*(k+1)-5*(j+1)-3*(i+1)),
   max 1080 (1680-30*(l+1)-10*(k+1)-5*(j+1)-3*(i+1))⟩

def high (b : Cell) : P :=
  let i : Rat := b.i
  let j : Rat := b.j
  let k : Rat := b.k
  let l : Rat := b.l
  ⟨1080+12*(i+1), 1080+15*(j+1)-3*i, 1080+20*(k+1)-5*j-3*i,
    1080+30*(l+1)-10*k-5*j-3*i, 1680-30*l-10*k-5*j-3*i⟩

def below (p q : P) := p.a≤q.a ∧ p.b≤q.b ∧ p.c≤q.c ∧ p.d≤q.d ∧ p.e≤q.e

def product (p : P) := p.a*p.b*p.c*p.d*p.e

theorem bounds {v : V} {b : Cell} (h : chamber v) (member : inBox v b) :
    below (low b) (profile v) ∧ below (profile v) (high b) := by
  have := profile_admissible h
  simp [below,low,high,admissible,profile,inBox] at *
  grind

private theorem mul_both {a b c d : Rat} (ha : 0 ≤ a) (hc : 0 ≤ c)
    (hab : a ≤ b) (hcd : c ≤ d) : a*c ≤ b*d :=
  Rat.le_trans (Rat.mul_le_mul_of_nonneg_right hab hc)
    (Rat.mul_le_mul_of_nonneg_left hcd (Rat.le_trans ha hab))

theorem product_mono {p q : P} (h : below p q)
    (pos : 0 ≤ p.a ∧ 0 ≤ p.b ∧ 0 ≤ p.c ∧ 0 ≤ p.d ∧ 0 ≤ p.e) : product p ≤ product q := by
  obtain ⟨a,b,c,d,e⟩ := pos
  obtain ⟨ha,hb,hc,hd,he⟩ := h
  exact mul_both (Rat.mul_nonneg (Rat.mul_nonneg (Rat.mul_nonneg a b) c) d) e
    (mul_both (Rat.mul_nonneg (Rat.mul_nonneg a b) c) d
      (mul_both (Rat.mul_nonneg a b) c (mul_both a b ha hb) hc) hd) he

theorem denominator_bounds {v : V} {b : Cell} (h : chamber v) (member : inBox v b) :
    product (low b) ≤ product (profile v) ∧ product (profile v) ≤ product (high b) := by
  obtain ⟨lo,hi⟩ := bounds h member
  refine ⟨product_mono lo ?_, product_mono hi ?_⟩
  · simp [low]; grind
  · have := profile_admissible h
    simp [admissible] at *
    grind

def permutations (c : Cell) : Nat :=
  if c.i == c.l then 1 else if c.i == c.k || c.j == c.l then 4
  else if c.i == c.j && c.k == c.l then 6
  else if c.i == c.j || c.j == c.k || c.k == c.l then 12 else 24

def volume (c : Cell) : Rat := (permutations c : Rat)/288000000000
def ticks : Nat := 10^15
def scaledMass (c : Cell) (p : P) : Rat := (ticks:Rat)*volume c*6000^5/product p
def ceilingCharge (c : Cell) : Nat := (scaledMass c (low c)).ceil.toNat
def floorCharge (c : Cell) : Nat := (scaledMass c (high c)).floor.toNat

set_option maxRecDepth 10000
set_option maxHeartbeats 20000000

theorem ledger :
    (cells 10).length = 715 ∧ ((cells 10).map permutations).sum = 10000 ∧
    ((cells 10).map floorCharge).sum = 103616460381 ∧
    ((cells 10).map ceilingCharge).sum = 117406484452 := by decide +kernel

theorem certified_density :
    (1999/2000 : Rat) < 1-4*(((cells 10).map ceilingCharge).sum:Rat)/(ticks:Rat) := by
  rw [ledger.2.2.2]
  decide +kernel

end Sub055AlmostAllShort1Plus1.Polytope
