import Std

namespace AN3

/-- Two slots per parent. A zero slot is padding for an unsplit role. -/
structure Refinement where
  a₁ : Rat
  a₂ : Rat
  b₁ : Rat
  b₂ : Rat
  c₁ : Rat
  c₂ : Rat

def Refinement.refines (w : Refinement) (a b c : Rat) : Prop :=
  w.a₁ + w.a₂ = a ∧ w.b₁ + w.b₂ = b ∧ w.c₁ + w.c₂ = c ∧
  0 ≤ w.a₁ ∧ 0 ≤ w.a₂ ∧ 0 ≤ w.b₁ ∧ 0 ≤ w.b₂ ∧ 0 ≤ w.c₁ ∧ 0 ≤ w.c₂

def pick (flag : Bool) (x : Rat) := if flag then x else 0

def Refinement.noMask (w : Refinement) (s : Rat) : Prop :=
  ∀ i j k l m n : Bool,
    let u := pick i w.a₁ + pick j w.a₂ + pick k w.b₁ + pick l w.b₂ + pick m w.c₁ + pick n w.c₂
    u ≤ 1 - s ∨ s ≤ u

/-- This bound rules out Type I and Type I₂ even when all six slots are free. -/
def Refinement.cap (w : Refinement) (v : Rat) : Prop :=
  w.a₁ ≤ v ∧ w.a₂ ≤ v ∧ w.b₁ ≤ v ∧ w.b₂ ≤ v ∧ w.c₁ ≤ v ∧ w.c₂ ≤ v

theorem cap_excludes {t x y : Rat} (ht : 0 ≤ t) (hx : x ≤ 3*t/4) (hy : y ≤ 3*t/4) :
    x ≤ t ∧ 2*(x+y) ≤ 3*t := by grind

private theorem pick_bounds (flag : Bool) {x : Rat} (h : 0 ≤ x) :
    0 ≤ pick flag x ∧ pick flag x ≤ x := by cases flag <;> simp [pick,h]

private theorem small_five {s a b c : Rat} (tot : a+b+c=1)
    (ha : a ≤ 1-s) (hb : 2*b ≤ 1-s) (hc : c ≤ 1-s) (na : 0≤a) (nb : 0≤b) (_nc : 0≤c) :
    (Refinement.mk (a/2) (a/2) b 0 (c/2) (c/2)).noMask s := by
  intro i j k l m n
  cases i <;> cases j <;> cases k <;> cases m <;> cases n <;>
    simp [pick] <;> grind

private theorem three_seeds {s a b c u v : Rat} (tot : a+b+c=1)
    (av : v≤a) (bu : u≤b) (cv : v≤c) (uv : s≤u+v) (vv : s≤v+v) :
    (Refinement.mk v (a-v) u (b-u) v (c-v)).noMask s := by
  intro i j k l m n
  have ba := pick_bounds j (show 0≤a-v by grind)
  have bb := pick_bounds l (show 0≤b-u by grind)
  have bc := pick_bounds n (show 0≤c-v by grind)
  cases i <;> cases k <;> cases m <;> simp only [pick, Bool.false_eq_true, ↓reduceIte] at * <;> grind

/-- Exact projection obstruction on the entire closed short-triple chamber.
Every positive terminal triple below the balance interval admits a blocking
refinement of each parent into at most two slots. -/
theorem hereditary_obstruction {s a b c : Rat} (low : 1/2 ≤ s) (high : s ≤ 5/9)
    (tot : a+b+c=1) (pos : 0≤b) (ba : b≤a) (bc : b≤c) (ha : a≤1-s) (hc : c≤1-s) :
    ∃ w : Refinement, w.refines a b c ∧ w.noMask s ∧ w.cap (3*(1-s)/4) := by
  by_cases small : 2*b ≤ 1-s
  · refine ⟨⟨a/2,a/2,b,0,c/2,c/2⟩, ?_, small_five tot ha small hc (by grind) pos (by grind), ?_⟩ <;>
      simp only [Refinement.refines, Refinement.cap] <;> grind
  · by_cases order : b≤s/2
    · let v := s-b
      refine ⟨⟨v,a-v,b,0,v,c-v⟩, ?_, ?_, ?_⟩
      · simp only [Refinement.refines,v]; grind
      · have h := @three_seeds s a b c b v tot (by dsimp [v]; grind) (by grind)
                      (by dsimp [v]; grind) (by dsimp [v]; grind) (by dsimp [v]; grind)
        simpa [v, Rat.sub_self] using h
      · simp only [Refinement.cap,v]; grind
    · let v := s/2
      refine ⟨⟨v,a-v,v,b-v,v,c-v⟩, ?_, ?_, ?_⟩
      · simp only [Refinement.refines,v]; grind
      · exact three_seeds tot (by dsimp [v]; grind) (by dsimp [v]; grind)
                 (by dsimp [v]; grind) (by dsimp [v]; grind) (by dsimp [v]; grind)
      · simp only [Refinement.cap,v]; grind

theorem two_free_range {s a u v : Rat} (total : a+u+v=1) :
    1+2*a<3*s ↔ 3*(1-s)<2*(u+v) := by grind

/-- Three equal *free* factors enter the MSTT region strictly above 5/9. -/
theorem equal_thirds_boundary (s : Rat) : 3*(1-s)<2*(1/3+1/3) ↔ 5/9<s := by grind

end AN3
