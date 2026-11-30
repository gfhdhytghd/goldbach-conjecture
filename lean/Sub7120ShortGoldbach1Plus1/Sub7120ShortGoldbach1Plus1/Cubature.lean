import Std
import Init.Grind.Ordered.Field

namespace Sub7120ShortGoldbach1Plus1.Cubature
open Std Lean.Grind

abbrev Point := Rat × Rat
structure Triangle where
  a : Point
  b : Point
  c : Point
  deriving DecidableEq

def root : Triangle := ⟨(3/10,3/10), (1/3,1/3), (3/10,7/20)⟩
def mid (a b : Point) : Point := ((a.1+b.1)/2, (a.2+b.2)/2)
def children (t : Triangle) : List Triangle :=
  let x := mid t.a t.b
  let y := mid t.b t.c
  let z := mid t.c t.a
  [⟨t.a,x,z⟩, ⟨x,t.b,y⟩, ⟨z,y,t.c⟩, ⟨x,y,z⟩]

def inside (t : Triangle) (p : Point) : Prop :=
  ∃ i j k : Rat, 0 ≤ i ∧ 0 ≤ j ∧ 0 ≤ k ∧ i+j+k=1 ∧
    p.1=i*t.a.1+j*t.b.1+k*t.c.1 ∧ p.2=i*t.a.2+j*t.b.2+k*t.c.2

theorem inside_root {u v : Rat} :
    inside root (u,v) ↔ 3/10 ≤ u ∧ u ≤ v ∧ u+2*v ≤ 1 := by
  constructor
  · rintro ⟨i,j,k,hi,hj,hk,hs,hx,hy⟩
    simp [root] at hx hy
    grind
  · intro h
    refine ⟨10*(1-u-2*v),30*(u-3/10),20*(v-u),?_⟩
    simp [root]; grind

theorem cover {t : Triangle} {p : Point} (h : inside t p) :
    ∃ s ∈ children t, inside s p := by
  obtain ⟨i,j,k,hi,hj,hk,hs,hx,hy⟩ := h
  rcases t with ⟨a,b,c⟩
  simp only at hx hy
  by_cases ai : 1 ≤ 2*i
  · refine ⟨⟨a,mid a b,mid c a⟩, by simp [children], 2*i-1, 2*j, 2*k, ?_⟩
    simp only [mid]; grind
  by_cases bj : 1 ≤ 2*j
  · refine ⟨⟨mid a b,b,mid b c⟩, by simp [children], 2*i, 2*j-1, 2*k, ?_⟩
    simp only [mid]; grind
  by_cases ck : 1 ≤ 2*k
  · refine ⟨⟨mid c a,mid b c,c⟩, by simp [children], 2*i, 2*j, 2*k-1, ?_⟩
    simp only [mid]; grind
  refine ⟨⟨mid a b,mid b c,mid c a⟩, by simp [children], 1-2*k, 1-2*i, 1-2*j, ?_⟩
  simp only [mid]; grind

def leaves (t : Triangle) : Nat → List Triangle
  | 0 => [t]
  | d+1 => (children t).flatMap (fun s => leaves s d)

theorem cover_at_depth {t : Triangle} {p : Point} (h : inside t p) (d : Nat) :
    ∃ s ∈ leaves t d, inside s p := by
  induction d generalizing t with
  | zero => exact ⟨t, by simp [leaves], h⟩
  | succ d ih =>
    obtain ⟨c,hc,hin⟩ := cover h
    obtain ⟨s,hs,hp⟩ := ih hin
    exact ⟨s,List.mem_flatMap.mpr ⟨c,hc,hs⟩,hp⟩

def aMin (t : Triangle) := min t.a.1 (min t.b.1 t.c.1)
def bMin (t : Triangle) := min t.a.2 (min t.b.2 t.c.2)
def denom (t : Triangle) : Rat := aMin t * bMin t * (1-aMin t-bMin t)

private theorem convex_lower {a b c i j k : Rat} (hi : 0 ≤ i) (hj : 0 ≤ j)
    (hk : 0 ≤ k) (_hs : i+j+k=1) :
    min a (min b c) ≤ i*a+j*b+k*c := by
  let m := min a (min b c)
  have h₁ := OrderedRing.mul_le_mul_of_nonneg_left (show m ≤ a by dsimp [m]; grind) hi
  have h₂ := OrderedRing.mul_le_mul_of_nonneg_left (show m ≤ b by dsimp [m]; grind) hj
  have h₃ := OrderedRing.mul_le_mul_of_nonneg_left (show m ≤ c by dsimp [m]; grind) hk
  have mul : (i+j+k)*m=m := by rw [_hs]; grind
  dsimp [m] at *
  grind

/-- Move the excess in each ordered coordinate to the largest coordinate. -/
theorem product_enclosure {a b u v w : Rat} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hu : a ≤ u) (hv : b ≤ v) (ho : u ≤ v) (hw : v ≤ w) (_hs : u+v+w=1) :
    a*b*(1-a-b) ≤ u*v*w := by
  have h₁ := OrderedRing.mul_nonneg
    (OrderedRing.mul_nonneg (show 0 ≤ v by grind) (show 0 ≤ u-a by grind))
    (show 0 ≤ w-a by grind)
  have h₂ := OrderedRing.mul_nonneg
    (OrderedRing.mul_nonneg ha (show 0 ≤ v-b by grind)) (show 0 ≤ w+u-a-b by grind)
  rw [← _hs]
  grind

theorem cell_enclosure {t : Triangle} {p : Point} (h : inside t p)
    (ha : 0 ≤ aMin t) (hb : 0 ≤ bMin t)
    (ho : p.1 ≤ p.2) (hw : p.2 ≤ 1-p.1-p.2) :
    denom t ≤ p.1*p.2*(1-p.1-p.2) := by
  obtain ⟨i,j,k,hi,hj,hk,hs,hx,hy⟩ := h
  have hu := convex_lower (a:=t.a.1) (b:=t.b.1) (c:=t.c.1) hi hj hk hs
  have hv := convex_lower (a:=t.a.2) (b:=t.b.2) (c:=t.c.2) hi hj hk hs
  apply product_enclosure ha hb _ _ ho hw (by grind)
  · simpa [aMin,← hx] using hu
  · simpa [bMin,← hy] using hv

def area (t : Triangle) : Rat :=
  ((t.b.1-t.a.1)*(t.c.2-t.a.2)-(t.b.2-t.a.2)*(t.c.1-t.a.1))/2

theorem child_areas (t : Triangle) :
    (children t).map area = List.replicate 4 (area t/4) := by
  simp [children,mid,area,List.replicate]; grind

def cost (t : Triangle) : Rat := area t / denom t
def certified : List Triangle := leaves root 2
def densityFloor : Rat := 1-2*(certified.map cost).sum

/-- The bound is for the ordinary mean of the signed minorant. -/
theorem certificate :
    certified.length=16 ∧ (certified.map area).sum=1/1200 ∧
    certified.all (fun t => decide (0 < area t ∧ 0 < aMin t ∧ 0 < bMin t ∧ 0 < denom t)) = true ∧
    (953/1000 : Rat) < densityFloor ∧ cost root = 5/216 := by decide +kernel

theorem densityFloor_exact :
    densityFloor = (16688988567568792137103072033 / 17484862940743835974778400960 : Rat) := by
  decide +kernel

theorem enclosed_at {u v : Rat} (hu : 3/10 ≤ u) (hv : u ≤ v) (hw : u+2*v ≤ 1) :
    ∃ t ∈ certified, 0 < denom t ∧ denom t ≤ u*v*(1-u-v) := by
  obtain ⟨t,ht,hp⟩ := cover_at_depth (inside_root.mpr ⟨hu,hv,hw⟩) 2
  have good := List.all_eq_true.mp certificate.2.2.1 t ht
  simp only [decide_eq_true_eq] at good
  exact ⟨t,ht,good.2.2.2,cell_enclosure hp (by grind) (by grind) hv (by grind)⟩

end Sub7120ShortGoldbach1Plus1.Cubature
