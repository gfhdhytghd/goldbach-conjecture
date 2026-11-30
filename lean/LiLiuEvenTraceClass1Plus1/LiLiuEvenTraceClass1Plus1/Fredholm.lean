import LiLiuEvenTraceClass1Plus1.HalfCuts

namespace Window.Even.Fredholm
open Std Lean.Grind Quadrature
attribute [local instance] Semiring.natCast

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
def sumFrom (f : Nat→R) (i : Nat) : Nat→R
  | 0 => 0
  | k+1 => sumFrom f i k + f (i+k)

def prodFrom (f : Nat→R) (i : Nat) : Nat→R
  | 0 => 1
  | k+1 => prodFrom f i k * f (i+k)

private theorem splitProd (f : Nat→R) (i k : Nat) :
    prodFrom f 0 (i+k)=prodFrom f 0 i * prodFrom f i k := by
  induction k with
  | zero => simp [prodFrom,Semiring.mul_one]
  | succ k ih => simp only [prodFrom,Nat.zero_add]; grind

private theorem prodPos {f : Nat→R} (hp : ∀ j, 0<f j) (i k : Nat) :
    0<prodFrom f i k := by
  induction k with
  | zero => simp [prodFrom]; grind
  | succ k ih => exact OrderedRing.mul_pos ih (hp _)

private theorem sumNonneg {f : Nat→R} (hp : ∀ j, 0≤f j) (i k : Nat) :
    0≤sumFrom f i k := by
  induction k with
  | zero => exact Std.le_refl _
  | succ k ih => simp [sumFrom]; have := hp (i+k); grind

def SmallTails (m : Nat→R) : Prop :=
  ∀ e : R, 0<e → ∃ i : Nat, ∀ k, sumFrom m i k<e

private theorem productFloor (m f : Nat→R) {C : R} (hc : 0<C)
    (hpos : ∀ j, 0≤m j) (ff : ∀ j, 0≤f j) (low : ∀ j, 1-C*m j≤f j)
    (i : Nat) (short : ∀ k, C*sumFrom m i k≤1/2) (k : Nat) :
    1-C*sumFrom m i k ≤ prodFrom f i k := by
  induction k with
  | zero => simp [sumFrom,prodFrom]; grind
  | succ k ih =>
    let A := sumFrom m i k
    let b := m (i+k)
    have ca : 0≤C*A := OrderedRing.mul_nonneg (Std.le_of_lt hc) (sumNonneg hpos i k)
    have cb : 0≤C*b := OrderedRing.mul_nonneg (Std.le_of_lt hc) (hpos _)
    have left : 0≤1-C*A := by have := short k; dsimp [A]; grind
    have h1 := OrderedRing.mul_le_mul_of_nonneg_right ih (ff (i+k))
    have h2 := OrderedRing.mul_le_mul_of_nonneg_left (low (i+k)) left
    have h3 := OrderedRing.mul_nonneg ca cb
    dsimp [A,b] at *
    simp only [sumFrom,prodFrom]; grind


/-- Squared modulus of the ordinary factor 1-(x+iy)u. -/
def factor (u x y : R) := (1-x*u)^2+(y*u)^2
noncomputable def magnitude (u : R) : R := by classical exact if 0≤u then u else -u
def TraceClass (u : Nat→R) := SmallTails (fun i => magnitude (u i))
def Vanishes (u : Nat→R) (x y : R) : Prop :=
  ∀ e : R, 0<e → ∃ j : Nat, ∀ n≥j, prodFrom (fun k => factor (u k) x y) 0 n<e

private theorem mag (u : R) : 0≤magnitude u ∧ u≤magnitude u ∧ -u≤magnitude u := by
  classical
  by_cases h : 0≤u <;> simp [magnitude,h] <;> grind

private theorem fpos (u x y : R) : 0≤factor u x y := by
  have := OrderedRing.sq_nonneg (a:=1-x*u)
  have := OrderedRing.sq_nonneg (a:=y*u)
  dsimp [factor]; grind only

private theorem factor_floor (u x y : R) :
    1-(2*(1+magnitude x))*magnitude u≤factor u x y := by
  have hx := mag x
  have hu := mag u
  have product : x*u≤magnitude x*magnitude u := by
    by_cases sign : 0≤u
    · have := OrderedRing.mul_le_mul_of_nonneg_right hx.2.1 sign
      have := OrderedRing.mul_le_mul_of_nonneg_left hu.2.1 hx.1
      grind only
    · have := OrderedRing.mul_le_mul_of_nonneg_right hx.2.2 (show 0≤ -u by grind)
      have := OrderedRing.mul_le_mul_of_nonneg_left hu.2.2 hx.1
      grind only
  have := OrderedRing.sq_nonneg (a:=x*u)
  have := OrderedRing.sq_nonneg (a:=y*u)
  dsimp [factor]; grind only

theorem zero_iff_reciprocal (u : Nat→R) (tail : TraceClass u) (x y : R) :
    Vanishes u x y ↔ ∃ j, x*u j=1 ∧ y=0 := by
  let f := fun j => factor (u j) x y
  have roots (j : Nat) : f j=0 ↔ x*u j=1 ∧ y=0 := by
    dsimp [f,factor]
    have := OrderedRing.sq_nonneg (a:=1-x*u j)
    have := OrderedRing.sq_nonneg (a:=y*u j)
    constructor
    · intro h
      have a : (1-x*u j)^2=0 := by grind only
      have b : (y*u j)^2=0 := by grind only
      have lin : 1-x*u j=0 := by grind
      have im : y*u j=0 := by grind
      have nz : u j≠0 := by grind
      grind
    · rintro ⟨h,rfl⟩; grind
  constructor
  · intro van
    apply Classical.byContradiction; intro none
    have pos j : 0<f j := by
      have nn := fpos (u j) x y
      have ne : f j≠0 := fun eq => none ⟨j,(roots j).mp eq⟩
      dsimp [f] at *; grind only
    let C := 2*(1+magnitude x)
    have cp : 0<C := by have := (mag x).1; dsimp [C]; grind only
    have ep : 0<1/(2*C) := by
      by_cases h : 1/(2*C)≤0
      · have := OrderedRing.mul_le_mul_of_nonneg_left h (show 0≤2*C by grind)
        grind
      · grind
    obtain ⟨i,hi⟩ := tail _ ep
    let m := fun j => magnitude (u j)
    have short k : C*sumFrom m i k≤1/2 := by
      have := OrderedRing.mul_lt_mul_of_pos_left (hi k) cp
      dsimp [m]; grind
    have p0 := prodPos pos 0 i
    obtain ⟨j,hj⟩ := van (prodFrom f 0 i/2) (by grind)
    have small := hj (i+j) (by omega)
    change prodFrom f 0 (i+j)<_ at small
    rw [splitProd] at small
    have floor := productFloor m f cp (fun l => (mag (u l)).1) (fun l => Std.le_of_lt (pos l))
      (fun l => factor_floor (u l) x y) i short j
    have half : 1/2≤prodFrom f i j := by have := short j; grind
    have := OrderedRing.mul_le_mul_of_nonneg_left half (Std.le_of_lt p0)
    grind only
  · rintro ⟨i,h⟩ e ep
    refine ⟨i+1,?_⟩
    intro n hn
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hn
    change prodFrom f 0 (i+1+k)<_
    rw [splitProd]
    have h0 : prodFrom f 0 (i+1)=0 := by simp [prodFrom,(roots i).mpr h,Semiring.mul_zero]
    simpa [h0,Semiring.zero_mul] using ep

/-- Majorization by the cofinal AK1 window cuts. This applies to the full window
spectrum and, by compression, also bounds each signed eigenvalue of the even part. -/
structure WindowCuts (t : Target) (u : Nat→R) (delta : R) : Prop where
  summable : TraceClass u
  scale : ∀ a b : Nat, 0<b → Cuts.deltaSqUpper t < (a:Rat)/b → (b:R)*delta^2<(a:R)
  hs : ∀ a b : Nat, 0<b → HSSqLt t ((a:Rat)/b) → ∀ j, (b:R)*(u j)^2 < (a:R)*delta^2

private theorem disk {u : Nat→R} (tail : TraceClass u) {x y B : R}
    (bounded : ∀ j, B*(u j)^2<1) (radius : x^2+y^2≤B) : ¬Vanishes u x y := by
  intro z
  obtain ⟨j,h,rfl⟩ := (zero_iff_reciprocal u tail x y).mp z
  have cap := bounded j
  have ord := OrderedRing.mul_le_mul_of_nonneg_right radius (OrderedRing.sq_nonneg (a:=u j))
  have eq : (x*u j)^2=1 := by rw [h]; grind
  grind only

theorem disk_32768 {u : Nat→R} {delta : R} (spec : WindowCuts .dyadic u delta)
    (x y : R) (radius : x^2+y^2≤16^2) : ¬Vanishes u x y := by
  have s := spec.scale 1 16 (by decide) (by simpa using (Cuts.two_scales .dyadic).1)
  have h := spec.hs 1 16 (by decide) (by simpa using hs_32768)
  apply disk spec.summable _ radius
  intro j
  have := h j
  grind

theorem disk_33646 {u : Nat→R} {delta : R} (spec : WindowCuts .semiprime u delta)
    (x y : R) (radius : x^2+y^2≤25^2) : ¬Vanishes u x y := by
  have s := spec.scale 1 16 (by decide) (by simpa using (Cuts.two_scales .semiprime).1)
  have h := spec.hs 1 40 (by decide) (by simpa using hs_33646)
  apply disk spec.summable _ radius
  intro j
  have := h j
  grind

/-- Truncate at degree one in the indeterminate z. -/
def linearJet (u : Nat→R) : Nat→R×R
  | 0 => (1,0)
  | n+1 =>
    let previous := linearJet u n
    (previous.1,previous.2-previous.1*u n)

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem ordinary_first_coefficient (u : Nat→R) (n : Nat) :
    linearJet u n=(1,-sumFrom u 0 n) := by
  induction n with
  | zero => simp [linearJet,sumFrom]; grind
  | succ n ih => simp [linearJet,ih,sumFrom]; grind

/-- Polynomial majorant for the omitted logarithm terms at z=1.
For |u| <= r the absolute value of term k+2 is <= u² r^k / 2. -/
theorem log_tail_major (v r : Rat) (nn : 0≤r) (small : v.abs≤r) (k : Nat) :
    v.abs^(k+2)/(k+2:Nat) ≤ v^2*r^k/2 := by
  have base : v.abs^2=v^2 := by
    by_cases h : 0≤v
    · rw [Rat.abs_of_nonneg h]
    · rw [Rat.abs_of_nonpos (by grind)]; grind
  have mono : ∀ n : Nat, v.abs^n≤r^n := by
    intro n; induction n with
    | zero => simp
    | succ n ih =>
      have h1 := Rat.mul_le_mul_of_nonneg_right ih (show 0≤v.abs from Rat.abs_nonneg)
      have h2 := Rat.mul_le_mul_of_nonneg_left small (Rat.pow_nonneg (n:=n) nn)
      simpa only [Rat.pow_succ] using Std.le_trans h1 h2
  have pos : (0:Rat)<(k+2:Nat) := by exact_mod_cast (show 0<k+2 by omega)
  have den : (2:Rat)≤(k+2:Nat) := by exact_mod_cast (show 2≤k+2 by omega)
  have v2 : 0≤v^2 := by rw [←base]; exact Rat.pow_nonneg (show 0≤v.abs from Rat.abs_nonneg)
  have p := Rat.mul_le_mul_of_nonneg_right (mono k) v2
  have q := Rat.mul_le_mul_of_nonneg_left den (Rat.mul_nonneg v2 (Rat.pow_nonneg (n:=k) nn))
  rw [Semiring.pow_add, base]
  apply Classical.byContradiction; intro bad
  have := (Rat.lt_div_iff pos).mp (Rat.not_le.mp bad)
  grind only

end Window.Even.Fredholm
