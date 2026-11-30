import LiLiuSubspaceProjection1Plus1.Certificates
import LiLiuSubspaceProjection1Plus1.Spectral

namespace Window.Fredholm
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

/-- u=2 Re(q)-1, s=4|Im(q)|², m=mu²/delta². -/
def factorMass (m u s : R) := (1-m*(1-u^2+s))^2 + 4*m^2*u^2*s

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem factor_is_hamilton_norm (m : R) (q : Quaternion R) :
    let z := quaternionMul q ⟨1-q.re,-q.i,-q.j,-q.k⟩
    factorMass m (2*q.re-1) (4*(q.i^2+q.j^2+q.k^2)) =
      (1-4*m*z.re)^2+(4*m*z.i)^2+(4*m*z.j)^2+(4*m*z.k)^2 := by
  dsimp [factorMass,quaternionMul]; grind

private theorem factorNonneg (m u : R) {s : R} (hs : 0≤s) : 0≤factorMass m u s := by
  have h := OrderedRing.mul_nonneg (OrderedRing.sq_nonneg (a:=m*u)) hs
  have := OrderedRing.sq_nonneg (a:=1-m*(1-u^2+s))
  dsimp [factorMass]; grind

private theorem factorLower {m s : R} (hm : 0≤m) (hs : 0≤s) (u : R) :
    1-(2*(1+s))*m≤factorMass m u s := by
  have := OrderedRing.sq_nonneg (a:=m*(1-u^2+s))
  have := OrderedRing.mul_nonneg hm (OrderedRing.sq_nonneg (a:=u))
  have := OrderedRing.mul_nonneg (OrderedRing.sq_nonneg (a:=m*u)) hs
  dsimp [factorMass]; grind

theorem smallFactorZero {m u s : R} (hm : 0≤m) (small : m<1) (hs : 0≤s)
    (h : factorMass m u s=0) : u=0 ∧ 0<s := by
  have h0 := OrderedRing.sq_nonneg (a:=1-m*(1-u^2+s))
  have h1 := OrderedRing.mul_nonneg (OrderedRing.sq_nonneg (a:=m*u)) hs
  dsimp [factorMass] at h
  have reSq : (1-m*(1-u^2+s))^2=0 := by grind
  have sqZero (a : R) (eq : a^2=0) : a=0 := by grind
  have re := sqZero _ reSq
  have mu := OrderedRing.mul_nonneg hm (OrderedRing.sq_nonneg (a:=u))
  have sPos : 0<s := by
    by_cases z : s=0
    · rw [z] at re; grind
    · grind
  have nz : m≠0 := by grind
  have im : (m*u)^2*s=0 := by grind
  exact ⟨by grind,sPos⟩

def SmallTails (m : Nat→R) : Prop :=
  ∀ e : R, 0<e → ∃ i : Nat, ∀ k, sumFrom m i k<e

/-- Vanishing of the limit of squared absolute partial products. -/
def ZeroLimit (m : Nat→R) (u s : R) : Prop :=
  ∀ e : R, 0<e → ∃ j : Nat, ∀ n≥j, prodFrom (fun k => factorMass (m k) u s) 0 n<e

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

/-- Absolute summability precludes extra zeros of an infinite product. -/
theorem zero_iff_factor (m : Nat→R) (hp : ∀ j, 0≤m j) (tail : SmallTails m)
    (u : R) {s : R} (hs : 0≤s) :
    ZeroLimit m u s ↔ ∃ j, factorMass (m j) u s=0 := by
  let f := fun j => factorMass (m j) u s
  constructor
  · intro zero
    apply Classical.byContradiction
    intro none
    have pos j : 0<f j := by
      have hh := factorNonneg (m j) u hs
      have ne : factorMass (m j) u s≠0 := fun eq => none ⟨j,eq⟩
      dsimp [f]; grind
    let C := 2*(1+s)
    have cp : 0<C := by dsimp [C]; grind
    have ep : 0<1/(2*C) := by
      by_cases h : 1/(2*C)≤0
      · have := OrderedRing.mul_le_mul_of_nonneg_left h (show 0≤2*C by grind)
        grind
      · grind
    obtain ⟨i,hi⟩ := tail _ ep
    have short k : C*sumFrom m i k≤1/2 := by
      have := OrderedRing.mul_lt_mul_of_pos_left (hi k) cp
      grind
    have p0 := prodPos pos 0 i
    obtain ⟨j,hj⟩ := zero (prodFrom f 0 i / 2) (by grind)
    have hsmall := hj (i+j) (by omega)
    change prodFrom f 0 (i+j)<_ at hsmall
    rw [splitProd] at hsmall
    have floor := productFloor m f cp hp (fun l => Std.le_of_lt (pos l))
      (fun l => factorLower (hp l) hs u) i short j
    have half : 1/2≤prodFrom f i j := by have := short j; grind
    have := OrderedRing.mul_le_mul_of_nonneg_left half (Std.le_of_lt p0)
    grind
  · rintro ⟨i,h⟩ e ep
    refine ⟨i+1,?_⟩
    intro n hn
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hn
    change prodFrom f 0 (i+1+k)<_
    rw [splitProd]
    have h0 : prodFrom f 0 (i+1)=0 := by simp [prodFrom,f,h,Semiring.mul_zero]
    simpa [h0,Semiring.zero_mul] using ep

/-- Realizations of the *computed cut* by a trace-class spectral sequence.
Uses positive rational endpoints, so no coercion from general Rat is needed. -/
structure TraceRealization (t : Target) (m : Nat→R) : Prop where
  nonneg : ∀ i, 0≤m i
  tails : SmallTails m
  cut : ∀ a b : Nat, 0<b → (HSSqLt t ((a:Rat)/b) ↔
    ∃ e : R, 0<e ∧ ∀ k, (b:R)*sumFrom m 0 k+e≤(a:R))

theorem modulus_critical_line {t : Target} (m : Nat→R) (trace : TraceRealization t m)
    (q : Quaternion R)
    (zero : ZeroLimit m (2*q.re-1) (4*(q.i^2+q.j^2+q.k^2))) :
    2*q.re=1 ∧ 0<q.i^2+q.j^2+q.k^2 := by
  have cs : HSSqLt t 1 := by
    cases t with
    | dyadic => exact ⟨63,0,by rw [dyadic_grid]; decide +kernel⟩
    | semiprime => exact ⟨63,0,by rw [semiprime_grid]; decide +kernel⟩
  obtain ⟨e,ep,h⟩ := (trace.cut 1 1 (by decide)).mp (by rw [show ((1:Nat):Rat)/((1:Nat):Rat)=1 by decide +kernel]; exact cs)
  have hi := OrderedRing.sq_nonneg (a:=q.i)
  have hj := OrderedRing.sq_nonneg (a:=q.j)
  have hk := OrderedRing.sq_nonneg (a:=q.k)
  have hs : 0≤4*(q.i^2+q.j^2+q.k^2) := by grind
  obtain ⟨j,fac⟩ := (zero_iff_factor m trace.nonneg trace.tails _ hs).mp zero
  have pref := sumNonneg trace.nonneg 0 j
  have cap := h (j+1)
  simp only [sumFrom,Nat.zero_add,Semiring.natCast_one,Semiring.one_mul] at cap
  obtain ⟨r,p⟩ := smallFactorZero (trace.nonneg j) (show m j<1 by grind) hs fac
  grind

end Window.Fredholm

namespace Window.Fredholm
open Std Lean.Grind Quadrature
attribute [local instance] Semiring.natCast
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

/-- The first trace uses the Darboux upper cut. Every higher trace uses
cyclic products of approximations to the actual arithmetic kernel.
Over the reals all these power sums determine the positive spectral multiset. -/
structure WindowSpectrum (t : Target) (m : Nat→R) : Prop extends TraceRealization t m where
  higher : ∀ r a b : Nat, 2≤r → 0<b →
    (limitBelow (traceApprox t r) a b ↔
      ∃ e : R, 0<e ∧ ∀ k, (b:R)*sumFrom (fun j => (m j)^r) 0 k+e≤(a:R))

/-- Zero set of the real-coefficient Fredholm product, using all arithmetic
trace moments to specify its spectrum. Zero padding and reordering do not
change the product. See the trace-identification argument in §3. -/
def WindowDetZero (t : Target) (q : Quaternion R) : Prop :=
  ∃ m, WindowSpectrum t m ∧ ZeroLimit m (2*q.re-1) (4*(q.i^2+q.j^2+q.k^2))

theorem critical_line_32768 (q : Quaternion R) (h : WindowDetZero .dyadic q) :
    2*q.re=1 ∧ 0<q.i^2+q.j^2+q.k^2 := by
  obtain ⟨m,trace,z⟩ := h
  exact modulus_critical_line m trace.toTraceRealization q z

theorem critical_line_33646 (q : Quaternion R) (h : WindowDetZero .semiprime q) :
    2*q.re=1 ∧ 0<q.i^2+q.j^2+q.k^2 := by
  obtain ⟨m,trace,z⟩ := h
  exact modulus_critical_line m trace.toTraceRealization q z

end Window.Fredholm
