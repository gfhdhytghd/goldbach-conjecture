import LiLiuHardyOperator1Plus1.Arithmetic
import LiLiuHardyOperator1Plus1.Characters

namespace LiLiu
open Std Lean.Grind

variable {R : Type} [Field R]

/-- A prefix cutoff and both unit conditions, shared by the correlation and
its exact diagonal. Weights can include both von Mangoldt factors and roots. -/
def cell (N x y : Nat) (w : Nat→Nat→R) (a : Nat×Nat) : R :=
  if a.1≤x ∧ a.2≤y ∧ Nat.Coprime a.1 N ∧ Nat.Coprime a.2 N then w a.1 a.2 else 0

def prefixSum (xs : List (Nat×Nat)) (w : Nat×Nat→R) := (xs.map w).sum

private theorem sum_sub (xs : List (Nat×Nat)) (f g : Nat×Nat→R) :
    prefixSum xs (fun a => f a-g a)=prefixSum xs f-prefixSum xs g := by
  induction xs with
  | nil => simp [prefixSum,List.sum_nil]; grind
  | cons a xs ih => simp only [prefixSum,List.map_cons,List.sum_cons] at *; grind

def prefixDiagonal (N x y : Nat) (w : Nat→Nat→R) (xs : List (Nat×Nat)) :=
  prefixSum xs (fun a => if a.1=a.2 then cell N x y w a else 0)

def prefixPositive (N x y : Nat) (w : Nat→Nat→R) (xs : List (Nat×Nat)) :=
  prefixSum xs (fun a => if a.1%N=a.2%N then cell N x y w a else 0)

theorem exact_kernel_diagonal (N x y : Nat) (w : Nat→Nat→R) (xs : List (Nat×Nat)) :
    prefixPositive N x y w xs-prefixDiagonal N x y w xs =
      prefixSum xs (fun a => if a.1≠a.2 ∧ a.1%N=a.2%N then cell N x y w a else 0) := by
  unfold prefixPositive prefixDiagonal
  rw [←sum_sub]
  congr 1
  funext ⟨n,m⟩
  by_cases eq : n=m
  · simp [eq]; grind
  · by_cases hm : n%N=m%N <;> simp [eq,hm] <;> grind

theorem weighted_finite_projection (N : Nat) (hN : 0<N) (xs : List (Nat×Nat))
    (w : Nat×Nat→R) (support : ∀ a ∈ xs, N≤3*a.1 ∧ N≤3*a.2 ∧ 3*a.1≤2*N ∧ 3*a.2≤2*N) :
    prefixSum xs (fun a => pairProjection N a.1 a.2 (w a)) =
    prefixSum xs (fun a => if a.1=a.2 then w a else 0) -
    prefixSum xs (fun a => if a.1+a.2=N then w a else 0) := by
  rw [←sum_sub]
  unfold prefixSum
  congr 1
  apply List.map_congr_left
  intro a ha
  obtain ⟨h1,h2,h3,h4⟩ := support a ha
  -- This equality uses only the finite support and addition in the coefficient field.
  simp only [pairProjection,central_difference hN h3 h4,central_sum hN h1 h2 h3 h4]

attribute [local instance] Semiring.natCast

/-- Ordered-pair weight in the normalized correlation, including both
Dirichlet unit conditions. The same weights enter the diagonal and projection. -/
def centralWeight (N : Nat) (lambda phi : Nat→R) (a : Nat×Nat) : R :=
  if Nat.Coprime a.1 N ∧ Nat.Coprime a.2 N then
    lambda a.1*lambda a.2*phi a.1*phi a.2/(N:R)
  else 0

theorem central_form_identity (N : Nat) (hN : 0<N) (xs : List (Nat×Nat))
    (lambda phi : Nat→R) {K cS : R} (model : K= -cS)
    (support : ∀ a ∈ xs, N≤3*a.1 ∧ N≤3*a.2 ∧ 3*a.1≤2*N ∧ 3*a.2≤2*N) :
    let w := centralWeight N lambda phi
    let G := prefixSum xs (fun a => if a.1+a.2=N then w a else 0)
    let P := prefixSum xs (fun a => pairProjection N a.1 a.2 (w a))
    let D := prefixSum xs (fun a => if a.1=a.2 then w a else 0)
    G=cS-(P-D-K) := by
  dsimp only
  have projection := weighted_finite_projection N hN xs (centralWeight N lambda phi) support
  grind

/-- Empty interiors of the three model integration intervals in the closed triangle. -/
theorem triangle_interiors [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
    {x y h : R} (hx : 0≤x) (hy : 0≤y) (hxy : x+y≤h) :
    (∀ a : R, 0<a → ¬(a≤x ∧ a+h≤y)) ∧
    (∀ a : R, 0<a → ¬(a≤y ∧ a+h≤x)) ∧
    (∀ a : R, a<x → h-y<a → False) := by
  constructor
  · grind
  constructor <;> grind

/-- In the central box differences never contribute, and at most the first
sum family contributes, even though the cumulative sums extend down to 1. -/
theorem single_period_on_box {N x y n m k : Nat} (hN : 0<N) (hk : 1≤k)
    (hx : 3*x≤2*N) (hy : 3*y≤2*N) (hn : n≤x) (hm : m≤y) :
    m≠n+k*N ∧ n≠m+k*N ∧ (n+m=k*N → k=1) := by
  have h1 : N≤k*N := by simpa using Nat.mul_le_mul_right N hk
  have h2 : 2≤k → 2*N≤k*N := fun e => Nat.mul_le_mul_right N e
  omega

/-- At the upper corner the only possible sum pair is (N/2,N/2),
where the Dirichlet unit condition vanishes. -/
theorem half_box_no_period {N n m k : Nat} (hN : 4≤N) (hk : 1≤k)
    (hn : 2*n≤N) (hm : 2*m≤N) (unit : Nat.Coprime n N) :
    m≠n+k*N ∧ n≠m+k*N ∧ n+m≠k*N := by
  have low : N≤k*N := by simpa using Nat.mul_le_mul_right N hk
  refine ⟨by omega,by omega,?_⟩
  intro sum
  have divisor : n ∣ N := ⟨2, by omega⟩
  have one := unit.eq_one_of_dvd divisor
  omega

/-- Every point of the rectangle used in the mixed counterexample integrates
over [1/3,1/2], where the squared integrand exceeds one. -/
theorem cross_rectangle [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
    {N x y a : R} (hN : 4≤N) (hx : 1<2*x) (hy : 3*(N-y)<1)
    (ha : 1≤3*a) (hb : 2*a≤1) :
    N-y<a ∧ a<x ∧ 1<a*(N-a) := by
  have z := OrderedRing.mul_nonneg (a:=3*a-1) (b:=N-a) (by grind) (by grind)
  grind

end LiLiu
