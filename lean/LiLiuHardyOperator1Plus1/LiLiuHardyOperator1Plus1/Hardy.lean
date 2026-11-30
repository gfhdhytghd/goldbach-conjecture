import LiLiuHardyOperator1Plus1.Characters
import LiLiuHardyOperator1Plus1.Bounds

namespace LiLiu
open Std Lean.Grind Fourier
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

def geomKernel (r : R) (i j : Nat) := r^(i-j+(j-i))

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
private theorem sum_shift (f : Nat→R) (n : Nat) :
    sumTo f (n+1)=f 0+sumTo (fun j => f (j+1)) n := by
  induction n with
  | zero => simp [sumTo]; grind
  | succ n ih => change sumTo f (n+1)+_=f 0+(sumTo _ n+_); rw [ih]; grind

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
private theorem geom_succ (r : R) (n : Nat) : geom r (n+1)=1+r*geom r n := by
  induction n with
  | zero => simp [geom,sumTo,Semiring.pow_zero]; grind
  | succ n ih =>
    change geom r (n+1)+r^(n+1)=1+r*(geom r n+r^n)
    rw [ih,Semiring.pow_succ]; grind

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem geom_row (r : R) (i n : Nat) :
    sumTo (geomKernel r i) (i+n+1)=1+r*(geom r i+geom r n) := by
  induction i with
  | zero =>
    simp only [Nat.zero_add]
    have fn : geomKernel r 0=(fun j : Nat => r^j) := by funext j; simp [geomKernel]
    rw [fn]; change geom r (n+1)=_
    rw [geom_succ]; simp [geom,sumTo]; grind
  | succ i ih =>
    rw [show i+1+n+1=(i+n+1)+1 by omega,sum_shift]
    have fn : (fun j => geomKernel r (i+1) (j+1))=geomKernel r i := by
      funext j; simp [geomKernel]
    rw [fn,ih]
    change geomKernel r (i+1) 0+(1+r*(geom r i+geom r n)) =
      1+r*(geom r i+r^i+geom r n)
    simp [geomKernel,Semiring.pow_succ]; grind

private theorem ppow {r : R} (hp : 0≤r) (n : Nat) : 0≤r^n := by
  induction n with
  | zero => rw [Semiring.pow_zero]; grind
  | succ n ih => rw [Semiring.pow_succ]; exact OrderedRing.mul_nonneg ih hp

theorem geom_row_schur {r : R} (h : 0≤r) (i n : Nat) :
    (1-r)*sumTo (geomKernel r i) (i+n+1) ≤ 1+r := by
  rw [geom_row]
  have a := geom_telescopes r i
  have b := geom_telescopes r n
  have eq : (1-r)*(1+r*(geom r i+geom r n)) =
      1+r-r*(r^i+r^n) := by
    have aa : (r-1)*geom r i+(r-1)*geom r n=r^i+r^n-2 := by grind
    have bb := congrArg (r*·) aa
    grind
  have z := OrderedRing.mul_nonneg h (show 0≤r^i+r^n by
    have := ppow h i; have := ppow h n; grind)
  grind

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
private theorem append_last (xs : List R) (a : R) : (xs++[a]).sum=xs.sum+a := by
  induction xs with
  | nil => simp [List.sum_cons,List.sum_nil]; grind
  | cons v xs ih => simp only [List.cons_append,List.sum_cons,ih]; grind

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
private theorem sum_range (f : Nat→R) (n : Nat) :
    totalOn (List.range n) f=sumTo f n := by
  induction n with
  | zero => simp [totalOn,sumTo,List.sum_nil]
  | succ n ih => simp [totalOn,List.range_succ,append_last,sumTo] at *; grind

/-- Geometric convolution bound with the concrete constant 3. -/
theorem hardy_convolution (n : Nat) (f : Nat→R) :
    totalOn (List.range n) (fun i => totalOn (List.range n)
      (fun j => 2*geomKernel (1/2:R) i j*f i*f j)) ≤
    6*totalOn (List.range n) (fun i => (f i)^2) := by
  have row (i) (mem : i ∈ List.range n) : totalOn (List.range n) (geomKernel (1/2:R) i)≤3 := by
    have lt := List.mem_range.mp mem
    have t := geom_row_schur (r:=(1/2:R)) (by grind) i (n-i-1)
    rw [show i+(n-i-1)+1=n by omega] at t
    rw [sum_range]; grind
  have symm (i j : Nat) : geomKernel (1/2:R) i j=geomKernel (1/2:R) j i := by
    simp only [geomKernel,Nat.add_comm (i-j)]
  have col (j) (mem : j ∈ List.range n) := row j mem
  have bound := schur_quadratic (List.range n) (geomKernel (1/2:R)) f (3:R)
    (fun i _ j _ => ppow (by grind) _) row (fun j h => by
      have fn : (fun i => geomKernel (1/2:R) i j)=geomKernel (1/2:R) j := by
        funext i; exact symm i j
      rw [fn]; exact col j h)
  grind

end LiLiu
