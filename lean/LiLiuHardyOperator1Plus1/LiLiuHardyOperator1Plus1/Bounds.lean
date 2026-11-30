import LiLiuHardyOperator1Plus1.Arithmetic
namespace LiLiu
open Std Lean.Grind
attribute [local instance] Semiring.natCast

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

def totalOn {ι : Type} (xs : List ι) (f : ι → R) := (xs.map f).sum

private theorem sum_le {ι : Type} (xs : List ι) {f g : ι → R}
    (h : ∀ i ∈ xs, f i ≤ g i) : totalOn xs f ≤ totalOn xs g := by
  induction xs with
  | nil => exact Std.le_refl _
  | cons a xs ih =>
    have := h a (by simp)
    have := ih (fun i hi => h i (by simp [hi]))
    simp only [totalOn,List.map_cons,List.sum_cons] at *
    grind

private theorem sum_linear {ι : Type} (xs : List ι) (f g : ι→R) (a b : R) :
    totalOn xs (fun i => a*f i+b*g i) = a*totalOn xs f+b*totalOn xs g := by
  induction xs with
  | nil => simp [totalOn,List.sum_nil,Semiring.mul_zero] <;> grind
  | cons i xs ih => simp only [totalOn,List.map_cons,List.sum_cons] at *; grind

private theorem sum_scale {ι : Type} (xs : List ι) (f : ι→R) (a : R) :
    totalOn xs (fun i => a*f i) = a*totalOn xs f := by
  simpa [Semiring.zero_mul, Semiring.add_zero] using sum_linear xs f f a 0

private theorem sum_swap {ι κ : Type} (xs : List ι) (ys : List κ) (f : ι→κ→R) :
    totalOn xs (fun i => totalOn ys (f i)) =
    totalOn ys (fun j => totalOn xs (fun i => f i j)) := by
  induction xs with
  | nil =>
    simp only [totalOn,List.map_nil,List.sum_nil]
    induction ys with
    | nil => rfl
    | cons y ys ih => simp [ih.symm,List.sum_cons] <;> grind
  | cons x xs ih =>
    change totalOn ys (f x) + totalOn xs (fun i => totalOn ys (f i)) =
      totalOn ys (fun j => f x j + totalOn xs (fun i => f i j))
    rw [ih]
    simpa [Semiring.one_mul] using
      (sum_linear ys (f x) (fun j => totalOn xs (fun i => f i j)) 1 1).symm

/-- Finite two-sided Schur estimate. The kernel can be the geometric
majorant of the logarithmic-coordinate Hardy convolution. -/
theorem schur_quadratic {ι : Type} (xs : List ι) (k : ι→ι→R) (f : ι→R) (M : R)
    (hk : ∀ i ∈ xs, ∀ j ∈ xs, 0≤k i j)
    (row : ∀ i ∈ xs, totalOn xs (k i)≤M)
    (col : ∀ j ∈ xs, totalOn xs (fun i => k i j)≤M) :
    totalOn xs (fun i => totalOn xs (fun j => 2*k i j*f i*f j)) ≤
    2*M*totalOn xs (fun i => (f i)^2) := by
  let A := fun i j => (f i)^2*k i j
  let B := fun i j => (f j)^2*k i j
  have point := sum_le xs (f:=fun i => totalOn xs (fun j => 2*k i j*f i*f j))
    (g:=fun i => totalOn xs (fun j => A i j+B i j)) (by
    intro i hi; apply sum_le; intro j hj
    have := OrderedRing.mul_nonneg (hk i hi j hj) (OrderedRing.sq_nonneg (a:=f i-f j))
    dsimp [A,B]; grind)
  have split (i) : totalOn xs (fun j => A i j+B i j)=totalOn xs (A i)+totalOn xs (B i) := by
    simpa [Semiring.one_mul] using sum_linear xs (A i) (B i) 1 1
  have sep : totalOn xs (fun i => totalOn xs (fun j => A i j+B i j)) =
      totalOn xs (fun i => totalOn xs (A i))+totalOn xs (fun i => totalOn xs (B i)) := by
    simp only [split]
    simpa [Semiring.one_mul] using sum_linear xs (fun i => totalOn xs (A i))
      (fun i => totalOn xs (B i)) 1 1
  have rows := sum_le xs (f:=fun i => totalOn xs (A i)) (g:=fun i => M*(f i)^2) (by
    intro i hi; dsimp [A]; rw [sum_scale]
    have := OrderedRing.mul_le_mul_of_nonneg_left (row i hi) (OrderedRing.sq_nonneg (a:=f i))
    grind)
  have cols := sum_le xs (f:=fun j => totalOn xs (fun i => B i j)) (g:=fun i => M*(f i)^2) (by
    intro j hj; dsimp [B]; rw [sum_scale]
    have := OrderedRing.mul_le_mul_of_nonneg_left (col j hj) (OrderedRing.sq_nonneg (a:=f j))
    grind)
  rw [sum_scale] at rows cols
  rw [sep,sum_swap xs xs B] at point
  grind

theorem centered_budget {eta main norm err B c S C delta : R}
    (ep : 0<eta) (w : norm*eta≤B) (spec : err≤norm*C*delta)
    (pos : 0≤C*delta) (lead : c*eta*S≤main)
    (strict : B*C*delta<c*S*eta^2) : err<main := by
  have t := OrderedRing.mul_le_mul_of_nonneg_right w pos
  have t2 := OrderedRing.mul_le_mul_of_nonneg_right spec (Std.le_of_lt ep)
  have t3 := OrderedRing.mul_le_mul_of_nonneg_right lead (Std.le_of_lt ep)
  by_cases bad : main≤err
  · have := OrderedRing.mul_le_mul_of_nonneg_right bad (Std.le_of_lt ep)
    grind
  · grind

/-- Includes both the spectral error and the entire proper-power budget. -/
theorem centered_goldbach (N H : Nat) (xs : List Nat) (m : Nat→R)
    (B main error bound : R) (dis : xs.Nodup) (bp : 0≤B)
    (cap : ∀ p ∈ xs, m p≤B)
    (supp : ∀ p ∈ xs, p≤N ∧ Centered N H p ∧ Nat.Coprime p N ∧
      Nat.Coprime (N-p) N ∧ PrimePower p ∧ PrimePower (N-p))
    (identity : (xs.map m).sum=main-error) (h : error≤bound)
    (margin : bound+((2*((N.sqrt+1)*(N.log2+1)):Nat):R)*B<main) :
    ∃ p q, Nat.Prime p ∧ Nat.Prime q ∧ p+q=N ∧ Centered N H p ∧
      Nat.Coprime p N ∧ Nat.Coprime q N :=
  extract_centered_primes N H xs m B dis bp cap supp (by grind)

theorem exceptional_moment {ι : Type} (xs : List ι) (e : ι→Bool) (r : ι→R)
    {gap : R} (nonnegative : 0≤gap) (h : ∀ i ∈ xs, e i=true → gap≤r i) :
    (xs.countP e:R)*gap^2 ≤ totalOn xs (fun i => (r i)^2) := by
  induction xs with
  | nil => simp [totalOn,List.sum_nil,Semiring.natCast_zero,Semiring.zero_mul,Std.le_refl]
  | cons x xs ih =>
    have tail := ih (fun i hi => h i (by simp [hi]))
    have nonneg := OrderedRing.sq_nonneg (a:=r x)
    simp only [totalOn,List.map_cons,List.sum_cons]
    by_cases hit : e x=true
    · have g := h x (by simp) hit
      have := OrderedRing.mul_nonneg (a:=r x-gap) (b:=r x+gap) (by grind) (by grind)
      simp [hit,Semiring.natCast_succ]; grind [totalOn]
    · simp [hit]; grind [totalOn]

theorem normalized_dyadic_moment {ι : Type} (xs : List ι) (n r : ι→R) {Y : R}
    (hy : 0≤Y) (hn : ∀ i ∈ xs, Y≤n i) :
    Y^2*totalOn xs (fun i => (r i)^2) ≤ totalOn xs (fun i => (n i*r i)^2) := by
  rw [← sum_scale]; apply sum_le; intro i hi
  have g := hn i hi
  have sq := OrderedRing.mul_nonneg (a:=n i-Y) (b:=n i+Y) (by grind) (by grind)
  have := OrderedRing.mul_nonneg (a:=(n i)^2-Y^2) (b:=(r i)^2) (by grind) OrderedRing.sq_nonneg
  grind

/-- The actual arithmetic support. Keeping zero weights gives the same sum. -/
def Eligible (N H p : Nat) := Centered N H p ∧ Nat.Coprime p N ∧
  Nat.Coprime (N-p) N ∧ PrimePower p ∧ PrimePower (N-p)

noncomputable def targets (N H : Nat) : List Nat := by
  classical exact (List.range (N+1)).filter (fun p => decide (Eligible N H p))

noncomputable def lambda (logarithm : Nat→R) (a : Nat) : R := by
  classical exact if h : PrimePower a then logarithm h.choose else 0

noncomputable def pairWeight (N : Nat) (logarithm phi : Nat→R) (p : Nat) : R :=
  lambda logarithm p * lambda logarithm (N-p) * phi p * phi (N-p)

noncomputable def weightedNumerator (N H : Nat) (logarithm phi : Nat→R) : R :=
  ((targets N H).map (pairWeight N logarithm phi)).sum

omit [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
private theorem lambda_range (N a : Nat) (logarithm : Nat→R) {L : R}
    (hle : a≤N) (pp : PrimePower a)
    (logs : ∀ p, Nat.Prime p → p≤N → 0≤logarithm p ∧ logarithm p≤L) :
    0≤lambda logarithm a ∧ lambda logarithm a≤L := by
  classical
  obtain ⟨j,hp,hj,eq⟩ := pp.choose_spec
  have p2 := hp.1
  have t := Nat.pow_le_pow_right (n:=pp.choose) (by omega) hj
  have hbase : pp.choose≤N := by rw [Nat.pow_one,←eq] at t; omega
  simpa [lambda,pp] using logs pp.choose hp hbase

/-- A pointwise spectral budget for the normalized Li--Liu correlation.
Multiply its identity by N; proper powers are stripped inside this theorem. -/
theorem actual_centered_goldbach (N H : Nat) (logarithm phi : Nat→R)
    {L main error cap : R}
    (logs : ∀ p, Nat.Prime p → p≤N → 0≤logarithm p ∧ logarithm p≤L)
    (w : ∀ p, 0≤phi p ∧ phi p≤1)
    (identity : weightedNumerator N H logarithm phi = (N:R)*(main-error))
    (bound : error≤cap)
    (margin : ((2*((N.sqrt+1)*(N.log2+1)):Nat):R)*L^2 < (N:R)*(main-cap)) :
    ∃ p q, Nat.Prime p ∧ Nat.Prime q ∧ p+q=N ∧ Centered N H p ∧
      Nat.Coprime p N ∧ Nat.Coprime q N := by
  classical
  have dis : (targets N H).Nodup := List.filter_sublist.nodup List.nodup_range
  have valid (p) (mem : p ∈ targets N H) : p≤N ∧ Eligible N H p := by
    simpa [targets,Nat.lt_succ_iff] using mem
  have supp := fun p (h : p ∈ targets N H) => valid p h
  have wt p (mem : p ∈ targets N H) : pairWeight N logarithm phi p≤L^2 := by
    obtain ⟨le,_,_,_,pp,pq⟩ := valid p mem
    obtain ⟨ap,al⟩ := lambda_range N p logarithm le pp logs
    obtain ⟨bp,bl⟩ := lambda_range N (N-p) logarithm (Nat.sub_le _ _) pq logs
    have ll : 0≤L := Std.le_trans ap al
    have h1 := OrderedRing.mul_le_mul_of_nonneg_right al bp
    have h2 := OrderedRing.mul_le_mul_of_nonneg_left bl ll
    have hpq := OrderedRing.mul_nonneg ap bp
    have h3 := OrderedRing.mul_le_mul_of_nonneg_left (w p).2 hpq
    have h4 := OrderedRing.mul_le_mul_of_nonneg_left (w (N-p)).2
      (OrderedRing.mul_nonneg hpq (w p).1)
    dsimp [pairWeight]; grind
  apply extract_centered_primes N H (targets N H) (pairWeight N logarithm phi) (L^2)
    dis OrderedRing.sq_nonneg wt supp
  change _ < weightedNumerator N H logarithm phi
  have := OrderedRing.mul_le_mul_of_nonneg_left bound (OrderedRing.natCast_nonneg (R:=R) (a:=N))
  grind

end LiLiu
