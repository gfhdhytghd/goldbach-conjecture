import LiLiuSubspaceProjection1Plus1.Primes
namespace Window
open Std Lean.Grind
attribute [local instance] Semiring.natCast

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

def totalOn {ι : Type} (xs : List ι) (f : ι → R) := (xs.map f).sum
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

end Window
