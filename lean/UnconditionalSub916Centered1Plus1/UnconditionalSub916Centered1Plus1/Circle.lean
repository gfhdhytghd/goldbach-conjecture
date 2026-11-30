import UnconditionalSub916Centered1Plus1.Goldbach

namespace Sub916
open Std Lean.Grind
attribute [local instance] Semiring.natCast

variable {K : Type} [Field K]

/-- A primitive unit phase, represented by its real and imaginary parts.
Over the reals one takes cos(2πj/k), sin(2πj/k). -/
structure Phase (k : Nat) (K : Type) [Field K] where
  c : Nat → K
  s : Nat → K
  zeroC : c 0=1
  zeroS : s 0=0
  periodC : c k=1
  periodS : s k=0
  addC : ∀ a b, c (a+b)=c a*c b-s a*s b
  addS : ∀ a b, s (a+b)=s a*c b+c a*s b
  unit : ∀ a, c a*c a+s a*s a=1
  primitive : ∀ d, 0<d → d<k → c d≠1 ∨ s d≠0

private theorem telescope (f : Nat → K) (n : Nat) :
    sumOn (List.range n) (fun j => f (j+1)-f j)=f n-f 0 := by
  induction n with
  | zero => simp; grind
  | succ n ih => rw [List.range_succ,sappend,scons,snil,ih]; grind

variable [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]

theorem character_sum {k : Nat} (P : Phase k K) (d : Nat) (hd : 0<d) (dk : d<k) :
    sumOn (List.range k) (fun r => P.c (r*d))=0 := by
  have period (j : Nat) : P.c (k*j)=1 ∧ P.s (k*j)=0 := by
    induction j with
    | zero => simpa using And.intro P.zeroC P.zeroS
    | succ j ih =>
      rw [Nat.mul_succ,P.addC,P.addS,ih.1,ih.2,P.periodC,P.periodS]
      constructor <;> grind
  let cs := fun j => P.c (j*d)
  let ss := fun j => P.s (j*d)
  let C := sumOn (List.range k) cs
  let S := sumOn (List.range k) ss
  have cstep (j : Nat) : cs (j+1)-cs j=(P.c d-1)*cs j+(-P.s d)*ss j := by
    dsimp [cs,ss]; rw [Nat.succ_mul,P.addC]; grind
  have sstep (j : Nat) : ss (j+1)-ss j=P.s d*cs j+(P.c d-1)*ss j := by
    dsimp [cs,ss]; rw [Nat.succ_mul,P.addS]; grind
  have ctel := telescope cs k
  have stel := telescope ss k
  simp only [cstep,sstep,sadd,smul] at ctel stel
  have ceq : (P.c d-1)*C+(-P.s d)*S=0 := by
    change _ = cs k-cs 0 at ctel
    calc
      _ = cs k-cs 0 := ctel
      _ = 0 := by simp only [cs,Nat.zero_mul,(period d).1,P.zeroC]; grind
  have seq : P.s d*C+(P.c d-1)*S=0 := by
    change _ = ss k-ss 0 at stel
    calc
      _ = ss k-ss 0 := stel
      _ = 0 := by simp only [ss,Nat.zero_mul,(period d).2,P.zeroS]; grind
  have det : (P.c d-1)^2+(P.s d)^2≠0 := by
    have x := OrderedRing.sq_nonneg (a:=P.c d-1)
    have y := OrderedRing.sq_nonneg (a:=P.s d)
    rcases P.primitive d hd dk with h | h
    · have hn : P.c d-1≠0 := by grind
      have sq : (P.c d-1)^2≠0 := by
        rw [show (P.c d-1)^2=(P.c d-1)*(P.c d-1) by grind]
        exact fun e => (Field.of_mul_eq_zero e).elim hn hn
      grind
    · have sq : (P.s d)^2≠0 := by
        rw [show (P.s d)^2=P.s d*P.s d by grind]
        exact fun e => (Field.of_mul_eq_zero e).elim h h
      grind
  have eq : ((P.c d-1)^2+(P.s d)^2)*C=0 := by
    have e₁ := congrArg (fun x => (P.c d-1)*x) ceq
    have e₂ := congrArg (fun x => P.s d*x) seq
    grind
  exact (Field.of_mul_eq_zero eq).resolve_left det

theorem primitive_orthogonal {k : Nat} (P : Phase k K) (hk : 0<k)
    (sites : List Nat) (inside : ∀ i∈sites, i<k) :
    orthogonal (List.range k) sites (fun _ => (k:K)⁻¹) (fun r i => P.c (r*i)) (fun r i => P.s (r*i)) := by
  intro i hi j hj
  rw [smul]
  by_cases eq : i=j
  · subst j; simp only [↓reduceIte,P.unit,sconst,List.length_range]
    have pos := OrderedRing.natCast_lt_natCast_of_lt (R:=K) 0 k hk
    simp only [Semiring.natCast_zero] at pos
    have := Field.mul_inv_cancel (show (k:K)≠0 by grind); grind
  · have ordered (a b : Nat) (ab : a<b) (bk : b<k) : sumOn (List.range k)
        (fun r => P.c (r*a)*P.c (r*b)+P.s (r*a)*P.s (r*b))=0 := by
      rw [← character_sum P (b-a) (by omega) (by omega)]
      apply scongr; intro r _
      have h : r*b=r*a+r*(b-a) := by rw [← Nat.mul_add]; congr 1; omega
      rw [h,P.addC,P.addS]
      have := congrArg (fun x => x*P.c (r*(b-a))) (P.unit (r*a)); grind
    simp only [eq,↓reduceIte]
    by_cases ij : i<j
    · rw [ordered i j ij (inside j hj)]; grind
    · have rev := ordered j i (by omega) (inside i hi)
      have same : sumOn (List.range k) (fun r => P.c (r*i)*P.c (r*j)+P.s (r*i)*P.s (r*j))=0 := by
        rw [← rev]; apply scongr; intros; grind
      rw [same]; grind

def arcGrid {k : Nat} (P : Phase k K) (hk : 0<k) (xs ys ns : List Nat) (nd : ns.Nodup)
    (covers : ∀ i∈xs, ∀ j∈ys, i+j∈ns) (xi : ∀ i∈xs, i<k) (ni : ∀ n∈ns, n<k)
    (e : Nat → K) (B : K) (bound : ∀ r<k, spectrum ys e (fun j => P.c (r*j)) (fun j => P.s (r*j))≤B^2) :
    ArcGrid xs ys e B where
  freq := List.range k
  output := ns
  v := fun _ => (k:K)⁻¹
  c := fun r i => P.c (r*i)
  s := fun r i => P.s (r*i)
  nodup := nd
  covers := covers
  leftOrth := primitive_orthogonal P hk xs xi
  outputOrth := primitive_orthogonal P hk ns ni
  positive := by
    intro _ _
    have pos := OrderedRing.natCast_lt_natCast_of_lt (R:=K) 0 k hk
    simp only [Semiring.natCast_zero] at pos
    exact Std.le_of_lt (Field.IsOrdered.inv_pos_iff.mpr pos)
  cosine := by intros; rw [Nat.mul_add,P.addC]
  sine := by intros; rw [Nat.mul_add,P.addS]
  uniform := fun r hr => bound r (List.mem_range.mp hr)

end Sub916
