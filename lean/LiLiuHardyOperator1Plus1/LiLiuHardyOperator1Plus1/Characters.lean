import Std

namespace LiLiu.Fourier
open Lean.Grind Std
attribute [local instance] Semiring.natCast

variable {K : Type} [Field K] [DecidableEq K]
/-- The axis of a cyclic decomposition of the unit group. 'phase' is the
value of the generating character on n/m; 'parity' its value on -1. -/
structure Axis (K : Type) where
  period : Nat
  parity : K
  phase : K

def sumTo (f : Nat→K) : Nat→K
  | 0 => 0
  | n+1 => sumTo f n + f n

def geom (r : K) (n : Nat) := sumTo (r^·) n

omit [DecidableEq K] in
theorem geom_telescopes (r : K) (n : Nat) : (r-1)*geom r n=r^n-1 := by
  induction n with
  | zero => simp [geom,sumTo,Semiring.pow_zero]; grind
  | succ n ih => change (r-1)*(geom r n+r^n)=r^(n+1)-1; rw [Semiring.pow_succ]; grind

theorem geom_root {r : K} {n : Nat} (root : r^n=1) :
    geom r n = if r=1 then (n:K) else 0 := by
  split
  next hr =>
    subst r
    induction n with
    | zero => simp [geom,sumTo,Semiring.natCast_zero]
    | succ n ih =>
      change geom (1:K) n + 1^n = (↑(n+1):K)
      have pow1 : ∀ j : Nat, (1:K)^j=1 := by
        intro j; induction j with
        | zero => exact Semiring.pow_zero _
        | succ j hj => simp [Semiring.pow_succ,hj,Semiring.one_mul]
      rw [ih (pow1 n),pow1,Semiring.natCast_succ]
  next hn =>
    have := geom_telescopes r n
    grind

omit [DecidableEq K] in
private theorem sum_congr {n : Nat} {f g : Nat→K} (h : ∀ i, f i=g i) :
    sumTo f n=sumTo g n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [sumTo,ih,h]

omit [DecidableEq K] in
private theorem geom_linear (p q a b : K) (n : Nat) :
    sumTo (fun i => a*p^i-b*q^i) n=a*geom p n-b*geom q n := by
  induction n with
  | zero => simp [geom,sumTo]; grind
  | succ n ih =>
    change sumTo _ n + _=a*(geom p n+p^n)-b*(geom q n+q^n)
    grind

def moment (xs : List (Axis K)) (twist : Bool) : K :=
  (xs.map (fun a => geom (if twist then a.parity*a.phase else a.phase) a.period)).prod

/-- Direct sum over all odd tuples of frequency indices. No orthogonality
or diagonal/sum congruence is assumed in this enumeration. -/
def twiceOdd : List (Axis K) → K → K → K
  | [], s, v => if s = -1 then 2*v else 0
  | a::xs,s,v => sumTo (fun j => twiceOdd xs (s*a.parity^j) (v*a.phase^j)) a.period

omit [DecidableEq K] in
private theorem sign_pow {s : K} (h : s=1 ∨ s= -1) (n : Nat) : s^n=1 ∨ s^n= -1 := by
  induction n with
  | zero => exact .inl (Semiring.pow_zero _)
  | succ n ih => rw [Semiring.pow_succ]; rcases h with h|h <;> rcases ih with e|e <;> grind

theorem twiceOdd_evaluation (xs : List (Axis K)) (s v : K)
    (hs : s=1 ∨ s= -1) (parity : ∀ a ∈ xs, a.parity=1 ∨ a.parity= -1) :
    twiceOdd xs s v = v*(moment xs false-s*moment xs true) := by
  induction xs generalizing s v with
  | nil =>
    simp only [twiceOdd,moment,List.map_nil,List.prod_nil]
    split <;> grind
  | cons a xs ih =>
    have ha := parity a (by simp)
    have tail := fun z (hz : z ∈ xs) => parity z (by simp [hz])
    have hpow (j : Nat) : s*a.parity^j=1 ∨ s*a.parity^j= -1 := by
      rcases sign_pow ha j with h|h <;> rcases hs with h'|h' <;> grind
    have term (j : Nat) := ih (s*a.parity^j) (v*a.phase^j) (hpow j) tail
    have eq (j : Nat) : twiceOdd xs (s*a.parity^j) (v*a.phase^j) =
        (v*moment xs false)*a.phase^j-(v*s*moment xs true)*(a.parity*a.phase)^j := by
      rw [term, CommSemiring.mul_pow]; grind
    change sumTo _ a.period=_
    rw [sum_congr eq,geom_linear]
    simp only [moment,List.map_cons,List.prod_cons,Bool.false_eq_true,↓reduceIte]
    grind

def matchMass (xs : List (Axis K)) (twist : Bool) : K :=
  if xs.all (fun a => decide ((if twist then a.parity*a.phase else a.phase)=1)) then
    ((xs.map Axis.period).prod : Nat) else 0

theorem moment_is_match (xs : List (Axis K)) (twist : Bool)
    (roots : ∀ a ∈ xs, (if twist then a.parity*a.phase else a.phase)^a.period=1) :
    moment xs twist = matchMass xs twist := by
  induction xs with
  | nil => simp [moment,matchMass,Semiring.natCast_one,List.prod_nil]
  | cons a xs ih =>
    have h := geom_root (roots a (by simp))
    have tail := ih (fun c hc => roots c (by simp [hc]))
    change geom _ _*moment xs twist=_
    rw [h,tail]
    simp [matchMass,List.prod_cons,Semiring.natCast_mul]
    split <;> split <;> simp_all <;> grind

theorem odd_character_orthogonality (xs : List (Axis K))
    (signs : ∀ a ∈ xs, a.parity=1 ∨ a.parity= -1)
    (roots : ∀ t : Bool, ∀ a ∈ xs, (if t then a.parity*a.phase else a.phase)^a.period=1) :
    twiceOdd xs 1 1 = matchMass xs false - matchMass xs true := by
  rw [twiceOdd_evaluation xs 1 1 (.inl rfl) signs,
    moment_is_match xs false (roots false),moment_is_match xs true (roots true)]
  grind

def totient (N : Nat) := (List.range N).countP (fun r => decide (Nat.Coprime r N))

/-- A cyclic presentation is used only for residue equality and its cardinality.
Orthogonality of the character sums is derived from the cyclic sums above. -/
theorem odd_modulus (N n m : Nat) (xs : List (Axis K))
    (signs : ∀ a ∈ xs, a.parity=1 ∨ a.parity= -1)
    (roots : ∀ t : Bool, ∀ a ∈ xs, (if t then a.parity*a.phase else a.phase)^a.period=1)
    (order : (xs.map Axis.period).prod=totient N)
    (coordinates : Nat.Coprime n N → Nat.Coprime m N → ∀ t : Bool,
      (xs.all (fun a => decide ((if t then a.parity*a.phase else a.phase)=1))=true) ↔
      (if t then N ∣ n+m else n%N=m%N)) :
    (if Nat.Coprime n N ∧ Nat.Coprime m N then twiceOdd xs 1 1 else 0) =
      if Nat.Coprime n N ∧ Nat.Coprime m N then
        (if n%N=m%N then (totient N:K) else 0) - (if N ∣ n+m then (totient N:K) else 0)
      else 0 := by
  by_cases h : Nat.Coprime n N ∧ Nat.Coprime m N
  · rw [ite_eq_left h,ite_eq_left h,odd_character_orthogonality xs signs roots]
    have a := coordinates h.1 h.2 false
    have b := coordinates h.1 h.2 true
    simp only [Bool.false_eq_true,↓reduceIte] at a b
    simp only [matchMass, Bool.false_eq_true, ↓reduceIte, a, b, order]
  · rw [ite_eq_right h,ite_eq_right h]

end LiLiu.Fourier
