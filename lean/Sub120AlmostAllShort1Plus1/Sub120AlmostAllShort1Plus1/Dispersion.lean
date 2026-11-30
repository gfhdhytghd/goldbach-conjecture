import Sub120AlmostAllShort1Plus1.Wheel.Finite

namespace Sub120AlmostAllShort1Plus1.Dispersion
open Std Lean.Grind Wheel
attribute [local instance] Semiring.natCast
variable {K : Type} [Field K]

/-- Telescoping identity for the complete cycle, including a trivial cycle. -/
theorem geometric (z : K) (n : Nat) :
    (z-1)*sumOn (List.range n) (fun j => z^j) = z^n-1 := by
  induction n with
  | zero => simp [Semiring.pow_zero]; grind
  | succ n ih => rw [List.range_succ,sappend,scons,snil,Semiring.pow_succ]; grind

theorem cyclic_orthogonality [DecidableEq K] (z : K) (n : Nat) (period : z^n=1) :
    sumOn (List.range n) (fun j => z^j) = if z=1 then (n:K) else 0 := by
  by_cases same : z=1
  · subst z
    have pow1 (j : Nat) : (1:K)^j = 1 := by
      induction j with
      | zero => simp [Semiring.pow_zero]
      | succ j ih => simp [Semiring.pow_succ,ih,Semiring.one_mul]
    rw [scongr (fun j _ => pow1 j),sconst]; simp [Semiring.mul_one]
  · simp only [same,ite_false]
    have zero := geometric z n
    rw [period] at zero
    have split := Field.of_mul_eq_zero (show (z-1)*sumOn (List.range n) (fun j => z^j)=0 by grind)
    rcases split with h | h
    · exfalso; apply same; grind
    · exact h

/-- Translation proof on a complete finite dual group. Its input is a
permutation induced by multiplying the characters by one separating character. -/
theorem translation_orthogonality {α : Type} (chars : List α) (weight : α → K)
    (translate : α → α) (perm : (chars.map translate).Perm chars)
    {phase : K} (sep : phase ≠ 1) (mult : ∀ c∈chars, weight (translate c) = phase*weight c) :
    sumOn chars weight = 0 := by
  have same := sperm perm weight
  rw [smap,scongr mult,smul] at same
  rcases Field.of_mul_eq_zero (show (phase-1)*sumOn chars weight=0 by grind) with h|h
  · exfalso; apply sep; grind
  · exact h

/-- The dual kernel on an explicitly cyclically presented finite group is the
product of its cyclic geometric sums. This includes the empty presentation. -/
def dualKernel : List (K × Nat) → K
  | [] => 1
  | (z,n)::xs => sumOn (List.range n) (fun j => z^j) * dualKernel xs

theorem complete_dual [DecidableEq K] (xs : List (K × Nat))
    (period : ∀ x ∈ xs, x.1^x.2=1) :
    dualKernel xs = if xs.all (fun x => decide (x.1=1)) then
      (((xs.map Prod.snd).prod:Nat):K) else (0:K) := by
  induction xs with
  | nil => simp [dualKernel,Semiring.natCast_one]
  | cons x xs ih =>
    rcases x with ⟨z,n⟩
    have hz := period (z,n) (by simp)
    have ht := ih (fun x hx => period x (by simp [hx]))
    rw [dualKernel,cyclic_orthogonality z n hz,ht]
    by_cases h : z=1 <;> cases e : xs.all (fun x => decide (x.1=1)) <;>
      simp [h,e,Semiring.natCast_mul] <;> grind

/-- Quadratic expansion for arbitrary coefficient pairs. Conjugation can be
incorporated into the second coefficient and the second evaluation. -/
theorem gram_expansion {α β : Type} (chars : List α) (xs : List β)
    (v w : α → β → K) :
    sumOn chars (fun c => sumOn xs (v c) * sumOn xs (w c)) =
    sumOn xs (fun x => sumOn xs (fun y => sumOn chars (fun c => v c x*w c y))) := by
  calc
    _ = sumOn chars (fun c => sumOn xs (fun x => sumOn xs (fun y => v c x*w c y))) := by
      apply scongr; intro c _
      rw [scongr (fun x (_ : x ∈ xs) => smul xs (v c x) (w c))]
      rw [scongr (fun x (_ : x ∈ xs) => CommSemiring.mul_comm (v c x) (sumOn xs (w c))),smul]
      exact CommSemiring.mul_comm ..
    _ = sumOn xs (fun x => sumOn chars (fun c => sumOn xs (fun y => v c x*w c y))) := sswap ..
    _ = _ := scongr (fun x _ => sswap ..)

/-- Full finite Fourier pairing on a list of distinct residue classes.
The second character table can be the conjugate of the first. Orthogonality
away from the diagonal is deduced by a separating character translation. -/
theorem finite_fourier_energy {α β : Type} [DecidableEq β] (chars : List α) (xs : List β)
    (nd : xs.Nodup) (v w : α → β → K) (f g : β → K)
    (diag : ∀ x∈xs, ∀ c∈chars, v c x*w c x=1)
    (sep : ∀ x∈xs, ∀ y∈xs, x≠y → ∃ (tr : α → α) (z : K),
      (chars.map tr).Perm chars ∧ z≠1 ∧ ∀ c∈chars, v (tr c) x*w (tr c) y=z*(v c x*w c y)) :
    sumOn chars (fun c => sumOn xs (fun x => f x*v c x)*sumOn xs (fun y => g y*w c y)) =
      (chars.length:K)*sumOn xs (fun x => f x*g x) := by
  rw [gram_expansion,← smul]
  apply scongr; intro x hx
  have kernel (y : β) (hy : y∈xs) : sumOn chars (fun c => f x*v c x*(g y*w c y)) =
      if x=y then (chars.length:K)*(f x*g x) else 0 := by
    rw [scongr (g:=fun c => (f x*g y)*(v c x*w c y)) (fun _ _ => by grind only),smul]
    by_cases eq : x=y
    · subst y; rw [scongr (diag x hx),sconst]; simp; grind only
    · obtain ⟨tr,z,per,apart,rule⟩ := sep x hx y hy eq
      have zero := translation_orthogonality chars (fun c => v c x*w c y) tr per apart rule
      rw [zero]; simp [eq,Semiring.mul_zero]
  rw [scongr kernel]
  have pt := spoint (K:=K) xs nd x (fun _ => (chars.length:K)*(f x*g x))
  simpa [hx] using pt

/-- Modular inverses are witnessed by exact Bezout equations, including q=1. -/
theorem residue_determinant (q m n b c k l h j : Int)
    (mb : m*b=1+q*h) (nc : n*c=1+q*j) :
    (k*b)%q=(l*c)%q ↔ q ∣ k*n-l*m := by
  rw [Int.emod_eq_emod_iff_emod_sub_eq_zero,← Int.dvd_iff_emod_eq_zero]
  constructor
  · rintro ⟨v,hv⟩
    refine ⟨m*n*v-k*n*h+l*m*j,?_⟩
    have h₁ := congrArg (fun x => x*(k*n)) mb
    have h₂ := congrArg (fun x => x*(l*m)) nc
    have h₃ := congrArg (fun x => x*(m*n)) hv
    grind only
  · rintro ⟨v,hv⟩
    refine ⟨b*c*v-k*b*j+l*c*h,?_⟩
    have h₁ := congrArg (fun x => x*(l*c)) mb
    have h₂ := congrArg (fun x => x*(k*b)) nc
    have h₃ := congrArg (fun x => x*(b*c)) hv
    grind only

/-- One integer parameter for every point with a fixed reduced determinant.
Successive points differ by (v,u), so this treats off-diagonals as well. -/
theorem determinant_fibre (u v A B n k h : Int) (bez : A*u+B*v=1) :
    u*n-v*k=h ↔ ∃ j, n=A*h+v*j ∧ k= -B*h+u*j := by
  constructor
  · intro det
    refine ⟨B*n+A*k,?_,?_⟩
    · have h₁ := congrArg (fun x => x*n) bez
      have h₂ := congrArg (fun x => x*A) det
      grind only
    · have h₁ := congrArg (fun x => x*k) bez
      have h₂ := congrArg (fun x => x*B) det
      grind only
  · rintro ⟨j,rfl,rfl⟩
    have h₁ := congrArg (fun x => x*h) bez
    grind only

theorem collinear (u v A B n k : Int) (bez : A*u+B*v=1) :
    u*n=v*k ↔ ∃ j, n=v*j ∧ k=u*j := by
  have eq : u*n=v*k ↔ u*n-v*k=0 := by omega
  rw [eq]
  simpa using determinant_fibre u v A B n k 0 bez

/-- If gcd(k,m)=g and g is a unit modulo q, g divides the quotient j. -/
theorem quotient_divisibility (u v g n k q j A B : Int)
    (bez : A*q+B*g=1) (det : (g*u)*n-(g*v)*k=q*j) : g ∣ j := by
  refine ⟨A*(u*n-v*k)+B*j,?_⟩
  have h₁ := congrArg (fun x => x*j) bez
  have h₂ := congrArg (fun x => x*A) det
  grind only

/-- All solutions in one half-open segment of length M≤g*v use at most g
successive indices after the first nonnegative shift into that segment. -/
theorem fibre_index {M v g offset j : Nat} (width : M ≤ g*v)
    (inBox : offset+j*v < M) : j < g := by
  apply Classical.byContradiction
  intro h
  have bound := Nat.mul_le_mul_right v (show g ≤ j by omega)
  omega

theorem fibre_count (ns : List Nat) (nd : ns.Nodup) (start offset v M g : Nat)
    (width : M≤g*v) (param : ∀ n∈ns, ∃ j, n=start+offset+j*v ∧ offset+j*v<M) :
    ns.length≤g := by
  have sub : ns ⊆ (List.range g).map (fun j => start+offset+j*v) := by
    intro n hn
    obtain ⟨j,eq,inside⟩ := param n hn
    exact List.mem_map.mpr ⟨j,List.mem_range.mpr (fibre_index width inside),eq.symm⟩
  simpa using nd.length_le_of_subset sub

theorem determinant_quotient_count (js : List Int) (nd : js.Nodup) (g : Int) (H : Nat)
    (param : ∀ j∈js, ∃ z : Int, j=g*z ∧ -(H:Int)≤z ∧ z≤(H:Int)) :
    js.length ≤ 2*H+1 := by
  have sub : js ⊆ (List.range (2*H+1)).map (fun (i:Nat) => g*((i:Int)-(H:Int))) := by
    intro j hj
    obtain ⟨z,eq,lo,hi⟩ := param j hj
    have id : (((z+(H:Int)).toNat:Nat):Int)=z+(H:Int) := Int.toNat_of_nonneg (by omega)
    refine List.mem_map.mpr ⟨(z+(H:Int)).toNat,List.mem_range.mpr (by omega),?_⟩
    rw [id,show z+(H:Int)-(H:Int)=z by omega,eq]
  simpa using nd.length_le_of_subset sub

theorem typeI_slack (a m : Rat) :
    (-a<0 ∧ 2*m-1-a<0) ↔ (0<a ∧ m<(1+a)/2) := by grind

theorem sieve_level (a u s : Rat) :
    u+s<(1+a)/2 ↔ u<(1+a)/2-s := by grind

theorem balanced_level {a s : Rat} (pos : 0<a) (rough : a≤s) :
    (1+a)/2-1/2<s := by grind

end Sub120AlmostAllShort1Plus1.Dispersion
