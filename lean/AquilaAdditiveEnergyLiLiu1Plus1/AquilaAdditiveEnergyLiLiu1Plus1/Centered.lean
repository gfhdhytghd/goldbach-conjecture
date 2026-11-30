import AquilaAdditiveEnergyLiLiu1Plus1.Primes

namespace Aquila
open Std Lean.Grind

def CenteredPair (N p q : Nat) : Prop :=
  Nat.Prime p ∧ Nat.Prime q ∧ p+q=N ∧ N<3*p ∧ 3*p<2*N ∧ N<3*q ∧ 3*q<2*N

/-- The two windows are fixed for the whole block. Its small prime cannot
be half of the target, even at the extreme endpoints. -/
theorem central_box {X N p : Nat} (hX : 0<X) (lower : 1023*X≤1024*N)
    (upper : N≤X) (left : 510*X≤1024*p) (right : 1024*p≤511*X) :
    255*N≤512*p ∧ 2*p<N ∧ p+(N-p)=N ∧ N<3*p ∧ 3*p<2*N ∧
    N<3*(N-p) ∧ 3*(N-p)<2*N := by omega

theorem witness_of_box {X N p : Nat} (hX : 0<X) (hn : 1023*X≤1024*N) (nx : N≤X)
    (hp : 510*X≤1024*p) (px : 1024*p≤511*X)
    (first : Nat.Prime p) (second : Nat.Prime (N-p)) : CenteredPair N p (N-p) := by
  obtain ⟨_,_,rest⟩ := central_box hX hn nx hp px
  exact ⟨first,second,rest⟩

theorem four_examples : CenteredPair 22028 10957 11071 ∧ CenteredPair 30030 15013 15017 ∧
    CenteredPair 32768 16249 16519 ∧ CenteredPair 33646 16763 16883 := by
  refine ⟨?_,?_,?_,?_⟩ <;>
    exact ⟨prime_of_trial (by decide +kernel),prime_of_trial (by decide +kernel),by decide +kernel⟩

private theorem some_positive (xs : List Nat) (w : Nat→Rat) (h : 0<(xs.map w).sum) :
    ∃ n∈xs, 0<w n := by
  induction xs with
  | nil => simp at h
  | cons n xs ih =>
    by_cases pos : 0<w n
    · exact ⟨n,by simp,pos⟩
    · simp only [List.map_cons,List.sum_cons] at h
      obtain ⟨p,hp,pw⟩ := ih (by grind)
      exact ⟨p,by simp [hp],pw⟩

/-- Arithmetic weights may include prime powers. After charging all contaminated
slots to the stated budget the residual is supported on ordinary prime pairs. -/
theorem prime_of_margin {N : Nat} (points : List Nat) (good : Nat→Rat)
    {total bad lowerBudget : Rat} (split : total = bad+(points.map good).sum)
    (budget : bad<lowerBudget) (mass : lowerBudget≤total)
    (support : ∀ n∈points, 0<good n → CenteredPair N n (N-n)) :
    ∃ p q, CenteredPair N p q := by
  obtain ⟨p,hp,pos⟩ := some_positive points good (by grind)
  exact ⟨p,N-p,support p hp pos⟩

/-- Unit-free form of the block transfer. r is the prime mass divided by X,
G is the ground mass divided by S, and top is divided by the model top. -/
theorem fixed_drop {r G c m top : Rat}
    (primeFloor : 1/2048≤r) (profile : r≤4*G) (ground : G=c*m)
    (norm : c≤1/3) (m0 : 0≤m) (schur : m≤6300*(1-top)) :
    top ≤ 1-1/17203200 := by
  have := Rat.mul_le_mul_of_nonneg_right norm m0
  grind only

theorem prime_and_drop {N : Nat} (points : List Nat) (w : Nat→Rat)
    {r G c m top : Rat} (mass : r=(points.map w).sum)
    (support : ∀ p∈points, 0<w p → CenteredPair N p (N-p))
    (primeFloor : 1/2048≤r) (profile : r≤4*G) (ground : G=c*m)
    (norm : c≤1/3) (m0 : 0≤m) (schur : m≤6300*(1-top)) :
    (∃ p q, CenteredPair N p q) ∧ top≤1-1/17203200 := by
  obtain ⟨p,hp,pp⟩ := some_positive points w (by grind)
  exact ⟨⟨p,N-p,support p hp pp⟩,fixed_drop primeFloor profile ground norm m0 schur⟩

theorem joint_exception_count (xs : List Nat) (good : Nat→Bool) (failure : Nat→Bool)
    (success : ∀ n∈xs, good n=true → failure n=false) :
    (xs.filter failure).length ≤ (xs.filter (fun n => !good n)).length := by
  induction xs with
  | nil => simp
  | cons n xs ih =>
    have tail := ih (fun m hm => success m (by simp [hm]))
    have hd := success n (by simp)
    cases hf : failure n <;> cases hg : good n <;> simp_all <;> omega

/-- Explicit transfer to the normalized dyadic moment; 200/7 is 1/0.035. -/
theorem normalized_square {h a ray : Rat} (ha : 7/200≤a)
    (habs : -h≤ray ∧ ray≤h) : 49*(ray/a)^2≤40000*h^2 := by
  have a0 : 0<a := by grind
  have eq : ray/a*a=ray := by grind
  have t1 := Rat.mul_nonneg (show 0≤h-ray by grind) (show 0≤h+ray by grind)
  have t2 := Rat.mul_nonneg (show 0≤200*a-7 by grind) (show 0≤200*a+7 by grind)
  have t3 := Rat.mul_nonneg (OrderedRing.sq_nonneg (a:=ray/a)) (show 0≤40000*a^2-49 by grind only)
  have t4 := congrArg (fun x : Rat => x*x) eq
  grind only
end Aquila
