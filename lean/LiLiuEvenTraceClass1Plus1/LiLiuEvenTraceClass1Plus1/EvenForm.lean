import LiLiuEvenTraceClass1Plus1.Nuclear

namespace Window.Even
open Std Lean.Grind
attribute [local instance] Semiring.natCast

def EvenTail {H I R : Type} (tail : H→I→R) (reflection : I→I) (f : H) :=
  ∀ x, tail f x = tail f (reflection x)

theorem even_endpoints {H I R : Type} [Zero R] {tail : H→I→R} {reflection : I→I}
    {f : H} {a b : I} (hf : EvenTail tail reflection f) (swaps : reflection a=b)
    (boundary : tail f b=0) : tail f a=0 := by rw [hf a,swaps,boundary]

variable {R : Type} [Field R]

/-- The energy normal equation is the weak mixed boundary problem in the manuscript. -/
structure EnergySpace (H I : Type) (R : Type) [Field R] where
  tail : H→I→R
  reflection : I→I
  energy : H→H→R
  symmetric : ∀ x y, energy x y=energy y x
  definite : ∀ x y, energy x x-energy x y-energy y x+energy y y=0 → x=y
  solve : ∀ f, ∃ v, EvenTail tail reflection v ∧
    ∀ z, EvenTail tail reflection z → energy v z=energy f z

namespace EnergySpace
variable {H I : Type} (E : EnergySpace H I R)

noncomputable def project (f : H) : H := (E.solve f).choose

theorem normal (f : H) : EvenTail E.tail E.reflection (E.project f) ∧
    ∀ z, EvenTail E.tail E.reflection z → E.energy (E.project f) z=E.energy f z :=
  (E.solve f).choose_spec

theorem unique (f v : H) (even : EvenTail E.tail E.reflection v)
    (weak : ∀ z, EvenTail E.tail E.reflection z → E.energy v z=E.energy f z) :
    E.project f=v := by
  have h := E.normal f
  apply E.definite
  have a := h.2 (E.project f) h.1
  have b := h.2 v even
  have c := weak (E.project f) h.1
  have d := weak v even
  grind only

theorem fixed_iff (f : H) : E.project f=f ↔ EvenTail E.tail E.reflection f := by
  constructor
  · intro h; simpa [h] using (E.normal f).1
  · intro h; exact E.unique f f h (by intros; rfl)

theorem idempotent (f : H) : E.project (E.project f)=E.project f :=
  (E.fixed_iff _).mpr (E.normal f).1

theorem selfadjoint (x y : H) : E.energy (E.project x) y=E.energy x (E.project y) := by
  have hx := (E.normal x).2 _ (E.normal y).1
  have hy := (E.normal y).2 _ (E.normal x).1
  rw [E.symmetric (E.project y) (E.project x), E.symmetric y (E.project x)] at hy
  exact hy.symm.trans hx

theorem compression (T : H→H) {f : H} (even : EvenTail E.tail E.reflection f) :
    E.energy (E.project (T (E.project f))) f=E.energy (T f) f := by
  rw [(E.fixed_iff f).mpr even]
  exact (E.normal (T f)).2 f even
end EnergySpace
variable [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

def paired {I : Type} (xs : List I) (w F : I→R) (ref : I→I) :=
  totalOn xs fun i => w i*F i*F (ref i)

def gram {I : Type} (xs : List I) (w F : I→R) := totalOn xs fun i => w i*(F i)^2

theorem psd {I : Type} (xs : List I) (w F : I→R) (pos : ∀ i∈xs, 0≤w i) : 0≤gram xs w F :=
  sum_nonnegative xs fun i hi => OrderedRing.mul_nonneg (pos i hi) OrderedRing.sq_nonneg

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem even_pairing {I : Type} (xs : List I) (w F : I→R) (ref : I→I)
    (even : ∀ i, F i=F (ref i)) : paired xs w F ref=gram xs w F := by
  unfold paired gram totalOn
  apply congrArg List.sum
  apply List.map_congr_left
  intro i _
  rw [←even i]
  grind only

theorem difference_psd {I : Type} (xs ys : List I) (c d F : I→R) (ref : I→I)
    (even : ∀ i, F i=F (ref i)) (cp : ∀ i∈xs, 0≤c i) (dp : ∀ i∈ys, 0≤d i) :
    paired xs c F ref - paired ys d F ref = gram xs c F - gram ys d F ∧
    0≤gram xs c F ∧ 0≤gram ys d F ∧ gram xs c F-gram ys d F≤gram xs c F := by
  rw [even_pairing xs c F ref even,even_pairing ys d F ref even]
  have hc := psd xs c F cp
  have hd := psd ys d F dp
  grind only

/-- Variational supremum including the empty positive spectrum. -/
structure PositiveTop {U : Type} (q : U→R) (t : R) : Prop where
  nonneg : 0≤t
  upper : ∀ x, q x≤t
  least : ∀ b, 0≤b → (∀ x, q x≤b) → t≤b

theorem zero_sieve_top {U : Type} (c d : U→R) {a t : R}
    (hc : PositiveTop c a) (hd : ∀ x, 0≤d x) (ht : PositiveTop (fun x => c x-d x) t) : t≤a := by
  apply ht.least a hc.nonneg
  intro x
  have := hc.upper x
  have := hd x
  grind only

theorem open_prime_extraction (N : Nat) (even : 2∣N) (logs phi : Nat→R)
    {L c S Q top err eps : R} (logRange : ∀ p, Nat.Prime p → p≤N → 0≤logs p ∧ logs p≤L)
    (weights : ∀ p, 0≤phi p ∧ phi p≤1)
    (identity : weightedNumerator N (N/6) logs phi=(N:R)*(c*S-err))
    (rayleigh : err≤top*Q) (contraction : top*Q≤(1-eps)*c*S)
    (budget : ((2*((N.sqrt+1)*(N.log2+1)):Nat):R)*L^2 < (N:R)*(eps*c*S)) :
    ∃ p q, Nat.Prime p ∧ Nat.Prime q ∧ p+q=N ∧ N<3*p ∧ 3*p<2*N ∧
      N<3*q ∧ 3*q<2*N ∧ Nat.Coprime p N ∧ Nat.Coprime q N := by
  have npos := OrderedRing.natCast_nonneg (R:=R) (a:=N)
  have margin := OrderedRing.mul_le_mul_of_nonneg_left (show eps*c*S≤c*S-top*Q by grind only) npos
  obtain ⟨p,q,pp,pq,add,center,cp,cq⟩ := actual_centered_goldbach N (N/6) logs phi logRange
    weights identity rayleigh (Std.lt_of_lt_of_le budget margin)
  obtain ⟨k,hk⟩ := even
  unfold Centered at center
  have bound : N≤3*p ∧ 3*p≤2*N := by omega
  have noend (r : Nat) (pr : Nat.Prime r) (cr : Nat.Coprime r N) : 3*r≠N := by
    intro eq
    have d : r∣N := ⟨3,by omega⟩
    have e := cr.eq_one_of_dvd d
    have := pr.1
    omega
  have hp := noend p pp cp
  have hq := noend q pq cq
  exact ⟨p,q,pp,pq,add,by omega,by omega,by omega,by omega,cp,cq⟩
end Window.Even
