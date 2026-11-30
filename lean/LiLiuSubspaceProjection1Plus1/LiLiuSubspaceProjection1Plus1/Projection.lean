import LiLiuSubspaceProjection1Plus1.Extraction

namespace Window
open Std Lean.Grind
attribute [local instance] Semiring.natCast

def mask {X V : Type} [Zero V] (win : X → Bool) (f : X → V) (x : X) : V :=
  if win x then f x else 0

theorem support_fixed {X V : Type} [Zero V] {win : X → Bool} {f : X → V}
    (h : ∀ x, win x=false → f x=0) : mask win f=f := by
  funext x
  cases e : win x <;> simp [mask,e,h x]

/-- Off-window differential locality for the two terms phi/2 and -u phi'. -/
theorem preimage_support {X R : Type} [Field R] {win : X → Bool}
    {phi derivative variableAt factor : X → R}
    (outside : ∀ x, win x=false → phi x=0 ∧ derivative x=0) :
    mask win (fun x => factor x*(phi x/2-variableAt x*derivative x)) =
    fun x => factor x*(phi x/2-variableAt x*derivative x) := by
  apply support_fixed
  intro x hx
  obtain ⟨a,b⟩ := outside x hx
  rw [a,b]
  grind

theorem compression_form {V R : Type} (P T : V→V) (inner : V→V→R)
    (adjoint : ∀ u v, inner (P u) v=inner u (P v)) {f : V} (supported : P f=f) :
    inner (P (T (P f))) f=inner (T f) f := by rw [supported,adjoint,supported]

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

theorem no_period {N x y a b h : R} (_hn : 0<N) (hx : x<N) (hy : y<N)
    (ha : 0≤a) (hb : 0≤b) (ax : a≤x) (byy : b≤y) (period : N≤h) :
    b≠a+h ∧ a≠b+h ∧ (2*N≤h → a+b≠h) := by grind

theorem window_no_period {N x y a b : R} {k : Nat} (hn : 0<N)
    (hx : 3*x≤2*N) (hy : 3*y≤2*N) (ha : 0≤a) (hb : 0≤b)
    (ax : a≤x) (byy : b≤y) (hk : 1≤k) :
    b≠a+(k:R)*N ∧ a≠b+(k:R)*N ∧ (2≤k → a+b≠(k:R)*N) := by
  have one := OrderedRing.natCast_le_natCast_of_le (R:=R) _ _ hk
  have hper := OrderedRing.mul_le_mul_of_nonneg_right one (Std.le_of_lt hn)
  have z := no_period hn (show x<N by grind) (show y<N by grind) ha hb ax byy
    (show N≤(k:R)*N by grind)
  refine ⟨z.1,z.2.1,fun h => z.2.2 ?_⟩
  have two := OrderedRing.natCast_le_natCast_of_le (R:=R) _ _ h
  have := OrderedRing.mul_le_mul_of_nonneg_right two (Std.le_of_lt hn)
  grind

theorem box_no_period {Y N x y a b : R} {k : Nat} (hy0 : 0<Y) (hn : Y<N)
    (hx : 9*x≤7*Y) (hy : 9*y≤7*Y) (ha : 0≤a) (hb : 0≤b)
    (ax : a≤x) (byy : b≤y) (hk : 1≤k) :
    b≠a+(k:R)*N ∧ a≠b+(k:R)*N ∧ (2≤k → a+b≠(k:R)*N) := by
  have one := OrderedRing.natCast_le_natCast_of_le (R:=R) _ _ hk
  have hn0 : 0<N := by grind
  have hper := OrderedRing.mul_le_mul_of_nonneg_right one (Std.le_of_lt hn0)
  have z := no_period hn0 (show x<N by grind) (show y<N by grind) ha hb ax byy
    (show N≤(k:R)*N by grind)
  refine ⟨z.1,z.2.1,fun h => z.2.2 ?_⟩
  have two := OrderedRing.natCast_le_natCast_of_le (R:=R) _ _ h
  have := OrderedRing.mul_le_mul_of_nonneg_right two (Std.le_of_lt hn0)
  grind

theorem common_box {Y N x : R} (range : Y<N ∧ 6*N≤7*Y)
    (win : N≤3*x ∧ 3*x≤2*N) : Y≤3*x ∧ 9*x≤7*Y := by grind

theorem four_ratios_insufficient : (7/6:Rat)^4<2 := by decide +kernel
theorem five_ratios_suffice : (2:Rat)<(7/6:Rat)^5 := by decide +kernel

theorem dyadic_cover {Y N : R} (positive : 0<Y) (dyad : Y<N ∧ N≤2*Y) :
    ∃ j : Nat, j<5 ∧ (7/6:R)^j*Y<N ∧ N≤(7/6:R)^(j+1)*Y := by
  by_cases h1 : N≤(7/6:R)^1*Y
  · exact ⟨0,by decide,by grind,h1⟩
  by_cases h2 : N≤(7/6:R)^2*Y
  · exact ⟨1,by decide,by grind,h2⟩
  by_cases h3 : N≤(7/6:R)^3*Y
  · exact ⟨2,by decide,by grind,h3⟩
  by_cases h4 : N≤(7/6:R)^4*Y
  · exact ⟨3,by decide,by grind,h4⟩
  exact ⟨4,by decide,by grind,by grind⟩

theorem liu_probes_project_to_zero {N x : R} (hn : 0<N)
    (win : N≤3*x ∧ 3*x≤2*N) : ¬(10*x≤N) ∧ ¬(4*N≤5*x) := by grind

/-- Exact pointwise enclosure obtained from two monotone quantities. -/
theorem monotone_rectangle {aL a aU iL i iU s : R}
    (ha : aL≤a ∧ a≤aU) (hi : iL≤i ∧ i≤iU) (hs : 0≤s) :
    aL-s*iU≤a-s*i ∧ a-s*i≤aU-s*iL := by
  have := OrderedRing.mul_le_mul_of_nonneg_left hi.1 hs
  have := OrderedRing.mul_le_mul_of_nonneg_left hi.2 hs
  grind

/-- Both positive pieces lie in [0,B S/2], giving an absolute discrepancy
bound without adding the two upper endpoints. -/
theorem sieve_to_natural {s a model op hs cap : R}
    (hp : 0≤s) (a0 : 0≤a) (i0 : 0≤model)
    (sieve : 2*a≤215*s) (cont : 6*model≤s)
    (square : cap=a-model ∨ cap=model-a) (hsBound : 28*hs≤198*cap)
    (opBound : op≤hs) : op≤hs ∧ hs≤761*s := by grind

/-- The spectral gap must pay for all proper powers at the actual target. -/
theorem variational_to_primes (N H : Nat) (logs phi : Nat→R)
    {L c s Q top err : R}
    (logRange : ∀ p, Nat.Prime p → p≤N → 0≤logs p ∧ logs p≤L)
    (weights : ∀ p, 0≤phi p ∧ phi p≤1)
    (form : weightedNumerator N H logs phi=(N:R)*(c*s-err))
    (rayleigh : err≤top*Q)
    (gap : ((2*((N.sqrt+1)*(N.log2+1)):Nat):R)*L^2 < (N:R)*(c*s-top*Q)) :
    ∃ p q, Nat.Prime p ∧ Nat.Prime q ∧ p+q=N ∧ Centered N H p ∧
      Nat.Coprime p N ∧ Nat.Coprime q N :=
  actual_centered_goldbach N H logs phi logRange weights form rayleigh gap

end Window
