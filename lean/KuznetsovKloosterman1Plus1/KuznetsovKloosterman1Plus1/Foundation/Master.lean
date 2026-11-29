import KuznetsovKloosterman1Plus1.Foundation.KloostermanBlock
import KuznetsovKloosterman1Plus1.Foundation.Singular

namespace Dispersion
open Std Lean.Grind TrackQ
attribute [local instance] Semiring.natCast

def verifiedLimit : Nat := 4 * 10^18

def GoldbachPair (N : Nat) := ∃ p q, TruePrime p ∧ TruePrime q ∧ N = p+q

/-- Executable finite verification predicate. The proof below supplies the
first 64 integers as a small independent kernel check. -/
def FiniteChecked (Y : Nat) :=
  ∀ n : Fin (Y+1), 4 ≤ n.val → 2 ∣ n.val →
    ∃ p : Fin (n.val+1), TruePrime p.val ∧ TruePrime (n.val-p.val)

instance (Y : Nat) : Decidable (FiniteChecked Y) := by
  unfold FiniteChecked
  infer_instance

theorem finite_checked_to_pairs {Y : Nat} (h : FiniteChecked Y) {N : Nat}
    (lo : 4 ≤ N) (hi : N ≤ Y) (even : 2 ∣ N) : GoldbachPair N := by
  obtain ⟨p,hp,hq⟩ := h ⟨N,by omega⟩ lo even
  dsimp at p hp hq
  have hp' := p.isLt
  exact ⟨p,N-p,hp,hq,by omega⟩

theorem kernel_checked_through_64 : FiniteChecked 64 := by decide +kernel

/-- All quantities are at one specified N. The error allowances use the same
units as representation. The tag and cutoffs select the actual finite sums. -/
structure TailData (R : Type) [Field R] where
  profile : DeltaProfile R
  w : Nat → R
  W : R
  U : Nat
  V : Nat
  blocks : Nat
  tag : Nat → Nat
  pole : Nat → R
  integral : R
  Q : R
  epsilon : R
  z1 : R
  z2 : R
  localTerm : R
  poleCost : R
  z1Cost : R
  z2Cost : R
  localCost : R
  typeICost : R

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

def price (d : TailData R) (N j : Nat) : R :=
  d.epsilon*d.Q*block N d.tag j (fun _ => 1)

def smallBlock (l : PrimeLog R) (d : TailData R) (N : Nat) :=
  block N d.tag 0 (fun q => physical d.profile l d.w (vonMangoldt l.L) N q - d.pole q)

noncomputable def klBlock (l : PrimeLog R) (d : TailData R) (N j : Nat) :=
  block N d.tag j (fun q => klTypeII d.profile l d.w d.U d.V N q - d.pole q)

/-- Effective two-sided M22 on the exact Kloosterman geometric side, including poles,
non-units, zero Fourier residues and composite moduli. -/
def M22 (l : PrimeLog R) (d : TailData R) (N : Nat) : Prop :=
  ∀ i < d.blocks, -price d N (i+1) ≤ klBlock l d N (i+1) ∧ klBlock l d N (i+1) ≤ price d N (i+1)

/-- Values of upstream estimates, including the small-modulus double-zero term.
No estimate directly assumes a lower bound for the representation mass. -/
structure Upstream (l : PrimeLog R) (C : TwinProduct R) (d : TailData R) (N : Nat) : Prop where
  tags : ∀ q ≤ N, d.tag q ≤ d.blocks
  normalized : normal d.profile N ≠ 0
  weight : ∀ a ≤ N, 0 ≤ d.w a ∧ d.w a ≤ d.W
  integralPos : 0 < d.integral
  pole : (N:R)*d.integral*singularSeries C N - d.poleCost ≤ sum (N+1) d.pole
  smallIdentity : smallBlock l d N = d.z2 - 2*d.z1 + d.localTerm
  mixed : d.z1 ≤ d.z1Cost
  doubleZero : -d.z2Cost ≤ d.z2
  localLower : -d.localCost ≤ d.localTerm
  typeILower : -d.typeICost ≤ sum d.blocks (fun i =>
    block N d.tag (i+1) (physical d.profile l d.w (typeI l d.U d.V) N))

/-- Numeric overlap with the published finite interval. A qualitative o(1)
by itself gives no value at its first unverified even integer. -/
def EffectiveMargin (l : PrimeLog R) (C : TwinProduct R) (d : TailData R) (N : Nat) : Prop :=
  stripCap l d.W N + d.poleCost + 2*d.z1Cost + d.z2Cost + d.localCost + d.typeICost +
    sum d.blocks (fun i => price d N (i+1)) < (N:R)*d.integral*(2*C.value)

omit [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem representation_with_kl [IsCharP R 0] (l : PrimeLog R) (d : TailData R) (N : Nat)
    (tags : ∀ q ≤ N, d.tag q ≤ d.blocks) (norm : normal d.profile N ≠ 0) :
    representation l d.w N = sum (N+1) d.pole + smallBlock l d N +
      sum d.blocks (fun i => block N d.tag (i+1) (physical d.profile l d.w (typeI l d.U d.V) N)) +
      sum d.blocks (fun i => klBlock l d N (i+1)) := by
  rw [master_identity d.profile l d.w d.pole d.U d.V d.blocks N d.tag tags norm]
  simp only [centered_kloosterman, klBlock, smallBlock]

/-- The exact one-sided signed threshold that suffices with this stripping cap. -/
theorem signed_threshold [IsCharP R 0] (l : PrimeLog R) (d : TailData R) (N : Nat)
    (tags : ∀ q ≤ N, d.tag q ≤ d.blocks) (norm : normal d.profile N ≠ 0) :
    stripCap l d.W N < representation l d.w N ↔
      stripCap l d.W N - sum (N+1) d.pole - smallBlock l d N -
        sum d.blocks (fun i => block N d.tag (i+1) (physical d.profile l d.w (typeI l d.U d.V) N)) <
        sum d.blocks (fun i => klBlock l d N (i+1)) := by
  rw [representation_with_kl l d N tags norm]
  grind

theorem tail_strips [IsCharP R 0] (l : PrimeLog R) (C : TwinProduct R) (d : TailData R)
    {N : Nat} (even : 2 ∣ N) (h : Upstream l C d N) (room : EffectiveMargin l C d N) (m22 : M22 l d N) :
    stripCap l d.W N < representation l d.w N := by
  have hprice : (0:R) ≤ sum d.blocks (fun i => price d N (i+1) + klBlock l d N (i+1)) := by
    apply sum_nonneg
    intro i hi
    have := (m22 i hi).1
    grind
  rw [sum_add] at hprice
  have main := OrderedRing.mul_le_mul_of_nonneg_left (singular_series_positive C N even).2
    (OrderedRing.mul_nonneg (OrderedRing.natCast_nonneg (R := R) (a := N)) (Std.le_of_lt h.integralPos))
  have pole := h.pole
  have mix := h.mixed
  have zz := h.doubleZero
  have localErr := h.localLower
  have ti := h.typeILower
  rw [representation_with_kl l d N h.tags h.normalized, h.smallIdentity]
  unfold EffectiveMargin at room
  grind

theorem typeII_kloosterman_bound_implies_strong_goldbach_1plus1 [IsCharP R 0]
    (l : PrimeLog R) (C : TwinProduct R) (data : Nat → TailData R)
    (finite : ∀ N, 4 ≤ N → N ≤ verifiedLimit → 2 ∣ N → GoldbachPair N)
    (up : ∀ N, verifiedLimit < N → 2 ∣ N → Upstream l C (data N) N)
    (effective : ∀ N, verifiedLimit < N → 2 ∣ N → EffectiveMargin l C (data N) N)
    (typeIIEstimate : ∀ N, verifiedLimit < N → 2 ∣ N → M22 l (data N) N) :
    ∀ N, 4 ≤ N → 2 ∣ N → ∃ p q, TruePrime p ∧ TruePrime q ∧ N = p+q := by
  intro N hN even
  by_cases hfin : N ≤ verifiedLimit
  · exact finite N hN hfin even
  · have big : verifiedLimit < N := by omega
    have six : 6 ≤ N := by unfold verifiedLimit at big; omega
    have h := up N big even
    have mass := tail_strips l C (data N) even h (effective N big even) (typeIIEstimate N big even)
    obtain ⟨p,q,hp,hq,_,_,eqn⟩ :=
      vonMangoldt_to_true_primes_1plus1 l (data N).w (data N).W six even h.weight mass
    exact ⟨p,q,hp,hq,eqn⟩

end Dispersion
