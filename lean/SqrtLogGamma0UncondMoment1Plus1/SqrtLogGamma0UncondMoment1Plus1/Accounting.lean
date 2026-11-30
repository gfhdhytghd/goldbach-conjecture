import SqrtLogGamma0UncondMoment1Plus1.Scales

namespace AP5
open Std Lean.Grind TrackQ Dispersion AH1 AH4 AI2 AO5

/-- Local ordered-factorization counts for 2^k factors at a prime power. -/
def splitting : Nat → Nat → Nat
  | 0, _ => 1
  | k+1, a => sum (a+1) fun j => splitting k j * splitting k (a-j)

private theorem nat_sum_lower (n bound : Nat) (f : Nat → Nat)
    (h : ∀ j < n, bound ≤ f j) : n*bound ≤ sum n f := by
  induction n with
  | zero => simp [sum]
  | succ n ih =>
    have prev := ih (fun i hi => h i (by omega))
    have last := h n (by omega)
    rw [Nat.succ_mul, sum]
    omega

theorem divisor_local_majorant (k a : Nat) : (a+1)^k ≤ splitting k a := by
  induction k generalizing a with
  | zero => simp [splitting]
  | succ k ih =>
    rw [splitting, Nat.pow_succ, Nat.mul_comm]
    apply nat_sum_lower
    intro j hj
    have e : a = j+(a-j) := by omega
    have mul : a+1 ≤ (j+1)*(a-j+1) := by
      generalize he : a-j = m at *
      subst a
      grind only
    have step := Nat.pow_le_pow_left mul k
    rw [Nat.mul_pow] at step
    exact Nat.le_trans step (Nat.mul_le_mul (ih j) (ih (a-j)))

private def inverseIndex (i : Nat) : Rat := ((i+1 : Nat) : Rat)⁻¹

def harmonic (n : Nat) : Rat := sum n inverseIndex

private theorem index_nonnegative (i : Nat) : 0 ≤ inverseIndex i :=
  Rat.le_of_lt (Rat.inv_pos.2 (Rat.natCast_pos.2 (by omega)))

private theorem harmonic_mono {n m : Nat} (h : n ≤ m) : harmonic n ≤ harmonic m := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
  induction k with
  | zero => exact Std.le_refl _
  | succ k ih =>
    change harmonic n ≤ harmonic (n+k) + inverseIndex (n+k)
    have last := index_nonnegative (n+k)
    grind only

/-- Number of ordered (k+1)-tuples of positive integers with product ≤ n. -/
def tuplePrefix : Nat → Nat → Rat
  | 0,n => n
  | k+1,n => sum n fun i => tuplePrefix k (n/(i+1))

/-- Sum of reciprocal products over k positive factors with product ≤ n.
The empty tuple contributes one, including at n=0 as an upper bound. -/
def tupleHarmonic : Nat → Nat → Rat
  | 0,_ => 1
  | k+1,n => sum n fun i => inverseIndex i * tupleHarmonic k (n/(i+1))

private theorem floor_fraction (n i : Nat) :
    ((n/(i+1) : Nat) : Rat) ≤ (n : Rat) * inverseIndex i := by
  have h := (Rat.natCast_le_natCast).2 (Nat.div_mul_le_self n (i+1))
  rw [Rat.natCast_mul] at h
  have nonzero : ((i+1 : Nat) : Rat) ≠ 0 := Rat.ne_of_gt (Rat.natCast_pos.2 (by omega))
  have cancel := Rat.inv_mul_cancel _ nonzero
  apply Rat.le_of_mul_le_mul_right (c := ((i+1 : Nat) : Rat)) _ (Rat.natCast_pos.2 (by omega))
  unfold inverseIndex
  rwa [Rat.mul_assoc, cancel, Rat.mul_one]

/-- Prefix and harmonic divisor majorants with coefficient one. -/
theorem tuple_moments (k n X : Nat) (hn : n ≤ X) :
    tuplePrefix k n ≤ (n : Rat)*(harmonic X)^k ∧ tupleHarmonic k n ≤ (harmonic X)^k := by
  have hx : 0 ≤ harmonic X := sum_nonneg (fun i _ => index_nonnegative i)
  induction k generalizing n with
  | zero => simp [tuplePrefix, tupleHarmonic]
  | succ k ih =>
    have hp : 0 ≤ (harmonic X)^k := Rat.pow_nonneg hx
    have sub (i : Nat) := ih (n/(i+1)) (Nat.le_trans (Nat.div_le_self ..) hn)
    have short := harmonic_mono hn
    constructor
    · have bound (i : Nat) (_ : i < n) :
          tuplePrefix k (n/(i+1)) ≤ ((n:Rat)*(harmonic X)^k)*inverseIndex i := by
        have step := Rat.mul_le_mul_of_nonneg_right (floor_fraction n i) hp
        have prev := (sub i).1
        grind only
      have total := sum_mono bound
      rw [sum_scale] at total
      have last := Rat.mul_le_mul_of_nonneg_left short (Rat.mul_nonneg (Rat.natCast_nonneg (a := n)) hp)
      change tuplePrefix (k+1) n ≤ (n:Rat)*(harmonic X)^k*harmonic n at total
      rw [Rat.pow_succ]
      grind only
    · have total := sum_mono (n := n) (fun i _ =>
        Rat.mul_le_mul_of_nonneg_left (sub i).2 (index_nonnegative i))
      rw [sum_scale_right] at total
      have last := Rat.mul_le_mul_of_nonneg_right short hp
      change tupleHarmonic (k+1) n ≤ harmonic n * (harmonic X)^k at total
      rw [Rat.pow_succ]
      grind only

theorem hybrid_tail_budget (p : Rat) (hp : p ≤ 11/10) :
    3+10*p-2 ≤ 12 ∧ 3+10*p-2 < 13 ∧ (13+1 : Nat) = 14 := by grind only

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

/-- Finite dyadic version of the independent n_0 and j_f counts. -/
theorem divisor_budget (n j : Nat) (A B : Nat → R) (X Y L : R)
    (nonneg : 0 ≤ sum j B) (hX : 0 ≤ X*L^3)
    (left : sum n A ≤ X*L^3) (right : sum j B ≤ Y*L) :
    sum n (fun i => sum j (fun k => A i*B k)) ≤ X*Y*L^4 := by
  simp only [sum_scale, sum_scale_right]
  have a := OrderedRing.mul_le_mul_of_nonneg_right left nonneg
  have b := OrderedRing.mul_le_mul_of_nonneg_left right hX
  grind only

theorem gauss_gcd (q k d : Nat) (h : d ≤ k) : q*d*d ≤ (q*k)*d :=
  Nat.mul_le_mul_right d (Nat.mul_le_mul_left q h)

theorem moderate_prices (θ Θ δ η : Rat) (hΘ : Θ ≤ 13/16)
    (near : Θ-1/256 ≤ θ) (hd : δ ≤ 1/256) (strip : 1/2 < θ-η) :
    let signalExp := 3/2-(15/64+3/8)*(1-θ)
    3/2-(2*(15/64)+3/8)*(1-Θ-δ) < signalExp ∧
    (15/64+3/8)*(Θ+δ-θ) < (1/2-3/8)/4 ∧
    1 < (θ-η)+(θ-η) ∧ (2*(15/64)-1/2-3/8 : Rat) < 0 ∧ (1/256-3/8 : Rat) < 0 := by
  dsimp only
  grind only

theorem jump_prices (θ : Rat) :
    let signalExp : Rat := 3/2-15/64-(3/8)*(1-θ)
    (signalExp-153/128 = (3/8)*(θ-13/16)) ∧
    (153/128 < signalExp ↔ 13/16 < θ) ∧ (3/2-2*(15/64):Rat) < 153/128 ∧
    (1+3/8-15/64:Rat) < 153/128 ∧ (1+2*(153/128):Rat)=217/64 := by
  dsimp only
  grind only

section Polynomials
variable {S : Type} [CommRing S]
def unitI (x y u : S) := 1-x-y+x*u*(1+y-u)
def flatF (x y u : S) := (1-x)*((1-u)*(1+u-y))

theorem local_recombination (x y u : S) :
    (1-x-y+x*u)-x*u*(1-y)+x*u*(1-u) = unitI x y u ∧
    (1-y)*(1-x)-unitI x y u=x*(1-u)*(y-u) ∧
    (1+u-y)-(1-y)=u := by
  grind [unitI]

/-- After removing u(1-u), this difference of cross-products has
linear part x+u, so the x term dominates for 1/2 < theta < 1. -/
theorem forced_expansion (x y u : S) :
    (1-y)*(1-x)*(1+u-y)-(1-(1-u)*x-y)*unitI x y u
    = x+u + ((1-y)*(1-x)*(1+u-y)-(1-x-y)*(1-x-y)-x-u)
      - u*x*(1-x-y) - (1-(1-u)*x-y)*x*u*(1+y-u) := by
  grind [unitI]
end Polynomials

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
/-- Mass at the singleton trace level uses one cuspidal and one continuous term. -/
theorem modular_group_partition (N B : Nat) (hb : 1 < B)
    (s : List (InnerPacket R)) (p : List (MeanPacket R)) (cusp eis : R)
    (matched : trace s (fun e => if e=1 then 1 else 0) = cusp+eis) :
    centered N s p (low B) = cusp+eis-mean N p (fun e => if e=1 then 1 else 0) +
        centered N s p (fun e => if 2 ≤ e ∧ e < B then 1 else 0) := by
  rw [level_one hb, centered, matched]

end AP5
