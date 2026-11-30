import UnconditionalSub916Centered1Plus1.Goldbach
import UnconditionalSub916Centered1Plus1.Euler
import UnconditionalSub916Centered1Plus1.LocalDensity

namespace Sub916
open Std Lean.Grind
open UnconditionalSub916Centered1Plus1 (Prime)
attribute [local instance] Semiring.natCast
variable {K : Type} [Field K]

def primeEnvelope (p : Nat) : K := 2/((p-1:Nat):K)

theorem rowCap_product (C : K) (s : Factors) : rowCap C s=C*productOn s primeEnvelope := by
  suffices e : productOn s (primeEnvelope (K:=K))=2^s.length*(phi s:K)⁻¹ by
    rw [rowCap,e,Field.div_eq_mul_inv]; grind
  induction s with
  | nil => simp [productOn,phi,Semiring.natCast_one,Semiring.pow_zero,Field.inv_one,Semiring.mul_one]
  | cons p ps ih =>
    change primeEnvelope p*productOn ps primeEnvelope = 2^(ps.length+1)*(((p-1)*phi ps:Nat):K)⁻¹
    rw [ih,primeEnvelope,Field.div_eq_mul_inv,Semiring.natCast_mul,Field.inv_mul,Semiring.pow_succ]
    grind

variable [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]

private theorem envelope_pos (p : Nat) : 0≤primeEnvelope (K:=K) p := by
  unfold primeEnvelope
  by_cases zero : p-1=0
  · simp only [zero,Semiring.natCast_zero,Field.div_zero]; grind
  · have hp := OrderedRing.natCast_lt_natCast_of_lt (R:=K) 0 (p-1) (by omega)
    simp only [Semiring.natCast_zero] at hp
    have inv := Field.IsOrdered.inv_pos_iff.mpr hp
    rw [Field.div_eq_mul_inv]; grind

private theorem envelope_small (p : Nat) (hp : 3≤p) : primeEnvelope (K:=K) p≤1 := by
  have np := OrderedRing.natCast_le_natCast_of_le (R:=K) 2 (p-1) (by omega)
  have two : ((2:Nat):K)=(2:K) := by
    rw [show (2:Nat)=1+1 by rfl,Semiring.natCast_succ,Semiring.natCast_one]; grind
  rw [two] at np
  have pos : 0<((p-1:Nat):K) := by grind
  have inv := Field.IsOrdered.inv_pos_iff.mpr pos
  have h := OrderedRing.mul_le_mul_of_nonneg_right np (Std.le_of_lt inv)
  rwa [Field.mul_inv_cancel (by grind),← Field.div_eq_mul_inv] at h

def tiltedCost (pr : Factors) (number count k Q : Nat) (z C : K) :=
  z^k*((number^k:Nat):K)*((Q^k:Nat):K)*C^k +
    (count:K)*C^k*productOn pr
      (fun p => sumOn (masks k) (fun bs => (z*primeEnvelope p)^bs.count true))

theorem actual_budget (pr : Factors) (rows : List Factors) (k count Q : Nat) (z C : K)
    (nd : pr.Nodup) (rn : rows.Nodup) (big : ∀ p∈pr, 3≤p)
    (shape : ∀ s∈rows, s.Sublist pr ∧ s≠[] ∧ s.prod≤Q) (hz : 1≤z) (hc : 0≤C) :
    z^k*momentBudget rows (rowCap C) count k ≤ tiltedCost pr rows.length count k Q z C := by
  have sm (s : Factors) (hs : s∈rows) : productOn s (primeEnvelope (K:=K))≤1 := by
    have prod1 (ss : Factors) : productOn ss (fun _ => (1:K))=1 := by
      induction ss <;> simp_all [productOn,Semiring.one_mul]
    rw [← prod1 s]
    exact product_mono _ _ _ (fun p hp => ⟨envelope_pos p,envelope_small p (big p ((shape s hs).1.subset hp))⟩)
  have eq : rowCap C=fun s => C*productOn s primeEnvelope := funext (rowCap_product C)
  rw [eq]
  exact budget_euler pr rows k count Q primeEnvelope z C nd rn (fun p hp => by have := big p hp; omega)
    shape envelope_pos sm hz hc

/-- The two exceptions and the genuine-prime count using the tilted Euler product
directly. The even local density and all row envelopes are proved internally. -/
theorem centered_transfer {odds : Factors} (u h H start count t m Q : Nat) (pr : Factors) (rows : List Factors)
    (a w nu : Nat → K) (c d delta C norm B eps cap z : K)
    (hu : 2*h≤u) (hh : 3*h≤H) (even : t%2=0) (order : odds.Pairwise (·<·))
    (above : ∀ p∈odds, 2<p) (cp : (2::odds).Pairwise Nat.Coprime)
    (st : start%(2::odds).prod=t%(2::odds).prod)
    (tile : ∀ n∈samples start (2::odds).prod count, u<n ∧ n≤u+h)
    (unit : ∀ i∈primesLeft u h, unitAt (2::odds) i=true) (fam : Family (2::odds).prod rows)
    (nd : pr.Nodup) (rn : rows.Nodup) (big : ∀ p∈pr, 3≤p)
    (shape : ∀ s∈rows, s.Sublist pr ∧ s≠[] ∧ s.prod≤Q)
    (sand : Sandwich (2::odds) t rows (primesLeft u h) a norm delta C)
    (hz : 1≤z) (hC : 0≤C) (hd : 0≤d) (margin : 2*d≤delta) (hc : 0≤c) (he : 0<eps) (gap : 2*eps≤c*d)
    (minor : ∀ q∈right u h, nu q≤primeWeight w q)
    (pairCap : ∀ n∈samples start (2::odds).prod count, ∀ p∈primesLeft u h,
      Prime (n-p) → a p*w (n-p)≤cap)
    (g : ArcGrid (primesLeft u h) (right u h) (fun q => nu q-modelWeight (2::odds) rows c q) B)
    (outputs : samples start (2::odds).prod count ⊆ g.output) :
    ∃ modelBad fourierBad : List Nat,
      z^(2*m)*((modelBad.length:K)*d^(2*m)) ≤ tiltedCost pr rows.length count (2*m) Q z C ∧
      (fourierBad.length:K)*eps^2 ≤ B^2*sumOn (primesLeft u h) (fun p => (a p)^2) ∧
      ∀ n∈samples start (2::odds).prod count, n∉modelBad → n∉fourierBad →
        eps ≤ ((pairs u h n).length:K)*cap ∧
        ∃ p q, Prime p ∧ Prime q ∧ n=p+q ∧ centered n H p ∧ centered n H q := by
  obtain ⟨ng,D,sc,one⟩ := even_normalization even order above cp sand.norm_nonnegative sand.normalization
  have nz (ps : Factors) (pos : ∀ p∈ps, 0<p) : 0<ps.prod := by
    induction ps with
    | nil => decide
    | cons p ps ih => exact Nat.mul_pos (pos p (by simp)) (ih (fun q hq => pos q (by simp [hq])))
  have wp := nz (2::odds) (fun p hp => by rcases List.mem_cons.mp hp with rfl | h; decide; have := above p h; omega)
  obtain ⟨P,F,pm,em,pairs⟩ := centered_goldbach u h H start count t m (2::odds) rows a w nu
    c d delta C norm D B eps cap hu hh wp st tile unit fam sand ng sc one hd margin hc he gap minor pairCap g outputs
  exact ⟨P,F,Std.le_trans (OrderedRing.mul_le_mul_of_nonneg_left pm (pow_pos_or_zero (by grind) (2*m)))
    (actual_budget pr rows (2*m) count Q z C nd rn big shape hz hC),em,pairs⟩

end Sub916
