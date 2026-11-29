import SiegelZeroGoldbach1Plus1.Depletion
import Init.Grind.Ordered.Field

namespace SiegelZeroGoldbach1Plus1
open Std Lean.Grind
attribute [local instance] Semiring.natCast

def ProperPrimePower (m : Nat) : Prop := ∃ p k : Nat, Prime p ∧ 2 ≤ k ∧ m = p^k

def PrimePowerBase (p m : Nat) : Prop := Prime p ∧ ∃ j : Nat, m = p^(j+1)

private theorem prime_dvd_of_dvd_power {p q : Nat} (hp : Prime p) (k : Nat)
    (h : p ∣ q^k) : p ∣ q := by
  induction k with
  | zero =>
    simp only [Nat.pow_zero, Nat.dvd_one] at h
    have := hp.1
    omega
  | succ k ih =>
    rw [Nat.pow_succ] at h
    exact (prime_dvd_product hp h).elim ih id

theorem primePowerBase_unique {p q m : Nat} (a : PrimePowerBase p m)
    (b : PrimePowerBase q m) : p = q := by
  obtain ⟨hp,j,hj⟩ := a
  obtain ⟨hq,k,hk⟩ := b
  have hd : p ∣ m := by rw [hj, Nat.pow_succ]; exact Nat.dvd_mul_left ..
  rw [hk] at hd
  exact (hq.divisors (prime_dvd_of_dvd_power hp _ hd)).resolve_left (by have := hp.1; omega)

/-- Take logWeight p = log p in the real-number application. Its argument is the base,
    also at higher powers. -/
noncomputable def vonMangoldt {R : Type} [Field R] (logWeight : Nat → R) (m : Nat) : R := by
  classical
  exact if h : ∃ p, PrimePowerBase p m then logWeight h.choose else 0

theorem mangoldt_prime_power {R : Type} [Field R] (logWeight : Nat → R)
    {p : Nat} (hp : Prime p) (j : Nat) : vonMangoldt logWeight (p^(j+1)) = logWeight p := by
  classical
  have h : PrimePowerBase p (p^(j+1)) := ⟨hp,j,rfl⟩
  have ex : ∃ q, PrimePowerBase q (p^(j+1)) := ⟨p,h⟩
  simp [vonMangoldt, ex, primePowerBase_unique ex.choose_spec h]

theorem mangoldt_support {R : Type} [Field R] (logWeight : Nat → R)
    (m : Nat) (h : vonMangoldt logWeight m ≠ 0) : Prime m ∨ ProperPrimePower m := by
  classical
  unfold vonMangoldt at h
  split at h
  next e =>
    obtain ⟨p,hp,j,rfl⟩ := e
    cases j with
    | zero => simpa using Or.inl (b := ProperPrimePower p) hp
    | succ j => exact .inr ⟨p,_,hp,by omega,rfl⟩
  next => exact (h rfl).elim

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

/-- Elementary bounds on the actual prime logs. No approximation of the
    additive correlation is part of this interface. -/
structure PrimeLogWeight (R : Type) [Field R] [LE R] where
  logWeight : Nat → R
  bounds : ∀ p, Prime p → 0 ≤ logWeight p ∧ logWeight p ≤ ((p.log2+1 : Nat) : R)

theorem mangoldt_bounds (w : PrimeLogWeight R) {m n : Nat} (hm : m ≤ n) :
    0 ≤ vonMangoldt w.logWeight m ∧ vonMangoldt w.logWeight m ≤ ((n.log2+1 : Nat) : R) := by
  have base_le {p a : Nat} (b : PrimePowerBase p a) : p ≤ a := by
    obtain ⟨hp,j,rfl⟩ := b
    simpa using Nat.pow_le_pow_right (by have := hp.1; omega : 0 < p) (by omega : 1 ≤ j+1)
  classical
  unfold vonMangoldt
  split
  next e =>
    obtain ⟨hp,j,hj⟩ := e.choose_spec
    have pn := Nat.le_trans (base_le e.choose_spec) hm
    have ppos := hp.1
    have le := (Nat.le_log2 (by omega : n ≠ 0)).mpr
      (Nat.le_trans (Nat.log2_self_le (by omega : e.choose ≠ 0)) pn)
    have hb := w.bounds _ hp
    exact ⟨hb.1, Std.le_trans hb.2 (OrderedRing.natCast_le_natCast_of_le _ _ (by omega))⟩
  next => exact ⟨Std.le_refl _, by grind⟩

def total {ι : Type} (xs : List ι) (f : ι → R) := (xs.map f).sum

def convolution (n : Nat) (f : Nat → R) : R :=
  total (List.range (n+1)) fun p => f p * f (n-p)

noncomputable def powerMass (n : Nat) (f : Nat → R) : R := by
  classical
  exact total (List.range (n+1)) fun p =>
    if ProperPrimePower p ∨ ProperPrimePower (n-p) then f p * f (n-p) else 0

end SiegelZeroGoldbach1Plus1
