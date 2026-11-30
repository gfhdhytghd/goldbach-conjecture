prelude
import ModularGroupAndUndisplacedMoment1Plus1.Input.Foundation.Multiplicative

namespace TrackQ
open Lean.Grind Dirichlet
attribute [local instance] Ring.intCast Semiring.natCast

/-- A multiplicative two-variable summand gives a multiplicative divisor sum. -/
theorem multiplicative_divisor_sum {R : Type} [CommRing R] (F : Nat → Nat → R)
    (H : ∀ a b c e, 0 < a → 0 < b → 0 < c → 0 < e → a.Coprime b → c.Coprime e →
      F (a*b) (c*e) = F a c * F b e)
    {m n} (hm : 0 < m) (hn : 0 < n) (hc : m.Coprime n) :
    divisorSum (m*n) F = divisorSum m F * divisorSum n F := by
  rw [divisor_product hm hn hc, ← divisor_tensor]
  apply divisor_congr hm
  intro a c ha hcp hac
  apply divisor_congr hn
  intro b e hb he hbe
  have cop {u v} (hu : u ∣ m) (hv : v ∣ n) : u.Coprime v :=
    (hc.coprime_dvd_left hu).coprime_dvd_right hv
  exact H a b c e ha hb hcp he (cop (hac ▸ Nat.dvd_mul_right ..) (hbe ▸ Nat.dvd_mul_right ..))
    (cop (hac ▸ Nat.dvd_mul_left ..) (hbe ▸ Nat.dvd_mul_left ..))

theorem ramInt_mul {m n} (hm : 0 < m) (hn : 0 < n) (hc : m.Coprime n) (k : Int) :
    ramInt (m*n) k = ramInt m k * ramInt n k := by
  apply multiplicative_divisor_sum _ _ hm hn hc
  intro a b c e _ _ hc' he hab hce
  have hh : ((a*b : Nat) : Int) ∣ k ↔ (a : Int) ∣ k ∧ (b : Int) ∣ k := by
    simp only [← Int.natAbs_dvd_natAbs, Int.natAbs_natCast]
    exact ⟨fun h => ⟨Nat.dvd_trans (Nat.dvd_mul_right ..) h, Nat.dvd_trans (Nat.dvd_mul_left ..) h⟩,
      fun ⟨ha,hb⟩ => hab.mul_dvd_of_dvd_of_dvd ha hb⟩
  simp only [moebius_multiplicative hc' he hce, Int.natCast_mul]
  split <;> split <;> split <;> grind

theorem phi_eq_ramInt {q} (hq : 0 < q) : phi q = ramInt q 0 := by
  have h := sieve_lifts hq 1 (fun _ => (1 : Int))
  simp only [Nat.mul_one, sum_const, Int.mul_one] at h
  unfold phi ramInt
  rw [h, divisor_flip hq]
  apply divisor_congr hq
  intro d t _ _ _
  simp [muR, Int.mul_comm]

theorem phi_mul {m n} (hm : 0 < m) (hn : 0 < n) (hc : m.Coprime n) :
    phi (m*n) = phi m * phi n := by
  rw [phi_eq_ramInt (Nat.mul_pos hm hn), phi_eq_ramInt hm, phi_eq_ramInt hn, ramInt_mul hm hn hc]

theorem divisor_prime {p} (hp : Prime p) {R : Type} [CommRing R] (f : Nat → Nat → R) :
    divisorSum p f = f 1 p + f p 1 := by
  have hb := hp.1
  have hp' : 0 < p := by omega
  have hs := sum_add (p+1) (fun d => if d = 1 then f 1 p else 0)
    (fun d => if d = p then f p 1 else 0)
  rw [sum_single, sum_single, ite_eq_left (by omega), ite_eq_left (by omega)] at hs
  apply Eq.trans _ hs
  apply sum_congr
  intro d _
  by_cases h₁ : d = 1 <;> by_cases h₂ : d = p
  · omega
  · simp [h₁, Nat.ne_of_lt (by omega : 1 < p), Semiring.add_zero]
  · simp [h₂, Nat.ne_of_gt (by omega : 1 < p), hp', AddCommMonoid.zero_add]
  · have hd : ¬ d ∣ p := fun h => (hp.divisors h).elim h₁ h₂
    simp [hd, h₁, h₂, Semiring.add_zero]

theorem moebius_one : moebius 1 = 1 := by rw [moebius.eq_def]; decide

theorem moebius_prime {p} (hp : Prime p) : moebius p = -1 := by
  have hb := hp.1
  have h := moebius_mul_one (n := p) (by omega)
  simp only [conv, Int.mul_one, divisor_prime hp, moebius_one, unitSeq, ite_eq_right (by omega : p ≠ 1)] at h
  omega

theorem ramInt_prime {p} (hp : Prime p) (k : Int) :
    ramInt p k = if (p : Int) ∣ k then (p : Int)-1 else -1 := by
  unfold ramInt
  rw [divisor_prime hp, moebius_prime hp, moebius_one]
  split <;> simp_all <;> grind

theorem phi_prime {p} (hp : Prime p) : phi p = (p : Int)-1 := by
  rw [phi_eq_ramInt (by have := hp.1; omega), ramInt_prime hp, ite_eq_left (Int.dvd_zero _)]

theorem phi_one : phi 1 = 1 := by decide
theorem phi_pos {q} (hq : 0 < q) : 0 < phi q := by
  cases q with
  | zero => omega
  | succ q =>
    cases q with
    | zero => decide
    | succ n =>
      have hl (j : Nat) : 0 < sum (j+2) (fun a => if a.Coprime (n+2) then (1 : Int) else 0) := by
        induction j with
        | zero => simp [sum]
        | succ j ih =>
          change 0 < sum (j+2) _ + _
          dsimp only; split <;> omega
      exact hl n

theorem ramInt_one (k : Int) : ramInt 1 k = 1 := by simp [ramInt,divisorSum,sum,moebius_one]

def Squarefree (q : Nat) := ∀ p, Prime p → ¬ p*p ∣ q

theorem squarefree_induction {P : Nat → Prop} (one : P 1)
    (step : ∀ p n, Prime p → 0 < n → p.Coprime n → P n → P (p*n))
    {q} (hq : 0 < q) (hs : Squarefree q) : P q := by
  apply prime_induction (P := fun n => Squarefree n → P n) _ _ hq hs
  · exact fun _ => one
  · intro p n hp hn ih h
    have hnd : ¬ p ∣ n := fun hd => h p hp (Nat.mul_dvd_mul_left p hd)
    have hc : p.Coprime n := (hp.divisors (Nat.gcd_dvd_left p n)).resolve_right
      (fun he => hnd (he ▸ Nat.gcd_dvd_right p n))
    exact step p n hp hn hc (ih fun r hr hd => h r hr (Nat.dvd_trans hd (Nat.dvd_mul_left ..)))

theorem moebius_squarefree {q} (hq : 0 < q) (hs : Squarefree q) : moebius q * moebius q = 1 := by
  apply squarefree_induction (P := fun n => moebius n * moebius n = 1) _ _ hq hs
  · simp [moebius_one]
  · intro p n hp hn hc ih
    rw [moebius_multiplicative (by have := hp.1; omega) hn hc, moebius_prime hp]
    grind

end TrackQ
