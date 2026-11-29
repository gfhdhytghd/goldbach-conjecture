import CenteredTailCancellation1Plus1.Upstream.Base.Foundation.OrderedSums
import CenteredTailCancellation1Plus1.Upstream.Base.Foundation.VaughanIdentity

namespace Dispersion
open Std Lean.Grind TrackQ
attribute [local instance] Semiring.natCast Ring.intCast

abbrev TruePrime := TrackQ.Prime
abbrev PrimePower := TrackQ.IsPrimePower
def ProperPower (a : Nat) : Prop := ∃ p j : Nat, TruePrime p ∧ a = p^(j+2)

structure PrimeLog (R : Type) [CommRing R] [LE R] extends AdditiveLog R where
  mono : ∀ {a b}, 0 < a → a ≤ b → L a ≤ L b

variable {R : Type} [CommRing R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

omit [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem log_nonneg (l : PrimeLog R) {a : Nat} (ha : 0 < a) : 0 ≤ l.L a := by
  simpa [l.one] using l.mono (a := 1) (b := a) (by decide) ha

omit [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem log_pow (l : PrimeLog R) {p : Nat} (hp : 0 < p) (j : Nat) :
    l.L (p^j) = (j:R)*l.L p := by
  induction j with
  | zero => simp [l.one, Semiring.natCast_zero, Semiring.zero_mul]
  | succ j ih =>
    rw [Nat.pow_succ, l.mul _ _ (Nat.pow_pos hp) hp, ih, Semiring.natCast_succ]; grind

theorem proper_root_bound {p j n : Nat} (hp : TruePrime p) (hn : p^(j+2) ≤ n) :
    p ≤ n.sqrt := by
  have h := Nat.pow_le_pow_right (by have := hp.1; omega : 0 < p) (by omega : 2 ≤ j+2)
  rw [Nat.pow_two] at h
  have hs := Nat.lt_succ_sqrt n
  apply Classical.byContradiction
  intro h'
  have hpp : n.sqrt+1 ≤ p := by omega
  exact (Nat.not_le_of_lt hs) (Nat.le_trans (Nat.mul_le_mul hpp hpp) (Nat.le_trans h hn))

theorem proper_not_prime {p : Nat} (hp : TruePrime p) (j : Nat) :
    ¬ TruePrime (p^(j+2)) := by
  intro ht
  have hd : p ∣ p^(j+2) := by rw [Nat.pow_succ]; exact Nat.dvd_mul_left ..
  have H := ht.divisors hd
  have hb := (power_bounds hp j).1
  have hh := Nat.mul_lt_mul_of_pos_left (show 1 < p from hp.1)
    (Nat.pow_pos (by have := hp.1; omega) : 0 < p^(j+1))
  rw [Nat.mul_one, ← Nat.pow_succ] at hh
  cases H with
  | inl he => have := hp.1; omega
  | inr he => exact (Nat.ne_of_lt (Nat.lt_of_le_of_lt hb hh)) he

omit [LT R] [LawfulOrderLT R] [OrderedRing R] in
theorem lambda_bounds (l : PrimeLog R) {a N : Nat} (hN : 0 < N) (ha : a ≤ N) :
    0 ≤ vonMangoldt l.L a ∧ vonMangoldt l.L a ≤ l.L N := by
  by_cases h : PrimePower a
  · obtain ⟨p,j,hp,rfl⟩ := h
    have hpos : 0 < p := by have := hp.1; omega
    rw [vonMangoldt_prime_power _ hp]
    exact ⟨log_nonneg l hpos, l.mono hpos (Nat.le_trans (power_bounds hp j).1 ha)⟩
  · rw [vonMangoldt_off_powers _ h]
    exact ⟨Std.le_refl _, log_nonneg l hN⟩

def properWeight (l : PrimeLog R) (a : Nat) : R :=
  if TruePrime a then 0 else vonMangoldt l.L a

omit [LT R] [LawfulOrderLT R] [OrderedRing R] in
private theorem proper_nonneg (l : PrimeLog R) (a : Nat) : 0 ≤ properWeight l a := by
  unfold properWeight
  split <;> first | exact Std.le_refl _ | exact (lambda_bounds l (Nat.zero_lt_succ a) (Nat.le_succ a)).1

/-- Count proper powers of one base in the finite rectangle, retaining log p at each hit. -/
def row (l : PrimeLog R) (N p K : Nat) : R :=
  sum K fun j => if p^(j+2) ≤ N then l.L p else 0

theorem row_bound (l : PrimeLog R) {N p : Nat} (hN : 0 < N) (hp : TruePrime p) (K : Nat) :
    row l N p K ≤ l.L N := by
  have hp' : 0 < p := by have := hp.1; omega
  have hlog := log_nonneg l hp'
  induction K with
  | zero => exact log_nonneg l hN
  | succ K ih =>
    change row l N p K + (if p^(K+2) ≤ N then l.L p else 0) ≤ l.L N
    split
    next hit =>
      have hrow : row l N p K ≤ (K:R)*l.L p := by
        rw [← sum_const]
        apply sum_mono
        intro j _
        split <;> grind
      have hmax := l.mono (Nat.pow_pos hp') hit
      rw [log_pow l hp'] at hmax
      simp only [Semiring.natCast_succ] at hmax
      grind
    next => grind

def oneBaseHits (c : Nat → R) (p K a : Nat) : R :=
  if TruePrime p then sum K (fun j => if a = p^(j+2) then c p else 0) else 0

theorem proper_iff {a : Nat} : ProperPower a ↔ PrimePower a ∧ ¬ TruePrime a := by
  constructor
  · rintro ⟨p,j,hp,rfl⟩
    exact ⟨⟨p,j+1,hp,rfl⟩,proper_not_prime hp j⟩
  · rintro ⟨⟨p,k,hp,rfl⟩,hn⟩
    cases k with
    | zero => simp [hp] at hn
    | succ j => exact ⟨p,j,hp,rfl⟩

private theorem unique_base {p r j u : Nat} (hp : TruePrime p) (hr : TruePrime r)
    (e : p^(j+2) = r^(u+2)) : p = r := by
  apply Classical.byContradiction
  intro h
  have hc := (hp.coprime hr h).pow_right (u+2)
  have hd : p ∣ r^(u+2) := by rw [← e, Nat.pow_succ]; exact Nat.dvd_mul_left ..
  have := hc.eq_one_of_dvd hd
  have := hp.1
  omega

section ExactCount
omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

/-- Exact count at an integer. Every proper prime power occurs exactly once in the rectangle. -/
theorem proper_fibre_exact (c : Nat → R) {a N : Nat} (ha : a ≤ N) :
    (if TruePrime a then 0 else vonMangoldt c a) =
      sum N.sqrt (fun i => oneBaseHits c (i+1) N a) := by
  by_cases h : ProperPower a
  · obtain ⟨p,j,hp,rfl⟩ := h
    have hi := proper_root_bound hp ha
    have hp2 := hp.1
    have hj : j+2 < p^(j+2) := (power_bounds hp (j+1)).2
    rw [ite_eq_right (proper_not_prime hp j), vonMangoldt_prime_power _ hp]
    symm
    apply Eq.trans _ ((sum_single N.sqrt (p-1) (c p)).trans (ite_eq_left (by omega)))
    apply sum_congr
    intro i _
    by_cases he : i = p-1
    · have hit : i+1 = p := by omega
      simp only [oneBaseHits,hit,ite_eq_left hp,ite_eq_left he]
      apply Eq.trans _ ((sum_single N j (c p)).trans (ite_eq_left (by omega)))
      apply sum_congr
      intro u _
      by_cases eqn : u = j
      · simp [eqn]
      · have hh : p^(j+2) ≠ p^(u+2) := fun e => by have := (Nat.pow_right_inj hp.1).mp e; omega
        rw [ite_eq_right hh,ite_eq_right eqn]
    · rw [ite_eq_right he]
      unfold oneBaseHits
      split
      next hr =>
        apply Eq.trans _ (sum_zero N)
        apply sum_congr
        intro u _
        rw [ite_eq_right (fun eqn => by have := unique_base hp hr eqn; omega)]
      next => rfl
  · have hz : (if TruePrime a then (0:R) else vonMangoldt c a) = 0 := by
      split
      next => rfl
      next hp => exact vonMangoldt_off_powers c (fun e => h (proper_iff.mpr ⟨e,hp⟩))
    rw [hz]
    symm
    apply Eq.trans _ (sum_zero N.sqrt)
    apply sum_congr
    intro i _
    unfold oneBaseHits
    split
    next hp =>
      apply Eq.trans _ (sum_zero N)
      apply sum_congr
      intro u _
      rw [ite_eq_right (fun eqn => h ⟨i+1,u,hp,eqn⟩)]
    next => rfl

theorem proper_census (N : Nat) (c : Nat → R) :
    sum (N+1) (fun a => if TruePrime a then 0 else vonMangoldt c a) =
      sum N.sqrt (fun i => if TruePrime (i+1) then
        sum N (fun j => if (i+1)^(j+2) ≤ N then c (i+1) else 0) else 0) := by
  rw [sum_congr (fun a (ha : a < N+1) => proper_fibre_exact c (by omega : a ≤ N)),sum_swap]
  apply sum_congr
  intro i _
  by_cases hp : TruePrime (i+1)
  · simp only [oneBaseHits,ite_eq_left hp]
    rw [sum_swap]
    apply sum_congr
    intro j _
    simp only [sum_single,Nat.lt_succ_iff]
  · simp only [oneBaseHits,ite_eq_right hp,sum_zero]

end ExactCount

theorem proper_mass_bound (l : PrimeLog R) {N : Nat} (hN : 0 < N) :
    sum (N+1) (properWeight l) ≤ (N.sqrt : R)*l.L N := by
  change sum (N+1) (fun a => if TruePrime a then 0 else vonMangoldt l.L a) ≤ _
  rw [proper_census, ← sum_const]
  apply sum_mono
  intro i _
  split
  next hp => exact row_bound l hN hp N
  next => exact log_nonneg l hN

def term (l : PrimeLog R) (w : Nat → R) (a b : Nat) : R :=
  vonMangoldt l.L a * vonMangoldt l.L b * w a * w b

def representation (l : PrimeLog R) (w : Nat → R) (N : Nat) : R :=
  sum (N+1) (fun a => term l w a (N-a))

def badMass (l : PrimeLog R) (w : Nat → R) (N : Nat) : R :=
  sum (N+1) fun a => if TruePrime a ∧ TruePrime (N-a) then 0 else term l w a (N-a)

def stripCap (l : PrimeLog R) (W : R) (N : Nat) : R :=
  2 * W^2 * (N.sqrt : R) * (l.L N)^2

theorem badMass_bound (l : PrimeLog R) (w : Nat → R) (W : R) {N : Nat} (hN : 0 < N)
    (hw : ∀ a ≤ N, 0 ≤ w a ∧ w a ≤ W) :
    badMass l w N ≤ stripCap l W N := by
  let C := l.L N * (W*W)
  have hW : 0 ≤ W := Std.le_trans (hw 0 (by omega)).1 (hw 0 (by omega)).2
  have hWW := OrderedRing.mul_nonneg hW hW
  have hlog := log_nonneg l hN
  have hC : 0 ≤ C := OrderedRing.mul_nonneg hlog hWW
  have bound (a b : Nat) (ha : a ≤ N) (hb : b ≤ N) :
      term l w a b ≤ vonMangoldt l.L a * C := by
    obtain ⟨h₁,_⟩ := lambda_bounds l hN ha
    obtain ⟨h₂,h₃⟩ := lambda_bounds l hN hb
    obtain ⟨wa,wa'⟩ := hw a ha
    obtain ⟨_,wb'⟩ := hw b hb
    have h := prod_le h₂ hWW h₃ (prod_le wa hW wa' wb')
    have := OrderedRing.mul_le_mul_of_nonneg_left h h₁
    unfold term; dsimp [C]; grind
  have flip := sum_bijection (m := N+1) (n := N+1) (properWeight l) (N-·) (N-·)
    (by omega) (by omega) (by omega) (by omega)
  have maj : badMass l w N ≤ sum (N+1) (fun a =>
      (properWeight l a + properWeight l (N-a))*C) := by
    apply sum_mono
    intro a ha
    have hb := Nat.sub_le N a
    have ba := bound a (N-a) (by omega) hb
    have bb := bound (N-a) a hb (by omega)
    have pa := proper_nonneg l a
    have pb := proper_nonneg l (N-a)
    have za := OrderedRing.mul_nonneg pa hC
    have zb := OrderedRing.mul_nonneg pb hC
    by_cases h₁ : TruePrime a <;> by_cases h₂ : TruePrime (N-a) <;>
      simp only [h₁,h₂,and_self,false_and,and_false,ite_true,ite_false,properWeight] at * <;>
      unfold term at * <;> grind
  rw [sum_scale_right, sum_add, flip] at maj
  have h := proper_mass_bound l hN
  have hh := OrderedRing.mul_le_mul_of_nonneg_right h hC
  dsimp [C,stripCap] at *; grind

theorem vonMangoldt_to_true_primes_1plus1 (l : PrimeLog R) (w : Nat → R) (W : R)
    {N : Nat} (hN : 6 ≤ N) (he : 2 ∣ N) (hw : ∀ a ≤ N, 0 ≤ w a ∧ w a ≤ W)
    (hm : stripCap l W N < representation l w N) :
    ∃ p q, TruePrime p ∧ TruePrime q ∧ p % 2 = 1 ∧ q % 2 = 1 ∧ N = p+q := by
  have ex : ∃ a, a ≤ N ∧ TruePrime a ∧ TruePrime (N-a) := by
    apply Classical.byContradiction
    intro hf
    have eqn : representation l w N = badMass l w N := by
      apply sum_congr
      intro a ha
      have hnot : ¬ (TruePrime a ∧ TruePrime (N-a)) := fun h => hf ⟨a,by omega,h⟩
      simp [hnot]
    rw [eqn] at hm
    have := badMass_bound l w W (by omega : 0 < N) hw
    grind
  obtain ⟨a,ha,pa,pb⟩ := ex
  have par : a % 2 = 1 := by
    by_cases hh : 2 ∣ a
    · have hk : 2 ∣ N-a := by omega
      have := pa.divisors hh
      have := pb.divisors hk
      omega
    · omega
  exact ⟨a,N-a,pa,pb,par,by omega,by omega⟩

end Dispersion
