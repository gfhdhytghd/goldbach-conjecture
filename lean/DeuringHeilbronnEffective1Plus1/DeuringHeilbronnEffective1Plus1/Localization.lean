import DeuringHeilbronnEffective1Plus1.Transfer
import DeuringHeilbronnEffective1Plus1.Schedule

namespace DeuringHeilbronnEffective1Plus1
open Lean.Grind
attribute [local instance] Semiring.natCast

def window (X H : Nat) := List.range' (X+1) H
def localE (X H : Nat) := (window X H).countP exceptional
def hits (X H q : Nat) := (X+H)/q-X/q

/-- Period of the divisibility condition after the fixed lcm L is removed. -/
theorem lcm_progression {D L : Nat} (hD : 0 < D) (n : Nat) :
    D ∣ L*n ↔ D/(D.gcd L) ∣ n := by
  have pos := Nat.gcd_pos_of_pos_left L hD
  have red := Nat.div_dvd_iff_dvd_mul (Nat.gcd_dvd_left D L) pos
    (c := (L/(D.gcd L))*n)
  rw [← Nat.mul_assoc,Nat.mul_div_cancel' (Nat.gcd_dvd_right D L)] at red
  rw [← red]
  constructor
  · exact (Nat.coprime_div_gcd_div_gcd pos).dvd_of_dvd_mul_left
  · intro h
    exact Nat.dvd_trans h (Nat.dvd_mul_left n _)

/-- Largest multiple of a retained lcm below the integer modulus cap. -/
theorem lifted_modulus {D N : Nat} (hd : 0 < D) (hn : D ≤ N) :
    D ∣ D*(N/D) ∧ D*(N/D) ≤ N ∧ N < 2*(D*(N/D)) := by
  have one : 1 ≤ N/D := (Nat.le_div_iff_mul_le hd).mpr (by simpa using hn)
  have hD := Nat.mul_le_mul_left D one
  have rem := Nat.mod_lt N hd
  have split := Nat.mod_add_div N D
  refine ⟨Nat.dvd_mul_right D _, Nat.mul_div_le N D, ?_⟩
  omega

theorem count_period (X H q : Nat) :
    (window X H).countP (fun n => decide (q ∣ n)) = hits X H q := by
  induction H with
  | zero => simp [window,hits]
  | succ H ih =>
    unfold window at ih ⊢
    rw [List.range'_1_concat,List.countP_append,ih]
    have mono := Nat.div_le_div_right (c := q) (show X ≤ X+H by omega)
    unfold hits
    rw [show X+(H+1) = (X+H)+1 by omega,Nat.succ_div]
    rw [show X+1+H = (X+H)+1 by omega]
    by_cases h : q ∣ X+H+1 <;> simp [h] <;> omega

theorem hits_le (X H : Nat) {q : Nat} (hq : 0 < q) : hits X H q ≤ H/q+1 := by
  unfold hits
  rw [Nat.add_div hq, Nat.add_assoc, Nat.add_sub_cancel_left]
  split <;> simp

private theorem count_union (xs periods : List Nat) :
    xs.countP (fun n => periods.any (fun q => decide (q ∣ n))) ≤
    (periods.map (fun q => xs.countP (fun n => decide (q ∣ n)))).sum := by
  induction periods with
  | nil => simp
  | cons q qs ih =>
    have pair (p r : Nat → Bool) : xs.countP (fun n => p n || r n) ≤ xs.countP p+xs.countP r := by
      clear ih
      induction xs with
      | nil => simp
      | cons n xs h => cases hp : p n <;> cases hr : r n <;> simp [hp,hr] <;> omega
    have h := pair (fun n => decide (q ∣ n)) (fun n => qs.any (fun k => decide (k ∣ n)))
    simp only [List.any_cons,List.map_cons,List.sum_cons]
    omega

theorem progression_budget {X H : Nat} (periods : List Nat) (bad : Nat → Bool)
    (cover : ∀ n ∈ window X H, bad n → ∃ q ∈ periods, q ∣ n) :
    (window X H).countP bad ≤ (periods.map (hits X H)).sum := by
  apply Nat.le_trans (List.countP_mono_left (q := fun n => periods.any (fun q => decide (q ∣ n)))
    (fun n hn h => by simpa using cover n hn h))
  simpa only [count_period] using count_union (window X H) periods

/-- Integer scale between X^(a/b) and 2^a X^(a/b), for X positive. -/
def upperScale (X a b : Nat) := 2^(a*(X.log2/b+1))

theorem upperScale_covers (X a b : Nat) (hb : 0 < b) : X^a ≤ (upperScale X a b)^b := by
  have hw := Nat.mod_add_div X.log2 b
  have hr := Nat.mod_lt X.log2 hb
  have htop : X.log2+1 ≤ b*(X.log2/b+1) := by rw [Nat.mul_succ]; omega
  have h := Nat.le_trans (Nat.le_of_lt (Nat.lt_log2_self (n := X)))
    (Nat.pow_le_pow_right (by decide : 0 < 2) htop)
  have e := Nat.pow_le_pow_left h a
  simpa only [upperScale,← Nat.pow_mul,Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc] using e

theorem upperScale_overhead {X : Nat} (hx : X ≠ 0) (a b : Nat) :
    (upperScale X a b)^b ≤ 2^(a*b)*X^a := by
  have h := Nat.mul_div_le X.log2 b
  have hp := Nat.le_trans (Nat.pow_le_pow_right (by decide : 0 < 2) h) (Nat.log2_self_le hx)
  have hg := Nat.mul_le_mul_left (2^(a*b)) (Nat.pow_le_pow_left hp a)
  apply Nat.le_trans (Nat.le_of_eq ?_) hg
  rw [upperScale, ← Nat.pow_mul, ← Nat.pow_mul, ← Nat.pow_add]
  congr 1
  grind only

/-- An analytic window contains the actual Fourier decomposition. Its discard list
and its energy may come from different branches at different X and H. -/
structure LocalInput (R : Type) [Field R] [LE R] [LT R] [Std.LawfulOrderLT R]
    [Std.IsLinearOrder R] [OrderedRing R] (X H a b C G D : Nat) where
  arc : ArcData R (window X H)
  periods : List Nat
  cover : ∀ n ∈ window X H, arc.bad n → ∃ q ∈ periods, q ∣ n
  spacingBudget : (periods.map (hits X H)).sum*upperScale X a b ≤ D*H
  nativeLength : Nat
  native : NativeEnergy arc nativeLength H (upperScale X a b) C G

variable {R : Type} [Field R] [LE R] [LT R] [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [OrderedRing R]

theorem LocalInput.bound {X H a b C G D : Nat} (w : LocalInput R X H a b C G D) (hb : 0 < b) :
    (localE X H)^b*X^a ≤ ((C*G+D)*H)^b := by
  have h := Nat.le_trans (Nat.mul_le_mul_right _ (progression_budget w.periods w.arc.bad w.cover))
    w.spacingBudget
  have z := w.arc.count h w.native.charge
  rw [← Nat.add_mul] at z
  have t := Nat.pow_le_pow_left z b
  rw [Nat.mul_pow] at t
  exact Nat.le_trans (Nat.mul_le_mul_left _ (upperScale_covers X a b hb)) t

/-- Rational theta and d, evaluated on the exact floor H. The analytic provider
is used only at a positive saving in the proved range. -/
theorem localized_at_width_1plus1 {p q a b C G D start : Nat} (hq : 0 < q) (hb : 0 < b)
    (hθ : 1-Schedule.width < (p : Rat)/q ∧ (p : Rat)/q ≤ 1)
    (hd : 0 < (a : Rat)/b ∧ 2*((a : Rat)/b) < (p : Rat)/q-1+Schedule.width)
    (provide : ∀ X H, start ≤ X → H^q ≤ X^p → X^p < (H+1)^q →
      0 < q → 0 < (a : Rat)/b → (a : Rat)/b < 4/21 →
      (∃ g : Rat, 0 < g ∧ g ≤ Schedule.width/2 ∧ (a : Rat)/b < g ∧
        (a : Rat)/b < Schedule.width-g-(1-(p : Rat)/q)) → LocalInput R X H a b C G D)
    {X H : Nat} (hx : start ≤ X) (hlo : H^q ≤ X^p) (hhi : X^p < (H+1)^q) :
    (localE X H)^b*X^a ≤ ((C*G+D)*H)^b := by
  obtain ⟨hg,hcap,hbal⟩ := Schedule.local_split hθ.1 hθ.2
  apply (provide X H hx hlo hhi hq hd.1 (by grind only) ?_).bound hb
  exact ⟨_,hg,hcap,by grind only,by grind only⟩

theorem localized_high_theta_1plus1 {p q a b C G D start : Nat} (hq : 0 < q) (hb : 0 < b)
    (hθ : 41/59 < (p : Rat)/q ∧ (p : Rat)/q ≤ 1)
    (hd : 0 < (a : Rat)/b ∧ 2*((a : Rat)/b) < (p : Rat)/q-41/59)
    (provide : ∀ X H, start ≤ X → H^q ≤ X^p → X^p < (H+1)^q →
      0 < q → 0 < (a : Rat)/b → (a : Rat)/b < 4/21 →
      (∃ g : Rat, 0 < g ∧ g ≤ Schedule.width/2 ∧ (a : Rat)/b < g ∧
        (a : Rat)/b < Schedule.width-g-(1-(p : Rat)/q)) → LocalInput R X H a b C G D)
    {X H : Nat} (hx : start ≤ X) (hlo : H^q ≤ X^p) (hhi : X^p < (H+1)^q) :
    (localE X H)^b*X^a ≤ ((C*G+D)*H)^b :=
  localized_at_width_1plus1 hq hb ⟨by grind only,hθ.2⟩ ⟨hd.1,by grind only⟩ provide hx hlo hhi

end DeuringHeilbronnEffective1Plus1
