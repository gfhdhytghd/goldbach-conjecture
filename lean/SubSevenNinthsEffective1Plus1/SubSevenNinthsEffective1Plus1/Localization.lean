import SubSevenNinthsEffective1Plus1.Transfer
import SubSevenNinthsEffective1Plus1.Schedule

namespace SubSevenNinthsEffective1Plus1
open Lean.Grind
attribute [local instance] Semiring.natCast

def window (X H : Nat) := List.range' (X+1) H
def localE (X H : Nat) := (window X H).countP exceptional
def hits (X H q : Nat) := (X+H)/q-X/q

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

variable {R : Type} [Field R] [LE R] [LT R] [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [OrderedRing R]

/-- A union of progressions can cover different target classes in one window. -/
theorem class_discard_progressions {X H : Nat} (e : ClassEvidence R (window X H))
    (periods : List Nat)
    (cover : ∀ n ∈ window X H, (if e.constantClass n then e.normal.bad n else e.attenuated.bad n) →
      ∃ q ∈ periods, q ∣ n) : e.discards ≤ (periods.map (hits X H)).sum := by
  have split (xs : List Nat) (p a b : Nat → Bool) :
      (xs.filter p).countP a + (xs.filter (fun n => !(p n))).countP b =
        xs.countP (fun n => if p n then a n else b n) := by
    induction xs with
    | nil => rfl
    | cons n xs ih =>
      cases hp : p n <;> cases ha : a n <;> cases hb : b n <;> simp [hp,ha,hb] at * <;> omega
  unfold ClassEvidence.discards
  rw [split]
  apply progression_budget
  intro n hn bad
  apply cover n hn
  cases h : e.constantClass n <;> simpa [h] using bad

structure WindowData (R : Type) [Field R] [LE R] [LT R] [Std.LawfulOrderLT R]
    [Std.IsLinearOrder R] [OrderedRing R] (X H a b A B D : Nat) where
  classes : ClassEvidence R (window X H)
  periods : List Nat
  cover : ∀ n ∈ window X H, (if classes.constantClass n then classes.normal.bad n
    else classes.attenuated.bad n) → ∃ q ∈ periods, q ∣ n
  spacing : (periods.map (hits X H)).sum*upperScale X a b ≤ D*H
  normal : classes.normalEnergy.budget*(upperScale X a b : R) ≤
    ((A*H : Nat) : R)*classes.normal.height^2
  attenuated : classes.attenuatedEnergy.budget*(upperScale X a b : R) ≤
    ((B*H : Nat) : R)*classes.attenuated.height^2

theorem WindowData.bound {X H a b A B D : Nat} (w : WindowData R X H a b A B D) (hb : 0 < b) :
    (localE X H)^b*X^a ≤ ((A+B+D)*H)^b := by
  have disc := Nat.le_trans (Nat.mul_le_mul_right _ (class_discard_progressions w.classes w.periods w.cover))
    w.spacing
  have h := w.classes.count disc w.normal w.attenuated
  rw [← Nat.add_mul, ← Nat.add_mul] at h
  have power := Nat.pow_le_pow_left h b
  rw [Nat.mul_pow] at power
  exact Nat.le_trans (Nat.mul_le_mul_left _ (upperScale_covers X a b hb)) power

/-- Exact floor selection, with an analytic provider for the sparse or ordinary window. -/
theorem localized_sub79 {p q a b A B D start X H : Nat} (_hq : 0 < q) (hb : 0 < b)
    (_width : (3/5 : Rat) < (p : Rat)/q ∧ (p : Rat)/q ≤ 1)
    (pos : 0 < (a : Rat)/b) (cap : (a : Rat)/b < 3/20)
    (edge : 3*((a : Rat)/b) < 2*((p : Rat)/q-3/5))
    (wide : 45*((a : Rat)/b) < 19*((p : Rat)/q)-11)
    (provider : ∀ x h, start ≤ x → h^q ≤ x^p → x^p < (h+1)^q →
      ∀ c : Rat, Schedule.WindowCut ((a : Rat)/b) ((p : Rat)/q) c →
        WindowData R x h a b A B D)
    (hx : start ≤ X) (low : H^q ≤ X^p) (high : X^p < (H+1)^q) :
    (localE X H)^b*X^a ≤ ((A+B+D)*H)^b := by
  obtain ⟨c,hc⟩ := Schedule.window_choice pos cap edge wide
  exact (provider X H hx low high c hc).bound hb

end SubSevenNinthsEffective1Plus1
