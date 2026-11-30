import SubFiveSixthsEffective1Plus1.Transfer

namespace SubFiveSixthsEffective1Plus1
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

/-- The integer inequalities select exactly H=floor(X^(p/q)). A provider is
required only at a conductor cut with strict energy and spacing reserves. -/
theorem localized_three_fifths {p q a b A B D start X H : Nat} (_hq : 0 < q) (hb : 0 < b)
    (_width : (3/5 : Rat) < (p : Rat)/q ∧ (p : Rat)/q ≤ 1)
    (saving : 0 < (a : Rat)/b ∧ (a : Rat)/b < 1/100 ∧
      2*((a : Rat)/b) < (p : Rat)/q-3/5)
    (data : ∀ x h, start ≤ x → h^q ≤ x^p → x^p < (h+1)^q →
      ∀ g : Rat, 0 < g → g ≤ Schedule.small → (a : Rat)/b < g →
        3/5+g < (p : Rat)/q-(a : Rat)/b → WindowData R x h a b A B D)
    (hx : start ≤ X) (low : H^q ≤ X^p) (high : X^p < (H+1)^q) :
    (localE X H)^b*X^a ≤ ((A+B+D)*H)^b := by
  obtain ⟨g,hg,hcap,henergy⟩ := Schedule.local_split saving.2.1 saving.2.2
  exact (data X H hx low high g (Std.lt_trans saving.1 hg) hcap hg henergy).bound hb

end SubFiveSixthsEffective1Plus1
