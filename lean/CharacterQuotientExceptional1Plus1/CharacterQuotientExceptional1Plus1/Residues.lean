import Std

/-! Finite sums on the half-open interval [0,n). -/
namespace CharacterQuotientExceptional1Plus1

def sum {R : Type} [OfNat R 0] [Add R] (n : Nat) (f : Nat → R) : R :=
  match n with
  | 0 => 0
  | k + 1 => sum k f + f k

section Ring
variable {R : Type} [Lean.Grind.CommRing R]

theorem sum_congr {n} {f g : Nat → R} (h : ∀ i < n, f i = g i) :
    sum n f = sum n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [sum, sum, ih (fun i hi => h i (by omega)), h n (by omega)]

@[simp] theorem sum_zero (n : Nat) : sum n (fun _ => (0 : R)) = 0 := by
  induction n <;> simp [sum, *] <;> grind

theorem sum_add (n) (f g : Nat → R) :
    sum n (fun i => f i + g i) = sum n f + sum n g := by
  induction n <;> simp only [sum, *] <;> grind

theorem sum_sub (n) (f g : Nat → R) :
    sum n (fun i => f i - g i) = sum n f - sum n g := by
  induction n <;> simp only [sum, *] <;> grind

theorem sum_scale (n) (c : R) (f : Nat → R) :
    sum n (fun i => c * f i) = c * sum n f := by
  induction n <;> simp only [sum, *] <;> grind

theorem sum_scale_right (n) (c : R) (f : Nat → R) :
    sum n (fun i => f i * c) = sum n f * c := by
  induction n <;> simp only [sum, *] <;> grind

theorem sum_swap (m n) (f : Nat → Nat → R) :
    sum m (fun i => sum n (f i)) = sum n (fun j => sum m (fun i => f i j)) := by
  induction m with
  | zero => simp [sum]
  | succ m ih => simp only [sum, sum_add, ih]

theorem sum_single (n k) (a : R) :
    sum n (fun i => if i = k then a else 0) = if k < n then a else 0 := by
  induction n with
  | zero => simp [sum]
  | succ n ih =>
    rw [sum, ih]
    split <;> split <;> split <;> first | omega | grind

end Ring

open Lean.Grind
variable {R : Type} [CommRing R]
attribute [local instance] Semiring.natCast

theorem sum_const (n) (a : R) : sum n (fun _ => a) = (n : R) * a := by
  induction n <;> simp only [sum, Semiring.natCast_zero, Semiring.natCast_succ, *] <;> grind

theorem sum_pick {n i} (hi : i < n) (f : Nat → R) :
    sum n (fun j => if j = i then f j else 0) = f i := by
  simpa only [ite_eq_left hi] using
    (sum_congr (n := n) (f := fun j => if j = i then f j else 0)
      (g := fun j => if j = i then f i else 0) (fun j _ => by split <;> simp_all)).trans
        (sum_single n i (f i))

theorem sum_bijection {m n} (f : Nat → R) (to inv : Nat → Nat)
    (ht : ∀ i < m, to i < n) (hi : ∀ j < n, inv j < m)
    (hit : ∀ i < m, inv (to i) = i) (hti : ∀ j < n, to (inv j) = j) :
    sum m (fun i => f (to i)) = sum n f := by
  calc
    _ = sum m (fun i => sum n (fun j => if j = to i then f j else 0)) :=
      sum_congr fun i h => (sum_pick (ht i h) f).symm
    _ = _ := sum_swap _ _ _
    _ = _ := by
      apply sum_congr
      intro j hj
      apply Eq.trans _ ((sum_single m (inv j) (f j)).trans (ite_eq_left (hi j hj)))
      apply sum_congr
      intro i h
      have hh : j = to i ↔ i = inv j :=
        ⟨fun e => e ▸ (hit i h).symm, fun e => e ▸ (hti j hj).symm⟩
      simp only [hh]

/-- Congruence of signed integers, including negative frequencies. -/
def Cong (q : Nat) (a b : Int) := a % q = b % q
instance (q a b) : Decidable (Cong q a b) := inferInstanceAs (Decidable (_ = _))

theorem cong_iff {q a b} : Cong q a b ↔ (q : Int) ∣ a-b :=
  Int.emod_eq_emod_iff_emod_sub_eq_zero.trans Int.dvd_iff_emod_eq_zero.symm

theorem Cong.add {q a b c d} (h : Cong q a b) (h' : Cong q c d) : Cong q (a+c) (b+d) := by
  unfold Cong at *
  rw [Int.add_emod, h, h', ← Int.add_emod]

theorem Cong.mul {q a b c d} (h : Cong q a b) (h' : Cong q c d) : Cong q (a*c) (b*d) := by
  unfold Cong at *
  rw [Int.mul_emod, h, h', ← Int.mul_emod]

theorem Cong.neg {q a b} (h : Cong q a b) : Cong q (-a) (-b) := by
  apply cong_iff.mpr
  obtain ⟨z,hz⟩ := cong_iff.mp h
  exact ⟨-z,by grind⟩

theorem Cong.reduce {q r a b} (h : Cong q a b) (hd : r ∣ q) : Cong r a b :=
  cong_iff.mpr (Int.dvd_trans (Int.natCast_dvd_natCast.mpr hd) (cong_iff.mp h))

def rep (q : Nat) (x : Int) := (x % q).toNat

theorem rep_eq {q} (hq : 0 < q) (x : Int) : ((rep q x : Nat) : Int) = x % q :=
  Int.toNat_of_nonneg (Int.emod_nonneg x (by omega))

theorem rep_lt {q} (hq : 0 < q) (x : Int) : rep q x < q := by
  have := rep_eq hq x
  have := Int.emod_lt_of_pos x (by omega : (0 : Int) < q)
  omega

theorem rep_cong {q} (hq : 0 < q) (x : Int) : Cong q (rep q x) x := by
  simp [Cong, rep_eq hq]

theorem cong_rep_eq {q a b} (h : Cong q a b) : rep q a = rep q b := congrArg Int.toNat h

theorem rep_small {q a : Nat} (h : a < q) : rep q a = a := by
  simp [rep, ← Int.natCast_emod, Nat.mod_eq_of_lt h]

theorem cong_small {q a b : Nat} (ha : a < q) (hb : b < q) :
    Cong q a b ↔ a = b := by
  simp [Cong, ← Int.natCast_emod, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb, Int.natCast_inj]

theorem cong_gcd {q a b} (h : Cong q a b) : Int.gcd a q = Int.gcd b q := by
  obtain ⟨z,hz⟩ := cong_iff.mp h
  have hh : a = b + z*q := by grind
  simp [hh]

def UnitAt (q : Nat) (a : Int) := Int.gcd a q = 1
instance (q a) : Decidable (UnitAt q a) := inferInstanceAs (Decidable (_ = _))

theorem unitAt_congr {q a b} (h : Cong q a b) : UnitAt q a ↔ UnitAt q b := by
  simp only [UnitAt, cong_gcd h]

theorem unitAt_mul {q a b} : UnitAt q (a*b) ↔ UnitAt q a ∧ UnitAt q b := by
  change (a*b).natAbs.Coprime q ↔ a.natAbs.Coprime q ∧ b.natAbs.Coprime q
  rw [Int.natAbs_mul, Nat.coprime_mul_iff_left]

theorem unitAt_product {q r a} : UnitAt (q*r) a ↔ UnitAt q a ∧ UnitAt r a :=
  Nat.coprime_mul_iff_right

theorem bezout_nat (a b : Nat) : ∃ x y : Int, (a.gcd b : Int) = a*x + b*y := by
  induction a, b using Nat.gcd.induction with
  | H0 n => exact ⟨0,1,by simp⟩
  | H1 a b _ ih =>
    obtain ⟨x,y,he⟩ := ih
    refine ⟨y-(b/a : Nat)*x,x,?_⟩
    rw [Nat.gcd_rec, he, Int.natCast_emod, Int.natCast_ediv]
    have := Int.mul_ediv_add_emod (b : Int) a
    grind

private theorem exists_inverse {q a} (h : UnitAt q a) : ∃ b, Cong q (a*b) 1 := by
  obtain ⟨x,y,he⟩ := bezout_nat a.natAbs q
  change a.natAbs.gcd q = 1 at h
  rw [h] at he
  rcases Int.natAbs_eq a with ha | ha
  · exact ⟨x,cong_iff.mpr ⟨-y,by grind⟩⟩
  · exact ⟨-x,cong_iff.mpr ⟨-y,by grind⟩⟩

noncomputable def inverse (q : Nat) (a : Int) : Int :=
  if h : UnitAt q a then Classical.choose (exists_inverse h) else 0

theorem inverse_spec {q a} (h : UnitAt q a) : Cong q (a*inverse q a) 1 := by
  simp only [inverse, dite_eq_left h]
  exact Classical.choose_spec (exists_inverse h)

theorem unitAt_of_inverse {q a b} (h : Cong q (a*b) 1) : UnitAt q a := by
  apply unitAt_mul.mp ((unitAt_congr h).mpr (by simp [UnitAt])) |>.1

theorem sum_unit_permutation {q} (hq : 0 < q) {u : Int} (hu : UnitAt q u)
    (f : Int → R) (hf : ∀ {a b}, Cong q a b → f a = f b) :
    sum q (fun a => f (u*a)) = sum q (fun a => f a) := by
  let v := inverse q u
  let to := fun a : Nat => rep q (u*a)
  let inv := fun a : Nat => rep q (v*a)
  have cancel (c d : Int) (h : Cong q (c*d) 1) (i : Nat) (hi : i < q) :
      rep q (c*(rep q (d*i) : Int)) = i := by
    have hc := (show Cong q c c from rfl).mul (rep_cong hq (d*i))
    have hd := h.mul (show Cong q (i : Int) i from rfl)
    rw [Int.mul_assoc,Int.one_mul] at hd
    exact (cong_rep_eq (hc.trans hd)).trans (rep_small hi)
  have h := inverse_spec hu
  have h' : Cong q (v*u) 1 := by simpa only [v,Int.mul_comm (inverse q u) u] using h
  exact (sum_congr fun a _ => (hf (rep_cong hq (u*a))).symm).trans
    (sum_bijection (fun a => f a) to inv (fun _ _ => rep_lt hq _) (fun _ _ => rep_lt hq _)
      (cancel v u h') (cancel u v h))


end CharacterQuotientExceptional1Plus1
