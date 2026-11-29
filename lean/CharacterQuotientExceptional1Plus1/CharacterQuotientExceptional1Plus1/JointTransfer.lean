import CharacterQuotientExceptional1Plus1.PrimePairs

namespace CharacterQuotientExceptional1Plus1
open Std Lean.Grind
attribute [local instance] Semiring.natCast

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

/-- The two separate energies pay for a possible coherent sum of the errors. -/
theorem joint_bessel (xs : List Nat) (active : Nat → Bool) (reg minor : Nat → R)
    (H : R) (nonneg : 0 ≤ H)
    (gap : ∀ n ∈ xs, active n = true → H ≤ -(reg n + minor n)) :
    (xs.countP active : R)*H^2 ≤
      2*(total xs (fun n => reg n ^ 2) + total xs (fun n => minor n ^ 2)) := by
  induction xs with
  | nil => simp [total,Semiring.natCast_zero,Semiring.zero_mul]; grind only
  | cons n xs ih =>
    have tail := ih (fun m hm => gap m (by simp [hm]))
    have diff := OrderedRing.sq_nonneg (a := reg n - minor n)
    have a := OrderedRing.sq_nonneg (a := reg n)
    have b := OrderedRing.sq_nonneg (a := minor n)
    by_cases h : active n = true
    · have := sq_mono nonneg (gap n (by simp) h)
      simp [total,h,Semiring.natCast_succ] at tail ⊢
      grind only
    · simp [total,h] at tail ⊢
      grind only

private theorem cover (xs : List Nat) (bad : Nat → Bool) :
    xs.countP exceptional ≤ xs.countP bad + xs.countP (fun n => exceptional n && !(bad n)) := by
  induction xs with
  | nil => simp
  | cons n xs ih =>
    cases h : bad n <;> cases e : exceptional n <;> simp [h,e] <;> omega

/-- Finite transfer for the even two-genuine-prime exception count. The input weight
may also contain proper prime powers. On a missing integer those terms are stripped exactly. -/
theorem joint_goldbach_transfer (xs : List Nat) (bad : Nat → Bool) (f main reg minor : Nat → R)
    {H : R} (hH : 0 < H) {S C D x : Nat}
    (support : ∀ m, f m ≠ 0 → Prime m ∨ ProperPrimePower m)
    (split : ∀ n ∈ xs, convolution n f = main n + reg n + minor n)
    (majorGap : ∀ n ∈ xs, 4 ≤ n → n % 2 = 0 → bad n = false → H ≤ main n - powerMass n f)
    (discard : xs.countP bad * S ≤ D*x)
    (energy : (2*(total xs (fun n => reg n ^ 2) + total xs (fun n => minor n ^ 2)))*(S : R)
      ≤ ((C*x : Nat) : R)*H^2) : xs.countP exceptional * S ≤ (C+D)*x := by
  let active := fun n => exceptional n && !(bad n)
  have gap (n : Nat) (hn : n ∈ xs) (ha : active n = true) : H ≤ -(reg n + minor n) := by
    obtain ⟨ex,good⟩ : exceptional n = true ∧ bad n = false := by simpa [active] using ha
    obtain ⟨lo,even,missing⟩ := (exceptional_iff n).mp ex
    have fourier := split n hn
    rw [convolution_eq_powerMass support missing] at fourier
    have := majorGap n hn lo even good
    grind only
  have charged := joint_bessel xs active reg minor H (by grind) gap
  have mul := OrderedRing.mul_le_mul_of_nonneg_right charged (show (0 : R) ≤ (S : R) by grind)
  have hs : 0 < H^2 := by have := OrderedRing.mul_pos hH hH; grind only
  have good : xs.countP active * S ≤ C*x := by
    apply OrderedRing.le_of_natCast_le_natCast (R := R)
    apply (Field.IsOrdered.mul_le_mul_iff_of_pos_right hs).mp
    simp only [Semiring.natCast_mul] at *
    grind only
  have covers := Nat.mul_le_mul_right S (cover xs bad)
  change xs.countP exceptional * S ≤ (xs.countP bad + xs.countP active)*S at covers
  rw [Nat.add_mul] at covers ⊢
  omega

def block (x : Nat) := List.range' (x+1) x
def E (X : Nat) := (List.range' 1 X).countP exceptional
def scale (d k : Nat) := 2^(k/d)

theorem E_mono {X Y : Nat} (h : X ≤ Y) : E X ≤ E Y :=
  (List.range'_sublist_right (s := 1) (step := 1) |>.mpr h).countP_le

theorem E_double (x : Nat) : E (2*x) = E x + (block x).countP exceptional := by
  unfold E block
  rw [show 2*x = x+x by omega, ← List.range'_append_1, List.countP_append, Nat.add_comm 1 x]

theorem four_is_represented : hasPrimePair 4 = true ∧ E 4 = 0 := by decide

theorem dyadic_aggregation {d s K : Nat} (hs : s < d)
    (blockBound : ∀ k, (block (2^k)).countP exceptional*(scale d k)^s ≤ K*2^k)
    (Y : Nat) (hy : 4 ≤ Y) :
    (E Y)^d ≤ (d*K*2^d*2^(d-s))^d * Y^(d-s) := by
  have hd : 0 < d := by omega
  have chunk (j : Nat) (i : Nat) (hi : i ≤ d) :
      E (2^(d*j+i)) ≤ E (2^(d*j)) + i*(K*2^d*2^((d-s)*j)) := by
    induction i with
    | zero => simp
    | succ i ih =>
      have hc := blockBound (d*j+i)
      have prev := ih (by omega)
      have div : j ≤ (d*j+i)/d := (Nat.le_div_iff_mul_le hd).mpr (by rw [Nat.mul_comm j d]; omega)
      have lower := Nat.pow_le_pow_left (Nat.pow_le_pow_right (by decide : 0 < 2) div) s
      have expEq : d*j = (d-s)*j + j*s := by
        have add : d-s+s = d := by omega
        simpa only [Nat.add_mul, Nat.mul_comm s j] using (congrArg (· * j) add).symm
      have ub : 2^(d*j+i) ≤ 2^d * 2^((d-s)*j) * (2^j)^s := by
        rw [← Nat.pow_mul, ← Nat.pow_add, ← Nat.pow_add]
        apply Nat.pow_le_pow_right (by decide)
        omega
      have cost : (block (2^(d*j+i))).countP exceptional ≤ K*2^d*2^((d-s)*j) := by
        apply Nat.le_of_mul_le_mul_right (c := (2^j)^s) _ (Nat.pow_pos (Nat.pow_pos (by decide)))
        exact Nat.le_trans (Nat.mul_le_mul_left _ lower) (Nat.le_trans hc
          (Nat.le_trans (Nat.mul_le_mul_left K ub) (Nat.le_of_eq (by ac_rfl))))
      rw [show d*j+(i+1) = (d*j+i)+1 by omega, Nat.pow_succ, Nat.mul_comm _ 2, E_double]
      rw [Nat.succ_mul]
      omega
  have grouped (j : Nat) : E (2^(d*j)) ≤ d*K*2^d*2^((d-s)*j) := by
    induction j with
    | zero => simp; change E 1 ≤ _; rw [show E 1 = 0 by decide]; omega
    | succ j ih =>
      have c := chunk j d (Nat.le_refl d)
      rw [Nat.mul_succ, Nat.mul_succ (d-s), Nat.pow_add 2 ((d-s)*j) (d-s)]
      have unit : 2 ≤ 2^(d-s) := Nat.le_trans (by decide : 2 ≤ 2^1)
        (Nat.pow_le_pow_right (by decide) (by omega))
      have inc := Nat.mul_le_mul_left (d*K*2^d*2^((d-s)*j)) unit
      have eq : d*(K*2^d*2^((d-s)*j)) = d*K*2^d*2^((d-s)*j) := by ac_rfl
      rw [eq] at c
      rw [← Nat.mul_assoc]
      omega
  let j := Y.log2/d
  have low : d*j ≤ Y.log2 := by simpa [j, Nat.mul_comm] using Nat.div_mul_le_self Y.log2 d
  have high : Y.log2 < d*(j+1) := by
    have split := Nat.mod_add_div Y.log2 d
    have rem := Nat.mod_lt Y.log2 hd
    change Y.log2 < d*(Y.log2/d+1)
    rw [Nat.mul_succ]
    omega
  have lo := Nat.le_trans (Nat.pow_le_pow_right (by decide : 0 < 2) low)
      (Nat.log2_self_le (by omega : Y ≠ 0))
  have up := Nat.le_trans (Nat.le_of_lt (Nat.lt_log2_self (n := Y)))
      (Nat.pow_le_pow_right (by decide : 0 < 2) (show Y.log2+1 ≤ d*(j+1) by omega))
  have bound := Nat.le_trans (E_mono up) (grouped (j+1))
  have expanded : d*K*2^d*2^((d-s)*(j+1)) = (d*K*2^d*2^(d-s))*2^((d-s)*j) := by
    rw [Nat.mul_succ, Nat.pow_add]
    ac_rfl
  rw [expanded] at bound
  have id : (2^((d-s)*j))^d = (2^(d*j))^(d-s) := by
    rw [← Nat.pow_mul, ← Nat.pow_mul]
    congr 1
    ac_rfl
  have power := Nat.pow_le_pow_left bound d
  rw [Nat.mul_pow, id] at power
  exact Nat.le_trans power (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left lo _))

 /-- The range below the first analytic block is covered by its length. -/
theorem from_eventual_blocks {d s C start : Nat} (hs : s < d)
    (bound : ∀ k, start ≤ k →
      (block (2^k)).countP exceptional * (scale d k)^s ≤ C*2^k)
    {Y : Nat} (hY : 4 ≤ Y) :
    (E Y)^d ≤ (d*(C+(2^start)^s)*2^d*2^(d-s))^d * Y^(d-s) := by
  apply dyadic_aggregation hs _ Y hY
  intro k
  by_cases h : start ≤ k
  · exact Nat.le_trans (bound k h) (Nat.mul_le_mul_right _ (by omega))
  · have count : (block (2^k)).countP exceptional ≤ 2^k := by
      simpa [block] using List.countP_le_length (l := block (2^k)) (p := exceptional)
    have e : k/d ≤ start := Nat.le_trans (Nat.div_le_self k d) (by omega)
    have l := Nat.pow_le_pow_left (Nat.pow_le_pow_right (by decide : 0 < 2) e) s
    have a := Nat.mul_le_mul count l
    simpa only [scale, Nat.add_mul, Nat.mul_comm (2^k) ((2^start)^s)] using
      (Nat.le_trans a (show 2^k*(2^start)^s ≤ (C+(2^start)^s)*2^k by
        rw [Nat.add_mul, Nat.mul_comm (2^k)]; omega))

end CharacterQuotientExceptional1Plus1
