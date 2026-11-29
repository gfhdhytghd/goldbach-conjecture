import KroneckerAntipodal1Plus1.Convolution
import Init.Data.Nat.Sqrt.Lemmas

namespace KroneckerAntipodal1Plus1
open Std Lean.Grind

variable {R : Type} [CommRing R]

def TruePrime (p : Nat) : Prop := 2 ≤ p ∧ ∀ d : Fin p, d.val ∣ p → d.val = 1

instance (p : Nat) : Decidable (TruePrime p) :=
  inferInstanceAs (Decidable (2 ≤ p ∧ ∀ d : Fin p, d.val ∣ p → d.val = 1))

def Goldbach (N : Nat) : Prop := ∃ p q, TruePrime p ∧ TruePrime q ∧ p+q = N

def primePart (f : Nat → R) (m : Nat) : R := if TruePrime m then f m else 0

def ProperPower (m : Nat) : Prop := ∃ p k : Nat, TruePrime p ∧ m = p^(k+2)

theorem proper_power_not_prime {m} (h : ProperPower m) : ¬TruePrime m := by
  obtain ⟨p,k,hp,rfl⟩ := h
  intro hprime
  have less : p < p^(k+2) := by
    simpa using Nat.pow_lt_pow_right hp.1 (show 1 < k+2 by omega)
  have div : p ∣ p^(k+2) := by rw [Nat.pow_succ]; exact Nat.dvd_mul_left ..
  have one : p = 1 := hprime.2 ⟨p,less⟩ div
  have := hp.1
  omega

def powerLoss (N : Nat) (f : Nat → R) : R :=
  sumTo (N-1) fun m =>
    if TruePrime m ∧ TruePrime (N-m) then 0 else f m*f (N-m)

theorem strip_to_true_primes (N : Nat) (f : Nat → R) :
    conv N f f = conv N (primePart f) (primePart f) + powerLoss N f := by
  unfold conv powerLoss
  rw [← sumTo_add]
  apply sumTo_congr
  intro m _ _
  by_cases a : TruePrime m <;> by_cases b : TruePrime (N-m) <;>
    simp [primePart, a, b] <;> grind

/-- For Mangoldt-supported data the discarded terms have a proper-power endpoint. -/
theorem loss_endpoint {N : Nat} {f : Nat → R}
    (support : ∀ n, f n ≠ 0 → TruePrime n ∨ ProperPower n) {m : Nat}
    (nz : f m*f (N-m) ≠ 0) :
    ¬(TruePrime m ∧ TruePrime (N-m)) ↔ ProperPower m ∨ ProperPower (N-m) := by
  have l : f m ≠ 0 := fun e => nz (by rw [e]; grind)
  have r : f (N-m) ≠ 0 := fun e => nz (by rw [e]; grind)
  have a := support m l
  have b := support (N-m) r
  have am := @proper_power_not_prime m
  have an := @proper_power_not_prime (N-m)
  grind only

theorem true_prime_model_annihilation {D g} (c : OddQuadratic D g) (w : Nat → R) :
    conv (2*D) (splitWeight g (primePart w)) (splitWeight g (primePart w)) = 0 :=
  binary_annihilation c _

theorem thirty_has_two_true_primes : Goldbach 30 := ⟨7,23,by decide,by decide,rfl⟩

theorem fifteen_splits_thirty_oppositely :
    jacobi15 (residue 15 7) = -1 ∧ jacobi15 (residue 15 23) = 1 := by decide

theorem no_odd_ten (g : Int → Int) : ¬OddQuadratic 10 g :=
  square_minus_one_excludes_odd 3 (by decide)

theorem spectral_sign_of_annihilation {D g} (c : OddQuadratic D g)
    (w : Nat → R) (main z₁ z₂ rest : R)
    (expansion : conv (2*D) (splitWeight g w) (splitWeight g w) =
      main + z₂ - 2*z₁ + rest) :
    z₂ - 2*z₁ = -main-rest := by
  rw [binary_annihilation c] at expansion
  grind

theorem pure_twist_spectral_sum {D g} (c : OddQuadratic D g)
    (w : Nat → R) (z₂ rest : R)
    (expansion : conv (2*D) (twist g w) (twist g w) = z₂+rest) :
    z₂ = -conv (2*D) (unitWeight D w) (unitWeight D w) - rest := by
  rw [twisted_square c] at expansion
  grind

/-- A block collects the entire signed height sum belonging to two primitive
    conductors. It may include arbitrarily many zeros; only the conductor list is finite. -/
structure ZeroBlock (R : Type) where
  left : Nat
  right : Nat
  value : R

def blockSum (b : List (ZeroBlock R)) : R := (b.map ZeroBlock.value).sum

def lowBlockSum (Q : Nat) (b : List (ZeroBlock R)) : R :=
  blockSum (b.filter (fun z => decide (z.left ≤ Q ∧ z.right ≤ Q)))

def PureAt (q : Nat) (b : List (ZeroBlock R)) : Prop :=
  ∀ z ∈ b, 0 < z.left ∧ z.left ∣ q ∧ 0 < z.right ∧ z.right ∣ q

theorem lowBlockSum_eq {q Q} (hq : 0 < q) (cap : q ≤ Q) {b : List (ZeroBlock R)}
    (purity : PureAt q b) : lowBlockSum Q b = blockSum b := by
  unfold lowBlockSum
  congr 1
  apply List.filter_eq_self.mpr
  intro z hz
  obtain ⟨_,l,_,r⟩ := purity z hz
  exact decide_eq_true ⟨Nat.le_trans (Nat.le_of_dvd hq l) cap,
                         Nat.le_trans (Nat.le_of_dvd hq r) cap⟩

def lowZ₂ (N : Nat) (blocks : Nat → List (ZeroBlock R)) : R :=
  sumTo N.sqrt (fun q => lowBlockSum N.sqrt (blocks q))

theorem exact_conductor_cutoff {N : Nat} {blocks : Nat → List (ZeroBlock R)}
    (purity : ∀ q, 0 < q → q ≤ N.sqrt → PureAt q (blocks q)) :
    lowZ₂ N blocks = sumTo N.sqrt (fun q => blockSum (blocks q)) :=
  sumTo_congr fun q hp hq => lowBlockSum_eq hp hq (purity q hp hq)

theorem twisted_conductor_exceeds_window {D d : Nat} (hD : 2 < D) (hd : 0 < d) :
    (2*D).sqrt < d*D := by
  have h := Nat.sqrt_le (2*D)
  have lt : (2*D).sqrt < D := by
    apply Classical.byContradiction
    intro no
    have large := Nat.mul_le_mul (Nat.le_of_not_gt no) (Nat.le_of_not_gt no)
    have strict : 2*D < D*D := Nat.mul_lt_mul_of_pos_right hD (by omega)
    omega
  have hle : 1*D ≤ d*D := Nat.mul_le_mul_right D hd
  omega

section Ordered
variable [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

theorem split_bounds (g : Int → Int) (w : Nat → R) (n : Nat) (hw : 0 ≤ w n) :
    0 ≤ splitWeight g w n ∧ splitWeight g w n ≤ 2*w n := by
  unfold splitWeight
  split <;> grind

theorem split_exceeds_unit_bound {g : Int → Int} {w : Nat → R} {n : Nat}
    (selected : g n = 1) (hw : 0 < w n) : w n < splitWeight g w n := by
  simp only [splitWeight, selected, ite_true]; grind

theorem dominated_convolution_lower_bound (N : Nat) (f v : Nat → R)
    (dom : ∀ m, f m ≤ v m) : 2*conv N f v-conv N v v ≤ conv N f f := by
  have id : conv N f f + conv N v v = conv N f v + conv N v f +
      conv N (fun m => v m-f m) (fun m => v m-f m) := by
    unfold conv
    repeat rw [← sumTo_add]
    exact sumTo_congr fun _ _ _ => by grind
  rw [conv_comm N v f] at id
  have nn (k) : 0 ≤ sumTo k (fun m => (v m-f m)*(v (N-m)-f (N-m))) := by
    induction k with
    | zero => simp [sumTo]
    | succ k ih =>
      have l := dom (k+1)
      have r := dom (N-(k+1))
      have term := OrderedRing.mul_nonneg (show 0 ≤ v (k+1)-f (k+1) by grind)
        (show 0 ≤ v (N-(k+1))-f (N-(k+1)) by grind)
      simp only [sumTo]; grind
  unfold conv at id ⊢
  have := nn (N-1)
  grind

omit [IsLinearOrder R] [OrderedRing R] in
theorem prime_pair_of_positive {N} {w : Nat → R}
    (h : 0 < conv N (primePart w) (primePart w)) : Goldbach N := by
  apply Classical.byContradiction
  intro no
  have hz : conv N (primePart w) (primePart w) = 0 := by
    unfold conv
    rw [← sumTo_zero (R := R) (N-1)]
    apply sumTo_congr
    intro m hm hn
    by_cases a : TruePrime m
    · have b : ¬TruePrime (N-m) := fun b => no ⟨m,N-m,a,b,by omega⟩
      simp [primePart, b] <;> grind
    · simp [primePart, a] <;> grind
  rw [hz] at h
  exact Std.lt_irrefl h

/-- The order budget covers twice the pole-zero sum, minus the other corrections,
    plus the actual cost of removing every pair with a nonprime endpoint. -/
theorem prime_pair_of_low_conductor_bound {N} (w : Nat → R)
    (blocks : Nat → List (ZeroBlock R)) (main mixed rest budget : R)
    (purity : ∀ q, 0 < q → q ≤ N.sqrt → PureAt q (blocks q))
    (expansion : conv N w w = main +
      sumTo N.sqrt (fun q => blockSum (blocks q)) - 2*mixed + rest)
    (nuisance : 2*mixed-rest+powerLoss N w ≤ budget)
    (gap : budget-main < lowZ₂ N blocks) : Goldbach N := by
  apply prime_pair_of_positive (w := w)
  rw [exact_conductor_cutoff purity] at gap
  have split := strip_to_true_primes N w
  grind

/-- The finite prefix and each large-target spectral inequality are separate hypotheses. -/
theorem low_conductor_bound_implies_strong_binary_goldbach (threshold : Nat)
    (finiteRange : ∀ N, 4 ≤ N → N % 2 = 0 → N < threshold → Goldbach N)
    (large : ∀ N, 4 ≤ N → N % 2 = 0 → threshold ≤ N →
      ∃ (w : Nat → R) (blocks : Nat → List (ZeroBlock R)) (main mixed rest budget : R),
        (∀ q, 0 < q → q ≤ N.sqrt → PureAt q (blocks q)) ∧
        conv N w w = main + sumTo N.sqrt (fun q => blockSum (blocks q)) - 2*mixed + rest ∧
        2*mixed-rest+powerLoss N w ≤ budget ∧ budget-main < lowZ₂ N blocks) :
    ∀ N, 4 ≤ N → N % 2 = 0 → Goldbach N := by
  intro N hn he
  by_cases small : N < threshold
  · exact finiteRange N hn he small
  · obtain ⟨w,b,M,m,r,E,pure,expand,err,gap⟩ := large N hn he (by omega)
    exact prime_pair_of_low_conductor_bound w b M m r E pure expand err gap

end Ordered
end KroneckerAntipodal1Plus1
