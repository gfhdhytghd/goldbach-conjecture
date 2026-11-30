import VectorSieveShort1Plus1.Weights
import VectorSieveShort1Plus1.Energy
import VectorSieveShort1Plus1.Scales

namespace VectorSieveShort1Plus1
open Std Lean.Grind
attribute [local instance] Semiring.natCast

def window (x h : Nat) : List Nat :=
  (List.range' (x+1) h).filter fun n => decide (4 ≤ n ∧ n % 2 = 0)

theorem mem_window {x h n : Nat} :
    n ∈ window x h ↔ x < n ∧ n ≤ x+h ∧ 4 ≤ n ∧ n % 2 = 0 := by
  simp only [window, List.mem_filter, List.mem_range'_1, decide_eq_true_eq]; omega

def pairOK (n Y m : Nat) : Bool :=
  primeTest m && primeTest (n-m) && decide (Y < n-m ∧ n-m ≤ 2*Y)

def pairs (n Y : Nat) : List Nat := (List.range (n+1)).filter (pairOK n Y)

def Represents (n Y : Nat) : Prop :=
  ∃ p q, Prime p ∧ Prime q ∧ n = p + q ∧ Y < p ∧ p ≤ 2*Y

/-- The reflected core lies inside the dyadic strip for every target of the piece.
The shifted inequalities avoid natural subtraction at the left endpoint. -/
theorem common_core {u h Y n m : Nat} (hn : u < n ∧ n ≤ u+h)
    (hm : u+h < m+2*Y ∧ m+Y ≤ u) : Y < n-m ∧ n-m ≤ 2*Y := by omega

theorem pair_witness {n Y : Nat} (h : 0 < (pairs n Y).length) : Represents n Y := by
  obtain ⟨m, hm⟩ := List.length_pos_iff_exists_mem.mp h
  simp only [pairs, pairOK, List.mem_filter, List.mem_range, Bool.and_eq_true,
    primeTest_iff, decide_eq_true_eq] at hm
  exact ⟨n-m, m, hm.2.1.2, hm.2.1.1, by omega, hm.2.2⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem concrete_window : ∀ n ∈ window 100 32, 2 ≤ (pairs n 35).length ∧ Represents n 35 := by
  have checked : (window 100 32).all (fun n => decide (2 ≤ (pairs n 35).length)) = true := by
    decide +kernel
  intro n hn
  have count : 2 ≤ (pairs n 35).length := _root_.of_decide_eq_true (List.all_eq_true.mp checked n hn)
  exact ⟨count, pair_witness (by omega)⟩

variable {K : Type} [Field K] [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]

def bigPrime (w : Nat → K) (mask : Nat → Bool) (m : Nat) : K :=
  if mask m && primeTest m then w m else 0

omit [LT K] [LawfulOrderLT K] [OrderedRing K] in
theorem bigPrime_nonnegative {w : Nat → K} (pos : ∀ i, 0 ≤ w i) (mask : Nat → Bool)
    (i : Nat) : 0 ≤ bigPrime w mask i := by
  unfold bigPrime
  split <;> first | exact pos _ | exact Std.le_refl _

def smallPrime (w : Nat → K) (Y p : Nat) : K :=
  if primeTest p && decide (Y < p ∧ p ≤ 2*Y) then w p else 0

private theorem capped_sum (xs : List Nat) (test : Nat → Bool) (mass : Nat → K) (cap : K)
    (bound : ∀ i ∈ xs, mass i ≤ if test i then cap else 0) :
    total xs mass ≤ ((xs.filter test).length : K)*cap := by
  induction xs with
  | nil => simp [total, Semiring.natCast_zero, Semiring.zero_mul]
  | cons i xs ih =>
    have rest := ih (fun j hj => bound j (List.mem_cons_of_mem i hj))
    have one := bound i (by simp)
    cases hi : test i <;>
      simp [hi, total, Semiring.natCast_succ] at one rest ⊢ <;> grind

theorem prime_pair_count_cap (w : Nat → K) (mask : Nat → Bool) (Y n : Nat) {M : K}
    (pos : ∀ i, 0 ≤ w i) (cap : ∀ i ≤ n, w i ≤ M) :
    conv (bigPrime w mask) (smallPrime w Y) n ≤ ((pairs n Y).length : K)*M^2 := by
  apply capped_sum
  intro m hm
  have hm' := Nat.le_of_lt_succ (List.mem_range.mp hm)
  have hw := cap m hm'
  have hv := cap (n-m) (Nat.sub_le ..)
  have pm := pos m
  have pn := pos (n-m)
  have maxPos := Std.le_trans pm hw
  have a := OrderedRing.mul_le_mul_of_nonneg_right hw pn
  have b := OrderedRing.mul_le_mul_of_nonneg_left hv maxPos
  have sq : 0 ≤ M^2 := OrderedRing.sq_nonneg
  cases mask m <;> cases primeTest m <;> cases primeTest (n-m) <;>
    by_cases dy : Y < n-m ∧ n-m ≤ 2*Y <;>
    simp_all [bigPrime, smallPrime, pairOK] <;> grind

/-- Cost of the sparse difference between long upper and lower weights. In the
application the indicated indices are rough prime squares. -/
theorem sparse_vector_loss (a e s t : Nat → K) (n : Nat) (support : Nat → Bool)
    (cap : K) (cost : ∀ i ∈ List.range (n+1),
      e i*(s (n-i)+t (n-i)) ≤ if support i then cap else 0) :
    conv a (fun i => s i-t i) n - ((((List.range (n+1)).filter support).length : Nat) : K)*cap ≤
      conv (fun i => a i-e i) s n - conv (fun i => a i+e i) t n := by
  rw [coupled_vector_identity]
  have bound : conv e (fun i => s i+t i) n ≤ _ := capped_sum _ support _ cap cost
  grind

def logLoss (x a : Nat) : Nat := (x.log2 + 1)^a

/-- Both localized residuals are convolutions of the actual weights. A separate
exceptional list accommodates a one-sided lower bound for the major coefficient. -/
structure ModelBlock (w : Nat → K) (x h Y precision C D : Nat) where
  mask : Nat → Bool
  omega : Nat → K
  nu : Nat → K
  modelPos : Nat → K
  model : Nat → K
  longLower : ∀ i, omega i ≤ bigPrime w mask i
  shortLower : ∀ i, nu i ≤ smallPrime w Y i
  nonnegative : ∀ i, 0 ≤ modelPos i
  margin : K
  positive : 0 < margin
  massScale : (Y : K) ≤ (D : K)*margin
  poor : List Nat
  poorCount : poor.length * logLoss x precision ≤ C*h
  mainFloor : ∀ n ∈ window x h, n ∉ poor → 2*margin ≤ conv omega model n
  first : LocalPair (window x h) h
    (conv (bigPrime w mask) (fun i => nu i - modelPos i)) (fun _ => 0)
  second : LocalPair (window x h) h
    (conv omega (fun i => model i - modelPos i)) (fun _ => 0)
  saving : 2*(first.cap+second.cap)*(logLoss x precision : K) ≤ (C : K)*(h : K)*margin^2

/-- The model also bounds the convolution with the signed short minorant itself. -/
theorem model_block_main_and_goldbach (w : Nat → K) (pos : ∀ i, 0 ≤ w i)
    (mono : ∀ i j, i ≤ j → w i ≤ w j) {x h Y a C D : Nat} (b : ModelBlock w x h Y a C D) :
    ∃ E : List Nat, E ⊆ window x h ∧ E.Nodup ∧ E.length * logLoss x a ≤ 2*C*h ∧
      ∀ n ∈ window x h, n ∉ E → b.margin ≤ conv (bigPrime w b.mask) b.nu n ∧ Represents n Y ∧
        (Y : K) ≤ (D : K)*(((pairs n Y).length : K)*(w (x+h))^2) := by
  classical
  let xs := window x h
  let r := conv (bigPrime w b.mask) (fun i => b.nu i - b.modelPos i)
  let s := conv b.omega (fun i => b.model i - b.modelPos i)
  let err := fun n => r n - s n
  let O := outliers xs err b.margin
  let E := xs.filter (fun i => decide (i ∈ b.poor ∨ i ∈ O))
  have en := localized_two_term_bessel_parseval b.first b.second
  have zeroSub : (0 : K) - 0 = 0 := by grind
  have energyBound : total xs (fun i => (err i)^2) ≤ 2*(b.first.cap+b.second.cap) := by
    simpa only [coefficientEnergy, err, r, s, xs, zeroSub, Semiring.pow_succ,
      Semiring.pow_zero, Semiring.one_mul, Semiring.zero_mul, Semiring.add_zero] using en
  have charge := Std.le_trans (outlier_charge xs err (Std.le_of_lt b.positive)) energyBound
  let L := logLoss x a
  have scaled := OrderedRing.mul_le_mul_of_nonneg_right charge
    (OrderedRing.natCast_nonneg (R := K) (a := L))
  have save := b.saving
  change (O.length : K)*b.margin^2*(L : K) ≤ _ at scaled
  change _ * (L : K) ≤ _ at save
  have bound : (O.length : K)*(L : K) ≤ (C : K)*(h : K) := by
    apply (Field.IsOrdered.mul_le_mul_iff_of_pos_right
      (show 0 < b.margin^2 by have := OrderedRing.mul_pos b.positive b.positive; grind)).mp
    grind
  have small : O.length*L ≤ C*h := by
    apply Classical.byContradiction
    intro hn
    have cast := OrderedRing.natCast_lt_natCast_of_lt (R := K) _ _ (Nat.lt_of_not_ge hn)
    simp only [Semiring.natCast_mul] at cast
    grind
  have nd : E.Nodup := List.Pairwise.filter _ (List.Pairwise.filter _ (List.nodup_range' 1))
  have subset : E ⊆ b.poor ++ O := by
    intro i hi
    exact List.mem_append.mpr (of_decide_eq_true (List.mem_filter.mp hi).2)
  have len := nd.length_le_of_subset subset
  rw [List.length_append] at len
  have scaledLen := Nat.mul_le_mul_right L len
  rw [Nat.add_mul] at scaledLen
  have poor : b.poor.length * L ≤ C*h := b.poorCount
  refine ⟨E,List.filter_sublist.subset,nd,by change E.length*L ≤ 2*C*h; rw [Nat.mul_assoc]; omega,?_⟩
  intro n hn good
  have outside : ¬(n ∈ b.poor ∨ n ∈ O) := by
    intro bad
    exact good (List.mem_filter.mpr ⟨hn,decide_eq_true bad⟩)
  have close : ¬(err n < -b.margin ∨ b.margin < err n) := by
    intro bad
    exact outside (.inr (List.mem_filter.mpr ⟨hn,decide_eq_true bad⟩))
  have floor := b.mainFloor n hn (fun hi => outside (.inl hi))
  have pBig := bigPrime_nonnegative pos b.mask
  have transfer := nonnegative_model_lower (model := b.model) (b := b.nu) (nu := b.nu)
    pBig (fun _ => Std.le_refl _) b.longLower b.nonnegative n
  have flip : conv b.omega (fun i => b.modelPos i - b.model i) n = -s n := by
    dsimp [s]; rw [conv_sub_right, conv_sub_right]; grind
  rw [flip] at transfer
  change conv b.omega b.model n + r n + -s n ≤ _ at transfer
  change ¬(r n-s n < -b.margin ∨ b.margin < r n-s n) at close
  have minorant : b.margin ≤ conv (bigPrime w b.mask) b.nu n := by grind
  have mass := Std.le_trans minorant (conv_le_right pBig b.shortLower n)
  have hi := (mem_window.mp hn).2.1
  have cap := prime_pair_count_cap w b.mask Y n pos (fun i him => mono _ _ (Nat.le_trans him hi))
  have enough := Std.le_trans mass cap
  have nonempty : 0 < (pairs n Y).length := by
    by_cases zero : (pairs n Y).length = 0
    · rw [zero, Semiring.natCast_zero, Semiring.zero_mul] at enough
      have := b.positive
      grind
    · omega
  exact ⟨minorant, pair_witness nonempty, Std.le_trans b.massScale
    (OrderedRing.mul_le_mul_of_nonneg_left enough OrderedRing.natCast_nonneg)⟩

theorem model_block_goldbach (w : Nat → K) (pos : ∀ i, 0 ≤ w i)
    (mono : ∀ i j, i ≤ j → w i ≤ w j) {x h Y a C D : Nat} (b : ModelBlock w x h Y a C D) :
    ∃ E : List Nat, E ⊆ window x h ∧ E.Nodup ∧ E.length * logLoss x a ≤ 2*C*h ∧
      ∀ n ∈ window x h, n ∉ E → Represents n Y ∧
        (Y : K) ≤ (D : K)*(((pairs n Y).length : K)*(w (x+h))^2) := by
  obtain ⟨E,sub,nd,bound,good⟩ := model_block_main_and_goldbach w pos mono b
  exact ⟨E,sub,nd,bound,fun n hn he => (good n hn he).2⟩

/-- A sparse change in the two long weights leaves a positive vector coefficient
on the same good set that gives a count of genuine prime pairs. -/
theorem model_block_vector_goldbach (w : Nat → K) (pos : ∀ i, 0 ≤ w i)
    (mono : ∀ i j, i ≤ j → w i ≤ w j) {x h Y a C D : Nat} (b : ModelBlock w x h Y a C D)
    (e s t : Nat → K) (support : Nat → Bool) (cap : K)
    (pe : ∀ i, 0 ≤ e i) (ps : ∀ i, 0 ≤ s i) (pt : ∀ i, 0 ≤ t i)
    (splitShort : ∀ i, s i-t i = b.nu i)
    (cost : ∀ n ∈ window x h, ∀ i ∈ List.range (n+1),
      e i*(s (n-i)+t (n-i)) ≤ if support i then cap else 0)
    (budget : ∀ n ∈ window x h,
      2*((((List.range (n+1)).filter support).length : Nat) : K)*cap ≤ b.margin) :
    ∃ E : List Nat, E ⊆ window x h ∧ E.Nodup ∧ E.length * logLoss x a ≤ 2*C*h ∧
      ∀ n ∈ window x h, n ∉ E →
        let v := conv (fun i => bigPrime w b.mask i-e i) s n -
          conv (fun i => bigPrime w b.mask i+e i) t n
        b.margin ≤ 2*v ∧ v ≤ conv (bigPrime w b.mask) (smallPrime w Y) n ∧
          Represents n Y ∧ (Y : K) ≤ (D : K)*(((pairs n Y).length : K)*(w (x+h))^2) := by
  obtain ⟨E,sub,nd,size,good⟩ := model_block_main_and_goldbach w pos mono b
  refine ⟨E,sub,nd,size,?_⟩
  intro n hn he
  obtain ⟨main,pairsBound⟩ := good n hn he
  have sparse := sparse_vector_loss (bigPrime w b.mask) e s t n support cap (cost n hn)
  rw [show (fun i => s i-t i) = b.nu from funext splitShort] at sparse
  have loss := budget n hn
  have sandwich := vector_sieve_convolution_lower (l := fun i => bigPrime w b.mask i-e i)
    (u := fun i => bigPrime w b.mask i+e i) (bigPrime_nonnegative pos b.mask)
    (fun i => by have := pe i; grind) (fun i => by have := pe i; grind) ps pt
    (fun i => by rw [splitShort i]; exact b.shortLower i) n
  exact ⟨by grind, sandwich, pairsBound⟩

def FloorPower (t : Rat) (x h : Nat) := h^t.den ≤ x^t.num.toNat ∧ x^t.num.toNat < (h+1)^t.den

/-- Each piece uses the same dyadic summand scale. A final overlapping piece is allowed. -/
structure ModelCover (w : Nat → K) (x h Y a C D : Nat) where
  pieces : List (Nat × Nat)
  within : ∀ p ∈ pieces, x ≤ p.1 ∧ p.1+p.2 ≤ x+h
  covers : ∀ n ∈ window x h, ∃ p ∈ pieces, n ∈ window p.1 p.2
  lengthBound : (pieces.map Prod.snd).sum ≤ 2*h
  block : ∀ p ∈ pieces, Nonempty (ModelBlock w p.1 p.2 Y a C D)

private theorem union_budget (ps : List (Nat × Nat)) (E : Nat × Nat → List Nat) (L B : Nat)
    (bound : ∀ p ∈ ps, (E p).length*L ≤ B*p.2) :
    (ps.flatMap E).length*L ≤ B*(ps.map Prod.snd).sum := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    have top := bound p (by simp)
    have tail := ih (fun q hq => bound q (List.mem_cons_of_mem _ hq))
    simp only [List.flatMap_cons, List.length_append, Nat.add_mul, List.map_cons,
      List.sum_cons, Nat.mul_add]
    exact Nat.add_le_add top tail

theorem cover_goldbach (w : Nat → K) (pos : ∀ i, 0 ≤ w i)
    (mono : ∀ i j, i ≤ j → w i ≤ w j) {x h Y a C D : Nat} (cover : ModelCover w x h Y a C D) :
    ∃ E : List Nat, E ⊆ window x h ∧ E.Nodup ∧ E.length * logLoss x a ≤ 4*C*h ∧
      ∀ n ∈ window x h, n ∉ E → Represents n Y ∧
        (Y : K) ≤ (D : K)*(((pairs n Y).length : K)*(w (x+h))^2) := by
  classical
  let good (p : Nat × Nat) (E : List Nat) :=
    E.length * logLoss p.1 a ≤ 2*C*p.2 ∧
    ∀ n ∈ window p.1 p.2, n ∉ E → Represents n Y ∧
      (Y : K) ≤ (D : K)*(((pairs n Y).length : K)*(w (p.1+p.2))^2)
  have witnesses (p) (hp : p ∈ cover.pieces) : ∃ E, good p E := by
    obtain ⟨b⟩ := cover.block p hp
    obtain ⟨E,_,_,bound,rep⟩ := model_block_goldbach w pos mono b
    exact ⟨E,bound,rep⟩
  let bad (p : Nat × Nat) := if hp : p ∈ cover.pieces then (witnesses p hp).choose else []
  have spec (p) (hp : p ∈ cover.pieces) : good p (bad p) := by
    simpa only [bad, dite_eq_left hp] using (witnesses p hp).choose_spec
  let E := (window x h).filter fun i => decide (i ∈ cover.pieces.flatMap bad)
  have nd : E.Nodup := List.Pairwise.filter _ (List.Pairwise.filter _ (List.nodup_range' 1))
  have sub : E ⊆ cover.pieces.flatMap bad := fun _ hi => of_decide_eq_true (List.mem_filter.mp hi).2
  have budget := union_budget cover.pieces bad (logLoss x a) (2*C) (fun p hp => by
    have start := (cover.within p hp).1
    have hlog : x.log2 ≤ p.1.log2 := by
      by_cases hx : x = 0
      · simp [hx]
      · exact (Nat.le_log2 (by omega : p.1 ≠ 0)).mpr (Nat.le_trans (Nat.log2_self_le hx) start)
    have le : logLoss x a ≤ logLoss p.1 a := Nat.pow_le_pow_left (by omega) _
    exact Nat.le_trans (Nat.mul_le_mul_left _ le) (spec p hp).1)
  have lim := Nat.le_trans (Nat.mul_le_mul_right _ (nd.length_le_of_subset sub))
    (Nat.le_trans budget (Nat.mul_le_mul_left _ cover.lengthBound))
  have scale : 2*C*(2*h) = 4*C*h := by grind
  refine ⟨E,List.filter_sublist.subset,nd,by simpa only [scale] using lim,?_⟩
  intro n hn he
  obtain ⟨p,hp,hwindow⟩ := cover.covers n hn
  have clean : n ∉ bad p := fun hn' => he (List.mem_filter.mpr
    ⟨hn,decide_eq_true (List.mem_flatMap.mpr ⟨p,hp,hn'⟩)⟩)
  obtain ⟨witness,mass⟩ := (spec p hp).2 n hwindow clean
  have order := mono _ _ (cover.within p hp).2
  have prodBound := OrderedRing.mul_nonneg (a := w (x+h)-w (p.1+p.2))
    (b := w (x+h)+w (p.1+p.2)) (by grind) (by have := pos (p.1+p.2); grind)
  have square : (w (p.1+p.2))^2 ≤ (w (x+h))^2 := by grind
  exact ⟨witness, Std.le_trans mass (OrderedRing.mul_le_mul_of_nonneg_left
    (OrderedRing.mul_le_mul_of_nonneg_left square OrderedRing.natCast_nonneg) OrderedRing.natCast_nonneg)⟩

/-- Analytic interface on the true support, with a fixed density cost D at all precisions. -/
def AnalyticInput (base : Rat) (w : Nat → K) : Prop :=
  ∀ theta y eps : Rat, base < y → y < 1 → 0 < eps → eps < 1/100 →
    y*(1/9+2*eps) < theta → theta ≤ 1 →
    ∃ D : Nat, ∀ a : Nat, ∃ C x₀ : Nat, ∀ x h Y : Nat, x₀ ≤ x →
      FloorPower theta x h → FloorPower y x Y → Nonempty (ModelCover w x h Y a C D)

def DyadicGoldbach (w : Nat → K) (theta y : Rat) : Prop :=
  ∃ D : Nat, ∀ a : Nat, ∃ C x₀ : Nat, ∀ x h Y : Nat, x₀ ≤ x →
    FloorPower theta x h → FloorPower y x Y →
    ∃ E : List Nat, E ⊆ window x h ∧ E.Nodup ∧ E.length * logLoss x a ≤ C*h ∧
      ∀ n ∈ window x h, n ∉ E → Represents n Y ∧
        (Y : K) ≤ (D : K)*(((pairs n Y).length : K)*(w (x+h))^2)

theorem dyadic_goldbach_of_model_estimates (w : Nat → K) (pos : ∀ i, 0 ≤ w i)
    (mono : ∀ i j, i ≤ j → w i ≤ w j) {base theta : Rat} (hb : base < 1)
    (h : base/9 < theta) (ht : theta ≤ 1) (input : AnalyticInput base w) :
    ∃ y : Rat, base < y ∧ y < 1 ∧ DyadicGoldbach w theta y := by
  obtain ⟨y,eps,hy,h1,ep,ep',slack⟩ := choose_dyadic_scale hb h
  obtain ⟨D,est⟩ := input theta y eps hy h1 ep ep' slack ht
  refine ⟨y,hy,h1,D,fun a => ?_⟩
  obtain ⟨C,x₀,build⟩ := est a
  refine ⟨4*C,x₀,fun x h Y hx hh hY => ?_⟩
  obtain ⟨cover⟩ := build x h Y hx hh hY
  exact cover_goldbach w pos mono cover

theorem dyadic_7_120_of_model_estimates (w : Nat → K) (pos : ∀ i, 0 ≤ w i)
    (mono : ∀ i j, i ≤ j → w i ≤ w j) (theta : Rat) (lo : 7/120 < theta)
    (hi : theta ≤ 1) (input : AnalyticInput (21/40) w) :
    ∃ y : Rat, 21/40 < y ∧ y < 1 ∧ DyadicGoldbach w theta y :=
  dyadic_goldbach_of_model_estimates w pos mono (by decide +kernel) (by grind) hi input

theorem dyadic_13_225_of_model_estimates (w : Nat → K) (pos : ∀ i, 0 ≤ w i)
    (mono : ∀ i j, i ≤ j → w i ≤ w j) (theta : Rat) (lo : 13/225 < theta)
    (hi : theta ≤ 1) (input : AnalyticInput (13/25) w) :
    ∃ y : Rat, 13/25 < y ∧ y < 1 ∧ DyadicGoldbach w theta y :=
  dyadic_goldbach_of_model_estimates w pos mono (by decide +kernel) (by grind) hi input

/-- The count and the exceptional bound can both be stated with just naturals.
The bit length is an upper bound for the natural logarithm on positive indices. -/
def DyadicPrimeCount (theta y : Rat) : Prop :=
  ∃ D : Nat, ∀ a : Nat, ∃ C x₀ : Nat, ∀ x h Y : Nat, x₀ ≤ x →
    FloorPower theta x h → FloorPower y x Y →
    ∃ E : List Nat, E ⊆ window x h ∧ E.Nodup ∧ E.length * logLoss x a ≤ C*h ∧
      ∀ n ∈ window x h, n ∉ E → Represents n Y ∧
        Y ≤ D*((pairs n Y).length*((x+h).log2+1)^2)

theorem dyadic_count_of_weight_bound {theta y : Rat} {w : Nat → K}
    (pos : ∀ n, 0 ≤ w n) (cap : ∀ n, w n ≤ ((n.log2+1 : Nat) : K))
    (h : DyadicGoldbach w theta y) : DyadicPrimeCount theta y := by
  obtain ⟨D,precision⟩ := h
  refine ⟨D,fun a => ?_⟩
  obtain ⟨C,x₀,windows⟩ := precision a
  refine ⟨C,x₀,fun x h Y hx hh hy => ?_⟩
  obtain ⟨E,sub,nd,len,good⟩ := windows x h Y hx hh hy
  refine ⟨E,sub,nd,len,fun n hn he => ?_⟩
  obtain ⟨witness,weighted⟩ := good n hn he
  refine ⟨witness,?_⟩
  let k := (x+h).log2+1
  have limit : w (x+h) ≤ (k : K) := cap (x+h)
  have p := OrderedRing.mul_le_mul_of_nonneg_right limit (pos (x+h))
  have q := OrderedRing.mul_le_mul_of_nonneg_left limit (OrderedRing.natCast_nonneg (R := K) (a := k))
  have sq : (w (x+h))^2 ≤ (k : K)^2 := by grind
  have bound := Std.le_trans weighted (OrderedRing.mul_le_mul_of_nonneg_left
    (OrderedRing.mul_le_mul_of_nonneg_left sq OrderedRing.natCast_nonneg) OrderedRing.natCast_nonneg)
  change Y ≤ D*((pairs n Y).length*k^2)
  apply Classical.byContradiction
  intro denied
  have cast := OrderedRing.natCast_lt_natCast_of_lt (R := K) _ _ (Nat.lt_of_not_ge denied)
  simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul, Semiring.natCast_mul] at cast
  grind

theorem count_at_audited_scale (w : Nat → K) (pos : ∀ n, 0 ≤ w n)
    (mono : ∀ i j, i ≤ j → w i ≤ w j) (cap : ∀ n, w n ≤ ((n.log2+1 : Nat) : K))
    {base theta : Rat} (hb : base < 1) (lo : base/9 < theta) (hi : theta ≤ 1)
    (input : AnalyticInput base w) :
    ∃ y : Rat, base < y ∧ y < 1 ∧ DyadicPrimeCount theta y := by
  obtain ⟨y,hy,h1,bound⟩ := dyadic_goldbach_of_model_estimates w pos mono hb lo hi input
  exact ⟨y,hy,h1,dyadic_count_of_weight_bound pos cap bound⟩

end VectorSieveShort1Plus1
