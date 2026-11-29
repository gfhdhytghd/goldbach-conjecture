import ChenBonferroniGRH.Bonferroni

namespace ChenBonferroniGRH

def partialSeries (t : Nat → Rat) : Nat → Rat
  | 0 => 0
  | n+1 => partialSeries t n + t n

theorem prefix_mono {t : Nat → Rat} (h : ∀ i, 0 ≤ t i) {i j : Nat} (hij : i ≤ j) :
    partialSeries t i ≤ partialSeries t j := by
  induction j with
  | zero =>
    have : i = 0 := by omega
    subst i
    exact Rat.le_refl
  | succ j ih =>
    by_cases hit : i = j+1
    · subst i; exact Rat.le_refl
    · have h₁ := ih (by omega)
      have h₂ := h j
      simp only [partialSeries]
      grind

/-- A nonnegative series represents its supremum. These bounds hold for every
    finite tail, hence also in the order completion of the rationals. -/
theorem series_tail {t : Nat → Rat} (hpos : ∀ i, 0 ≤ t i) (n : Nat) (C : Rat)
    (hC : 0 ≤ C) (step : ∀ j, n ≤ j → t j+C*t (j+1) ≤ C*t j) (k : Nat) :
    partialSeries t k ≤ partialSeries t n + C*t n := by
  by_cases hk : k ≤ n
  · have h := prefix_mono hpos hk
    have e := Rat.mul_nonneg hC (hpos n)
    grind
  · have inv (j : Nat) : partialSeries t (n+j) + C*t (n+j) ≤ partialSeries t n + C*t n := by
      induction j with
      | zero => exact Rat.le_refl
      | succ j ih =>
        have h := step (n+j) (by omega)
        change partialSeries t (n+j) + t (n+j) + C*t (n+j+1) ≤ _
        grind
    have h := inv (k-n)
    have heq : n+(k-n) = k := by omega
    rw [heq] at h
    have hp := Rat.mul_nonneg hC (hpos k)
    grind

theorem div_le_of {a b c : Rat} (hb : 0 < b) (h : a ≤ c*b) : a/b ≤ c := by
  apply Rat.le_of_mul_le_mul_right (c := b) _ hb
  rwa [Rat.div_mul_cancel (by grind)]

theorem le_div_of {a b c : Rat} (hb : 0 < b) (h : c*b ≤ a) : c ≤ a/b := by
  apply Rat.le_of_mul_le_mul_right (c := b) _ hb
  rwa [Rat.div_mul_cancel (by grind)]

def expTerm (x : Rat) (k : Nat) := x^k / fac k
def expSum (x : Rat) (n : Nat) := partialSeries (expTerm x) n

private theorem exp_nonneg {x : Rat} (hx : 0 ≤ x) (k : Nat) : 0 ≤ expTerm x k :=
  Rat.mul_nonneg (Rat.pow_nonneg hx) (Rat.le_of_lt (Rat.inv_pos.mpr (fac_pos k)))

private theorem exp_ratio (x : Rat) (j : Nat) :
    expTerm x (j+1)*((j : Rat)+1) = expTerm x j*x := by
  have h₁ := fac_pos j
  have h₂ := fac_pos (j+1)
  have h₃ := Rat.div_mul_cancel (a := x^(j+1)) (show fac (j+1) ≠ 0 by grind)
  have h₄ := Rat.div_mul_cancel (a := x^j) (show fac j ≠ 0 by grind)
  change expTerm x (j+1) * fac (j+1) = x^(j+1) at h₃
  change expTerm x j * fac j = x^j at h₄
  rw [fac, Rat.pow_succ] at h₃
  have eq := congrArg (· * x) h₄
  apply Rat.le_antisymm
  all_goals
    apply Rat.le_of_mul_le_mul_right (c := fac j) _ h₁
    grind

/-- Taylor lower and upper estimates of exp(x) on the nonnegative half-line. -/
theorem exp_taylor {x : Rat} (hx : 0 ≤ x) (n : Nat) (hn : 2*x ≤ (n : Rat)+1)
    (k : Nat) : expSum x k ≤ expSum x n + 2*expTerm x n := by
  apply series_tail (exp_nonneg hx) n 2 (by decide)
  intro j hj
  have h := exp_ratio x j
  have hj' := Rat.natCast_le_natCast.mpr hj
  have hm := Rat.mul_le_mul_of_nonneg_left
    (show 2*x ≤ (j : Rat)+1 by grind) (exp_nonneg hx j)
  apply Rat.le_of_mul_le_mul_right (c := (j : Rat)+1) _ (by
    have : 0 ≤ (j : Rat) := Rat.natCast_nonneg; grind)
  grind

theorem exp_lower {x : Rat} (hx : 0 ≤ x) {i j : Nat} (h : i ≤ j) :
    expSum x i ≤ expSum x j := prefix_mono (exp_nonneg hx) h

/-- log(x) for x≥1 via the atanh series with z=(x-1)/(x+1). -/
def logZ (x : Rat) := (x-1)/(x+1)
def oddDen (k : Nat) : Rat := 2*(k : Rat)+1
def logTerm (z : Rat) (k : Nat) := 2*z^(2*k+1)/oddDen k
def logSum (x : Rat) (k : Nat) := partialSeries (logTerm (logZ x)) k
def logUpper (x : Rat) (k : Nat) (C : Rat := 2) := logSum x k + C*logTerm (logZ x) k

private theorem odd_pos (k : Nat) : 0 < oddDen k := by
  have : 0 ≤ (k : Rat) := Rat.natCast_nonneg
  unfold oddDen
  grind

private theorem log_nonneg {z : Rat} (hz : 0 ≤ z) (k : Nat) : 0 ≤ logTerm z k := by
  exact Rat.mul_nonneg (Rat.mul_nonneg (by decide) (Rat.pow_nonneg hz))
    (Rat.le_of_lt (Rat.inv_pos.mpr (odd_pos k)))

private theorem log_ratio (z : Rat) (j : Nat) :
    logTerm z (j+1)*oddDen (j+1) = (logTerm z j*oddDen j)*z^2 := by
  simp only [logTerm, Rat.div_mul_cancel (show oddDen (j+1) ≠ 0 by have := odd_pos (j+1); grind),
    Rat.div_mul_cancel (show oddDen j ≠ 0 by have := odd_pos j; grind)]
  change 2*z^(2*j+1+2) = _
  rw [Rat.pow_succ, Rat.pow_succ]
  grind

theorem log_taylor {x C : Rat} (hz : 0 ≤ logZ x) (hC : 1 ≤ C)
    (hr : C*(logZ x)^2 ≤ C-1) (n k : Nat) : logSum x k ≤ logUpper x n C := by
  apply series_tail (log_nonneg hz) n C (by grind)
  intro j _
  have ho := odd_pos j
  have hp := log_nonneg hz j
  have rat := log_ratio (logZ x) j
  have hs : oddDen (j+1) = oddDen j+2 := by simp [oddDen]; grind
  have hu := Rat.mul_le_mul_of_nonneg_left hr (Rat.mul_nonneg hp (Rat.le_of_lt ho))
  have hc := Rat.mul_nonneg (show 0 ≤ C-1 by grind) hp
  have eq := congrArg (C * ·) rat
  apply Rat.le_of_mul_le_mul_right (c := oddDen (j+1)) _ (odd_pos _)
  rw [hs] at eq ⊢
  grind

theorem log_lower {x : Rat} (hz : 0 ≤ logZ x) {n k : Nat} (h : n ≤ k) :
    logSum x n ≤ logSum x k := prefix_mono (log_nonneg hz) h

/-- Logarithmic midpoint/trapezoid bounds used to sharpen the BJS numerator.
    They hold for every positive-order atanh prefix and hence for its limit. -/
theorem log_reciprocal_bounds {x : Rat} (hx : 1 ≤ x) (k : Nat) :
    2*(x-1)/(x+1) ≤ logSum x (k+1) ∧ logSum x (k+1) ≤ (x-1)*(x+1)/(2*x) := by
  let z := logZ x
  have hp : 0 < x+1 := by grind
  have h₀ : 0 ≤ z := Rat.mul_nonneg (by grind) (Rat.le_of_lt (Rat.inv_pos.mpr hp))
  have h₁ : z < 1 := (Rat.div_lt_iff hp).mpr (by grind)
  have hz : z*(x+1) = x-1 := Rat.div_mul_cancel (by grind)
  have pd := Rat.mul_pos (show 0 < 1-z by grind) (show 0 < 1+z by grind)
  have pd' : 0 < 1-z^2 := by grind
  let C : Rat := 1/(1-z^2)
  have hc : C*(1-z^2) = 1 := Rat.div_mul_cancel (by grind)
  have cpos : 0 ≤ C := Rat.le_of_lt (Rat.mul_pos (by decide) (Rat.inv_pos.mpr pd'))
  have hpz := Rat.mul_nonneg cpos (Rat.pow_nonneg (n := 2) h₀)
  have lo := log_lower (x := x) h₀ (show 1 ≤ k+1 by omega)
  have hi := log_taylor (x := x) (C := C) h₀ (by grind) (by change C*z^2 ≤ C-1; grind) 0 (k+1)
  have l₀ : logSum x 1 = 2*z := by simp [logSum,partialSeries,logTerm,oddDen,z]; grind
  have u₀ : logUpper x 0 C = C*(2*z) := by
    simp [logUpper,logSum,partialSeries,logTerm,oddDen,z]; grind
  rw [l₀] at lo
  rw [u₀] at hi
  have z₂ := congrArg (fun a : Rat => a^2) hz
  have hd : (1-z^2)*(x+1)^2 = 4*x := by grind
  have eq : (C*(2*z))*(2*x) = (x-1)*(x+1) := calc
    _ = z*C*((1-z^2)*(x+1)^2) := by rw [hd]; grind
    _ = z*(C*(1-z^2)*(x+1)^2) := by grind
    _ = (x-1)*(x+1) := by rw [hc]; have := congrArg (· *(x+1)) hz; grind
  constructor
  · have h := congrArg (2 * ·) hz
    apply Rat.le_trans (div_le_of hp (show 2*(x-1) ≤ (2*z)*(x+1) by grind)) lo
  · exact Rat.le_trans hi (le_div_of (by grind) (by rw [eq]; exact Rat.le_refl))

/-- Principal part of the rational upper numerator on 3≤s≤5; x=s-3. -/
def bjsCorrection (x : Rat) := x/2-1+2/(2+x)

theorem bjs_correction_formula {x : Rat} (hx : 0 ≤ x) :
    bjsCorrection x = x^2/(2*(2+x)) := by
  have hp : 0 < 2+x := by grind
  have hp' : 0 < 2*(2+x) := by grind
  have a := Rat.div_mul_cancel (a := 2) (show 2+x ≠ 0 by grind)
  have b := Rat.div_mul_cancel (a := x^2) (show 2*(2+x) ≠ 0 by grind)
  unfold bjsCorrection
  apply Rat.le_antisymm
  all_goals apply Rat.le_of_mul_le_mul_right _ hp'; grind

private theorem bjs_correction_step {x y : Rat} (hx : 0 ≤ x) (hy : x ≤ y) (k : Nat) :
    (y-x)*(logSum (1+x) (k+1)/(2+x)) ≤ bjsCorrection y-bjsCorrection x := by
  let r := logSum (1+x) (k+1)
  let t := x/(2*(1+x))
  let v := 2/((2+x)*(2+y))
  have px : 0 < 2+x := by grind
  have py : 0 < 2+y := by grind
  have pd := Rat.mul_pos px py
  have pt : 0 < 2*(1+x) := by grind
  have te : t*(2*(1+x)) = x := Rat.div_mul_cancel (by grind)
  have ve : v*((2+x)*(2+y)) = 2 := Rat.div_mul_cancel (by grind)
  have logU := (log_reciprocal_bounds (x := 1+x) (by grind) k).2
  have cap : r/(2+x) ≤ t := by
    apply div_le_of px
    have u := Rat.mul_le_mul_of_nonneg_right logU (Rat.le_of_lt pt)
    have eq := Rat.div_mul_cancel (a := (1+x-1)*(1+x+1)) (show 2*(1+x) ≠ 0 by grind)
    have e := congrArg (· *(2+x)) te
    apply Rat.le_of_mul_le_mul_right _ pt
    dsimp [r]
    grind
  have test : v ≤ 1/(2*(1+x)) := by
    apply le_div_of pt
    have sq := Rat.mul_nonneg hx hx
    have bigger := Rat.mul_le_mul_of_nonneg_left (show 2+x ≤ 2+y by grind) (Rat.le_of_lt px)
    have vp : 0 ≤ v := Rat.mul_nonneg (by decide) (Rat.le_of_lt (Rat.inv_pos.mpr pd))
    have hu := Rat.mul_le_mul_of_nonneg_left (show 4*(1+x) ≤ (2+x)*(2+y) by grind) vp
    grind
  have next : t ≤ 1/2-v := by
    have e := Rat.div_mul_cancel (a := 1) (show 2*(1+x) ≠ 0 by grind)
    have h := Rat.mul_le_mul_of_nonneg_right test (Rat.le_of_lt pt)
    apply Rat.le_of_mul_le_mul_right _ pt
    grind
  have secant : bjsCorrection y-bjsCorrection x = (y-x)*(1/2-v) := by
    have a := Rat.div_mul_cancel (a := 2) (show 2+x ≠ 0 by grind)
    have b := Rat.div_mul_cancel (a := 2) (show 2+y ≠ 0 by grind)
    have ae := congrArg (· *(2+y)) a
    have be := congrArg (· *(2+x)) b
    have ce := congrArg (· *(y-x)) ve
    apply Rat.le_antisymm
    all_goals
      apply Rat.le_of_mul_le_mul_right _ pd
      unfold bjsCorrection
      grind
  rw [secant]
  exact Rat.mul_le_mul_of_nonneg_left (Rat.le_trans cap next) (by grind)

def leftSum (f : Rat → Rat) (x : Rat) : List Rat → Rat
  | [] => 0
  | w :: ws => w*f x + leftSum f (x+w) ws

/-- Every left Riemann approximation of the published BJS integral, on any
    positive mesh, satisfies the rational envelope. -/
theorem bjs_riemann_upper (widths : List Rat) (x : Rat) (hx : 0 ≤ x)
    (hw : ∀ w ∈ widths, 0 ≤ w) (k : Nat) :
    leftSum (fun u => logSum (1+u) (k+1)/(2+u)) x widths ≤
    bjsCorrection (x+total widths id) - bjsCorrection x := by
  induction widths generalizing x with
  | nil => simp [leftSum,total,Rat.add_zero]; grind
  | cons w ws ih =>
    have wpos := hw w (by simp)
    have hr := ih (x+w) (by grind) (fun v hv => hw v (by simp [hv]))
    have hl := bjs_correction_step hx (show x ≤ x+w by grind) k
    have eq : x+(w+total ws id) = x+w+total ws id := by grind
    simp only [leftSum,total,id_eq,eq]
    grind

/-- Euler's constant is the sum of 1/j-log(1+1/j). The inner rational
    approximants here use z=1/(2j+1) exactly, for j=i+1. -/
def harmonicX (i : Nat) : Rat := 1/((i : Rat)+1)
def harmonicZ (i : Nat) : Rat := 1/(2*(i : Rat)+3)
def gammaTerm (depth i : Nat) := harmonicX i - partialSeries (logTerm (harmonicZ i)) (depth+1)
def gammaSum (count depth : Nat) := partialSeries (gammaTerm depth) count

private theorem harmonic_bounds (i : Nat) :
    0 < harmonicZ i ∧ harmonicZ i ≤ 1/3 ∧
    harmonicZ i*(2*(i : Rat)+3) = 1 ∧ harmonicX i*((i : Rat)+1) = 1 := by
  have hi : 0 ≤ (i : Rat) := Rat.natCast_nonneg
  have hp : 0 < 2*(i : Rat)+3 := by grind
  simp only [harmonicX, harmonicZ]
  exact ⟨Rat.mul_pos (by decide) (Rat.inv_pos.mpr hp), div_le_of hp (by grind),
    Rat.div_mul_cancel (by grind), Rat.div_mul_cancel (by grind)⟩

private theorem harmonic_log_arg (i : Nat) :
    logZ (1+harmonicX i) = harmonicZ i := by
  obtain ⟨_,_,h,h'⟩ := harmonic_bounds i
  have hpos : 0 < harmonicX i := by
    have hi : 0 ≤ (i : Rat) := Rat.natCast_nonneg
    exact Rat.mul_pos (by decide) (Rat.inv_pos.mpr (by grind))
  unfold logZ
  have hcancel := Rat.div_mul_cancel (a := 1+harmonicX i-1) (show 1+harmonicX i+1 ≠ 0 by grind)
  have i₁ := congrArg (harmonicZ i * ·) h'
  have i₂ := congrArg (harmonicX i * ·) h
  grind

private theorem gamma_term_range (i d : Nat) :
    0 ≤ gammaTerm d i ∧ gammaTerm d i ≤ harmonicX i - harmonicX (i+1) := by
  obtain ⟨hz,hthird,hzi,hxi⟩ := harmonic_bounds i
  obtain ⟨_,_,_,hxj⟩ := harmonic_bounds (i+1)
  simp only [Rat.natCast_add, Rat.natCast_ofNat] at hxj
  let z := harmonicZ i
  let C := 1+z
  have hsq := Rat.mul_le_mul_of_nonneg_left hthird (Rat.le_of_lt hz)
  have hcub := Rat.mul_le_mul_of_nonneg_left hsq (Rat.le_of_lt hz)
  have htail := log_taylor (x := 1+harmonicX i) (C := C)
    (by rw [harmonic_log_arg]; exact Rat.le_of_lt hz)
    (by dsimp [C,z]; grind) (by rw [harmonic_log_arg]; dsimp [C,z]; grind) 0 (d+1)
  have hlo := log_lower (x := 1+harmonicX i) (n := 1)
    (by rw [harmonic_log_arg]; exact Rat.le_of_lt hz) (show 1 ≤ d+1 by omega)
  simp only [logUpper, logSum, harmonic_log_arg, partialSeries, logTerm, oddDen, C,z,
    Nat.mul_zero, Nat.zero_add, Rat.pow_one] at htail hlo
  simp only [gammaTerm, partialSeries, logTerm, oddDen]
  have hi : 0 ≤ (i : Rat) := Rat.natCast_nonneg
  constructor
  · have aux : (1+harmonicZ i)*(2*harmonicZ i) ≤ harmonicX i := by
      apply Rat.le_of_mul_le_mul_right (c := (i : Rat)+1) _ (by grind)
      have hmul := congrArg (harmonicZ i * ·) hzi
      grind
    grind
  · have aux : harmonicX (i+1) ≤ 2*harmonicZ i := by
      apply Rat.le_of_mul_le_mul_right (c := (i : Rat)+2) _ (by grind)
      grind
    grind

/-- Uniform harmonic/logarithm tail, independent of the Taylor depth. -/
theorem gamma_tail (n j d : Nat) :
    gammaSum n d ≤ gammaSum (n+j) d ∧
    gammaSum (n+j) d ≤ gammaSum n d + harmonicX n - harmonicX (n+j) := by
  constructor
  · exact prefix_mono (fun i => (gamma_term_range i d).1) (by omega)
  · induction j with
    | zero => grind
    | succ j ih =>
      have h := (gamma_term_range (n+j) d).2
      change gammaSum (n+j) d + gammaTerm d (n+j) ≤ _
      grind

def gammaLow (n d : Nat) := partialSeries
  (fun i => harmonicX i-logUpper (1+harmonicX i) d) n

theorem gamma_lower (n d k : Nat) : gammaLow n d ≤ gammaSum n k := by
  induction n with
  | zero => exact Rat.le_refl
  | succ n ih =>
    obtain ⟨hp,hl,_,_⟩ := harmonic_bounds n
    have hsq := Rat.mul_le_mul_of_nonneg_left hl (Rat.le_of_lt hp)
    have hu := log_taylor (x := 1+harmonicX n) (C := 2)
      (by rw [harmonic_log_arg]; exact Rat.le_of_lt hp) (by decide)
      (by rw [harmonic_log_arg]; grind) d (k+1)
    unfold logSum at hu
    rw [harmonic_log_arg] at hu
    change gammaLow n d + _ ≤ gammaSum n k + gammaTerm k n
    unfold gammaTerm
    grind

/-- Finite two-sided enclosures of Euler's constant. Every sufficiently deep
    harmonic/logarithm rectangle lies in the displayed rational interval. -/
theorem gamma_enclosure (n d j k : Nat) :
    gammaLow n d ≤ gammaSum (n+j) (d+k) ∧
    gammaSum (n+j) (d+k) ≤ gammaSum n d + harmonicX n := by
  have tails := gamma_tail n j (d+k)
  have lo := gamma_lower n d (d+k)
  have upper (m : Nat) : gammaSum m (d+k) ≤ gammaSum m d := by
    induction m with
    | zero => exact Rat.le_refl
    | succ m ih =>
      have h := partial_cmp m
      change gammaSum m (d+k) + gammaTerm (d+k) m ≤ gammaSum m d + gammaTerm d m
      unfold gammaTerm
      grind
  have hi := upper n
  have hpos : 0 ≤ harmonicX (n+j) := by
    have : 0 ≤ ((n+j : Nat) : Rat) := Rat.natCast_nonneg
    exact Rat.mul_nonneg (by decide) (Rat.le_of_lt (Rat.inv_pos.mpr (by grind)))
  grind
where
  partial_cmp (m : Nat) : partialSeries (logTerm (harmonicZ m)) (d+1) ≤
      partialSeries (logTerm (harmonicZ m)) (d+k+1) :=
    prefix_mono (log_nonneg (Rat.le_of_lt (harmonic_bounds m).1)) (by omega)

end ChenBonferroniGRH
