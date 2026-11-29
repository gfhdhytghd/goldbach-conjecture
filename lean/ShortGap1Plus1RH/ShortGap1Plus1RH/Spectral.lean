import ShortGap1Plus1RH.Certificates

namespace ShortGap1Plus1RH

/-- Gaussian rationals for an effective quadrature of the bilateral Laplace
    transform. Every operation below stays in the exact rational field. -/
@[ext] structure Gaussian where
  re : Rat
  im : Rat

namespace Gaussian

def mul (u v : Gaussian) : Gaussian :=
  ⟨u.re*v.re-u.im*v.im, u.re*v.im+u.im*v.re⟩
def sub (u v : Gaussian) : Gaussian := ⟨u.re-v.re, u.im-v.im⟩
def normSq (u : Gaussian) : Rat := u.re^2+u.im^2

theorem norm_nonneg (u : Gaussian) : 0 ≤ u.normSq := by
  have := Lean.Grind.OrderedRing.sq_nonneg (a := u.re)
  have := Lean.Grind.OrderedRing.sq_nonneg (a := u.im)
  unfold normSq; grind

theorem norm_mul (u v : Gaussian) : (u.mul v).normSq = u.normSq*v.normSq := by
  unfold normSq mul; grind

end Gaussian

def poisson (t : Rat) : Rat := 4/(4+t^2)

private theorem denom_pos (t : Rat) : 0 < 4+t^2 := by
  have := Lean.Grind.OrderedRing.sq_nonneg (a := t)
  grind

def resolvent (t : Rat) : Gaussian := ⟨2/(4+t^2), -t/(4+t^2)⟩

/-- For step 1/m this is (1+(2+it)/m)⁻¹. -/
def eulerRatio (m t : Rat) : Gaussian :=
  let D := (m+2)^2+t^2
  ⟨(m*(m+2))/D, (-m*t)/D⟩

/-- The right-endpoint sum (1/m) ∑_{k=1}^N (1+(2+it)/m)^{-k}. -/
def laplaceSum (m t : Rat) : Nat → Gaussian
  | 0 => ⟨0,0⟩
  | n+1 =>
    let u := laplaceSum m t n
    (eulerRatio m t).mul ⟨u.re+1/m, u.im⟩

private theorem euler_den_pos {m t : Rat} (hm : 0 < m) : 0 < (m+2)^2+t^2 := by
  have hp := Rat.pow_pos (n := 2) (show (0 : Rat) < m+2 by grind)
  have := Lean.Grind.OrderedRing.sq_nonneg (a := t)
  grind

private theorem cancelRight {x y d : Rat} (hd : d ≠ 0) (h : x*d = y*d) : x = y := by
  simpa only [Rat.mul_assoc, Rat.mul_inv_cancel _ hd, Rat.mul_one] using congrArg (· * d⁻¹) h

private theorem resolvent_mul (t : Rat) :
    2*(resolvent t).re-t*(resolvent t).im = 1 ∧
    t*(resolvent t).re+2*(resolvent t).im = 0 := by
  have hd := Rat.ne_of_gt (denom_pos t)
  have hr := Rat.div_mul_cancel (a := 2) hd
  have hi := Rat.div_mul_cancel (a := -t) hd
  unfold resolvent
  constructor <;> apply cancelRight hd <;> grind

private theorem resolvent_norm (t : Rat) :
    (4+t^2)*(resolvent t).normSq = 1 := by
  obtain ⟨hre, him⟩ := resolvent_mul t
  have h : (2*(resolvent t).re-t*(resolvent t).im)^2 +
      (t*(resolvent t).re+2*(resolvent t).im)^2 = 1 := by
    rw [hre, him]; decide +kernel
  unfold Gaussian.normSq
  grind

private theorem euler_norm (m t : Rat) (hm : 0 < m) :
    ((m+2)^2+t^2)*(eulerRatio m t).normSq = m^2 := by
  have hd := Rat.ne_of_gt (euler_den_pos (t := t) hm)
  have hr := Rat.div_mul_cancel (a := m*(m+2)) hd
  have hi := Rat.div_mul_cancel (a := -m*t) hd
  unfold eulerRatio Gaussian.normSq
  apply cancelRight hd
  grind

private theorem euler_fixed (m t : Rat) (hm : 0 < m) :
    (eulerRatio m t).mul ⟨(resolvent t).re+1/m, (resolvent t).im⟩ = resolvent t := by
  obtain ⟨hre, him⟩ := resolvent_mul t
  have hd := Rat.ne_of_gt (euler_den_pos (t := t) hm)
  have hr := Rat.div_mul_cancel (a := m*(m+2)) hd
  have hi := Rat.div_mul_cancel (a := -m*t) hd
  have hunit := Rat.div_mul_cancel (a := 1) (Rat.ne_of_gt hm)
  apply Gaussian.ext <;> unfold eulerRatio Gaussian.mul <;>
    apply cancelRight hd <;> grind

private theorem iterate_error (m t : Rat) (hm : 0 < m) (n : Nat) :
    (laplaceSum m t (n+1)).sub (resolvent t) =
      (eulerRatio m t).mul ((laplaceSum m t n).sub (resolvent t)) := by
  have hf := euler_fixed m t hm
  have hr := congrArg Gaussian.re hf
  have hi := congrArg Gaussian.im hf
  simp only [Gaussian.mul] at hr hi
  apply Gaussian.ext <;> simp only [laplaceSum, Gaussian.mul, Gaussian.sub] <;> grind

private theorem euler_contraction (m t : Rat) (hm : 0 < m) :
    (m+2)*(eulerRatio m t).normSq ≤ m := by
  have he := euler_norm m t hm
  have hs := Lean.Grind.OrderedRing.sq_nonneg (a := t)
  have hd : m*(m+2) ≤ (m+2)^2+t^2 := by grind
  have h := Rat.mul_le_mul_of_nonneg_right hd (Gaussian.norm_nonneg (eulerRatio m t))
  apply Rat.le_of_mul_le_mul_left (c := m) _ hm
  grind

/-- A uniform tail bound for the rational approximations to the transform. -/
theorem euler_tail (m t : Rat) (hm : 0 < m) (n : Nat) :
    (m+2*(n : Rat))*((laplaceSum m t n).sub (resolvent t)).normSq ≤
      m*(resolvent t).normSq := by
  induction n with
  | zero =>
    simp only [laplaceSum, Gaussian.sub, Gaussian.normSq, Rat.natCast_ofNat]
    grind
  | succ n ih =>
    let tail := ((laplaceSum m t n).sub (resolvent t)).normSq
    let next := ((laplaceSum m t (n+1)).sub (resolvent t)).normSq
    have hn : 0 ≤ next := Gaussian.norm_nonneg _
    have recurrence : next = (eulerRatio m t).normSq*tail := by
      dsimp only [next, tail]; rw [iterate_error m t hm n, Gaussian.norm_mul]
    have hstep₀ := Rat.mul_le_mul_of_nonneg_right (euler_contraction m t hm)
      (Gaussian.norm_nonneg ((laplaceSum m t n).sub (resolvent t)))
    have hstep : (m+2)*next ≤ m*tail := by change _ ≤ m*tail at hstep₀; grind
    have dec : next ≤ tail := by
      apply Rat.le_of_mul_le_mul_left (c := m) _ hm
      grind
    have hscale := Rat.mul_le_mul_of_nonneg_left dec
      (Rat.mul_nonneg (by decide +kernel : (0 : Rat) ≤ 2) (Rat.natCast_nonneg (a := n)))
    change (m+2*(n : Rat))*tail ≤ _ at ih
    change (m+2*((n+1 : Nat) : Rat))*next ≤ _
    rw [Rat.natCast_add]
    grind

/-- At mesh 1/m and horizon m, the square error in the bilateral Fourier
    integral is at most 1/(1+2m), uniformly in the rational frequency t.
    The Euler quadrature uses no assumed orthogonality of frequencies. -/
theorem poisson_fourier_quadrature (m : Nat) (hm : 0 < m) (t : Rat) :
    (1+2*(m : Rat))*(2*(laplaceSum m t (m^2)).re-poisson t)^2 ≤ 1 := by
  have hmq := Rat.natCast_pos.mpr hm
  have ht := euler_tail (m : Rat) t hmq (m^2)
  rw [Rat.natCast_pow] at ht
  let err := (laplaceSum (m : Rat) t (m^2)).sub (resolvent t)
  have he : (1+2*(m : Rat))*err.normSq ≤ (resolvent t).normSq := by
    apply Rat.le_of_mul_le_mul_left (c := (m : Rat)) _ hmq
    change _ * err.normSq ≤ _ at ht
    grind
  have hq : poisson t = 2*(resolvent t).re := by unfold poisson resolvent; grind
  have him := Lean.Grind.OrderedRing.sq_nonneg (a := err.im)
  have hpoint : err.re^2 ≤ err.normSq := by unfold Gaussian.normSq; grind
  have hscale := Rat.mul_le_mul_of_nonneg_left hpoint (show (0 : Rat) ≤ 1+2*(m : Rat) by grind)
  have hsmall : 4*(resolvent t).normSq ≤ 1 := by
    have hsquare := Lean.Grind.OrderedRing.sq_nonneg (a := t)
    have h := Rat.mul_nonneg hsquare (Gaussian.norm_nonneg (resolvent t))
    have hid := resolvent_norm t
    grind
  rw [hq]
  have hreal : err.re = (laplaceSum (m : Rat) t (m^2)).re-(resolvent t).re := rfl
  have hh : 2*(laplaceSum (m : Rat) t (m^2)).re - 2*(resolvent t).re = 2*err.re := by
    rw [hreal]; grind
  rw [hh]
  calc
    _ = 4*((1+2*(m : Rat))*err.re^2) := by grind
    _ ≤ 4*(resolvent t).normSq :=
      Rat.mul_le_mul_of_nonneg_left (Rat.le_trans hscale he) (by decide +kernel)
    _ ≤ 1 := hsmall

def poissonGram (xs : List α) (height : α → Rat) (c : α → Gaussian) : Rat :=
  sumQ xs (fun i => sumQ xs (fun j => poisson (height i-height j) *
    ((c i).re*(c j).re + (c i).im*(c j).im)))

theorem poisson_gram_bound {xs : List α} (height logHeight : α → Rat) (c : α → Gaussian)
    (rows : ∀ i ∈ xs, sumQ xs (fun j => poisson (height i-height j)) ≤ logHeight i) :
    poissonGram xs height c ≤ sumQ xs (fun i => (c i).normSq*logHeight i) := by
  let K i j := poisson (height i-height j)
  have hpos (i j) : 0 ≤ K i j := by
    dsimp [K, poisson]
    rw [Rat.div_def]
    exact Rat.mul_nonneg (by decide +kernel) (Rat.le_of_lt (Rat.inv_pos.mpr (denom_pos _)))
  have hsym (i j) : K i j = K j i := by
    have : (height i-height j)^2 = (height j-height i)^2 := by grind
    simp only [K, poisson, this]
  have schur := finite_schur (xs := xs) (fun i => (c i).re) (fun i => (c i).im) hpos hsym
  exact Rat.le_trans schur (sumQ_mono (fun i hi =>
    Rat.mul_le_mul_of_nonneg_left (rows i hi) (Gaussian.norm_nonneg _)))

def fejerHat (t : Rat) : Rat := max 0 (1 - max t (-t)/bandwidth)

theorem fejerHat_control (t : Rat) :
    0 ≤ fejerHat t ∧ fejerHat t ≤ 1 ∧ fejerHat (-t) = fejerHat t := by
  unfold fejerHat bandwidth
  grind

/-- Exact box-overlap length on the frequency side of Plancherel. -/
theorem frequency_box_overlap (s : Rat) :
    max 0 (min (bandwidth/2) (s+bandwidth/2) - max (-bandwidth/2) (s-bandwidth/2)) =
      bandwidth*fejerHat s := by
  unfold bandwidth fejerHat
  unfold bandwidth
  grind

theorem fejerHat_support {t : Rat} (hout : bandwidth ≤ t ∨ t ≤ -bandwidth) :
    fejerHat t = 0 := by
  unfold bandwidth at hout
  unfold fejerHat bandwidth; grind

def bandGram (xs : List α) (h : α → Rat) (c : α → Gaussian) : Rat :=
  sumQ xs (fun i => sumQ xs (fun j => (poisson (h i-h j)*fejerHat (h i-h j)) *
    ((c i).re*(c j).re + (c i).im*(c j).im)))

theorem band_two_frequency :
    bandGram ([0,1] : List Rat) id (fun _ => ⟨1,0⟩) = 2+(8/5)*(1-1/bandwidth) ∧
    (2 : Rat) < 2+(8/5)*(1-1/bandwidth) := by decide +kernel

theorem band_gram_bound {xs : List α} (height logHeight : α → Rat) (c : α → Gaussian)
    (rows : ∀ i ∈ xs, sumQ xs (fun j => poisson (height i-height j)) ≤ logHeight i) :
    bandGram xs height c ≤ sumQ xs (fun i => (c i).normSq*logHeight i) := by
  let K i j := poisson (height i-height j)*fejerHat (height i-height j)
  have pos (s : Rat) : 0 ≤ poisson s := by
    unfold poisson; rw [Rat.div_def]
    exact Rat.mul_nonneg (by decide +kernel) (Rat.le_of_lt (Rat.inv_pos.mpr (denom_pos _)))
  have hpos (i j) : 0 ≤ K i j := Rat.mul_nonneg (pos _) (fejerHat_control _).1
  have hsym (i j) : K i j = K j i := by
    have h₁ : height j-height i = -(height i-height j) := by grind
    have h₂ : (-(height i-height j))^2 = (height i-height j)^2 := by grind
    dsimp only [K, poisson]
    rw [h₁, h₂, (fejerHat_control _).2.2]
  have hrow (i) (hi : i ∈ xs) : sumQ xs (K i) ≤ logHeight i := by
    apply Rat.le_trans (sumQ_mono ?_) (rows i hi)
    intro j _
    have := Rat.mul_le_mul_of_nonneg_left (fejerHat_control (height i-height j)).2.1
      (pos (height i-height j))
    dsimp only [K]; grind
  have h := finite_schur (xs := xs) (fun i => (c i).re) (fun i => (c i).im) hpos hsym
  exact Rat.le_trans h (sumQ_mono (fun i hi =>
    Rat.mul_le_mul_of_nonneg_left (hrow i hi) (Gaussian.norm_nonneg _)))

/-- Both signed halves of the zero list are in low ++ high. The inputs P,Tail
    bound the two positive-ordinate sums. No zero spacing or distinctness is
    assumed. All cross terms of the full list occur in the conclusion. -/
theorem truncated_zero_energy {low high : List α} {height logHeight : α → Rat}
    {c : α → Gaussian} {δ T ell piValue S P Tail : Rat}
    (hd : 0 ≤ δ) (ht : 0 ≤ T) (hpi : 0 ≤ piValue) (hsplit : δ*T = ell)
    (hlog : ∀ i, 0 ≤ logHeight i)
    (rows : ∀ i ∈ low ++ high,
      sumQ (low ++ high) (fun j => poisson (height i-height j)) ≤ logHeight i)
    (small : ∀ i ∈ low, (c i).normSq ≤ δ^2)
    (large : ∀ i ∈ high, (c i).normSq ≤ ell^2*(height i^2)⁻¹)
    (prefixSum : sumQ low logHeight ≤ 2*P)
    (tailSum : sumQ high (fun i => (height i^2)⁻¹*logHeight i) ≤ 2*Tail)
    (prefixCount : 2*piValue*P ≤ T*S^2)
    (tailCount : 2*piValue*T*Tail ≤ (1028/1000 : Rat)*S^2) :
    piValue*bandGram (low ++ high) height c ≤ (2028/1000 : Rat)*δ*ell*S^2 := by
  have h := band_gram_bound height logHeight c rows
  rw [sumQ_append] at h
  have hl := sumQ_mono (xs := low) (fun i hi =>
    Rat.mul_le_mul_of_nonneg_right (small i hi) (hlog i))
  rw [sumQ_scale] at hl
  have hh := sumQ_mono (xs := high) (fun i hi =>
    Rat.mul_le_mul_of_nonneg_right (large i hi) (hlog i))
  simp only [Rat.mul_assoc, sumQ_scale] at hh
  have lp := Rat.mul_le_mul_of_nonneg_left prefixSum
    (Lean.Grind.OrderedRing.sq_nonneg (a := δ))
  have hp := Rat.mul_le_mul_of_nonneg_left tailSum
    (Lean.Grind.OrderedRing.sq_nonneg (a := ell))
  have gram : bandGram (low ++ high) height c ≤ 2*(δ^2*P+ell^2*Tail) := by grind
  exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_left gram hpi)
    (zero_density_budget hd ht hsplit prefixCount tailCount)

end ShortGap1Plus1RH
