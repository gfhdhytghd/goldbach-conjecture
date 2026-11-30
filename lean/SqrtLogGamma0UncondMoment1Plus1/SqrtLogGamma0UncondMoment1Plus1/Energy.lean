import SqrtLogGamma0UncondMoment1Plus1.Accounting

namespace AP5
open Std TrackQ Lean.Grind AH1 Dispersion AN5.Residues
attribute [local instance] Semiring.natCast

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

/-- Alpha squared is the envelope mass of a displacement cell. Cell weights
may depend on the individual target i, including for the prime-jump test. -/
def mixture (J : Nat) (alpha : Nat → R) (mask F : Nat → Nat → R) (i : Nat) : R :=
  probe J (fun j => alpha j * mask j i) (fun j => alpha j * F j i)

theorem envelope_bound (I J : Nat) (alpha : Nat → R) (mask F : Nat → Nat → R)
    (masks : ∀ j < J, ∀ i < I, (mask j i)^2 ≤ 1) (cap : R)
    (budget : ∀ j < J, energy I (F j) ≤ cap) :
    energy I (mixture J alpha mask F) ≤ (energy J alpha)^2 * cap := by
  have non : 0 ≤ energy J alpha := sum_nonneg (fun _ _ => OrderedRing.sq_nonneg)
  have point (i : Nat) (hi : i<I) :
      (mixture J alpha mask F i)^2 ≤ energy J alpha * sum J (fun j => (alpha j)^2*(F j i)^2) := by
    have ca := probe_lower J (fun j => alpha j*mask j i) (fun j => alpha j*F j i)
    have h : energy J (fun j => alpha j * mask j i) ≤ energy J alpha := by
      apply sum_mono
      intro j hj
      have b := OrderedRing.mul_le_mul_of_nonneg_left (masks j hj i hi)
        (OrderedRing.sq_nonneg (a := alpha j))
      grind only
    have w := OrderedRing.mul_le_mul_of_nonneg_right h (sum_nonneg (n := J)
      (fun j _ => OrderedRing.sq_nonneg (a := alpha j*F j i)))
    have expand : energy J (fun j => alpha j*F j i) =
        sum J (fun j => (alpha j)^2*(F j i)^2) := by
      apply sum_congr
      intro j _
      grind only
    change _ * energy J (fun j => alpha j*F j i) ≤ energy J alpha * energy J (fun j => alpha j*F j i) at w
    rw [expand] at w ca
    exact Std.le_trans ca w
  have total := sum_mono point
  rw [sum_scale, sum_swap] at total
  have line (j : Nat) : sum I (fun i => (alpha j)^2*(F j i)^2) =
      (alpha j)^2 * energy I (F j) := sum_scale .. 
  rw [sum_congr (fun j (_ : j<J) => line j)] at total
  have agg := sum_mono (n := J) (fun j hj =>
    OrderedRing.mul_le_mul_of_nonneg_left (budget j hj) (OrderedRing.sq_nonneg (a := alpha j)))
  rw [sum_scale_right] at agg
  have h := OrderedRing.mul_le_mul_of_nonneg_left agg non
  change energy I (mixture J alpha mask F) ≤ _ at total
  change _ ≤ energy J alpha*(energy J alpha*cap) at h
  grind only

omit [Field R] [LT R] [LawfulOrderLT R] [OrderedRing R] in
private theorem max_attained (n : Nat) (f : Nat → R) :
    ∃ j < n+1, ∀ i < n+1, f i ≤ f j := by
  induction n with
  | zero =>
    refine ⟨0,by omega,fun i hi => ?_⟩
    have e : i=0 := by omega
    subst i
    exact Std.le_refl _
  | succ n ih =>
    obtain ⟨j,hj,top⟩ := ih
    rcases (Std.le_total : f j ≤ f (n+1) ∨ f (n+1) ≤ f j) with h | h
    · refine ⟨n+1,by omega,fun i hi => ?_⟩
      by_cases e : i=n+1
      · rw [e]; exact Std.le_refl _
      · exact Std.le_trans (top i (by omega)) h
    · refine ⟨j,by omega,fun i hi => ?_⟩
      by_cases e : i=n+1
      · rwa [e]
      · exact top i (by omega)

def evenTarget (Y i : Nat) := 2*((Y+1)/2+i)
def blockSize (Y : Nat) := Y-(Y+1)/2+1

theorem even_mesh {Y i : Nat} (h : i < blockSize Y) :
    Y ≤ evenTarget Y i ∧ evenTarget Y i ≤ 2*Y ∧ 2 ∣ evenTarget Y i := by
  unfold evenTarget blockSize at *
  omega

def InBox (radius u t : R) := -radius ≤ u ∧ u ≤ radius ∧ -radius ≤ t ∧ t ≤ radius


/-- A finite probe on the physical even block. The real-variable analysis
constructs these quantities; integration over cells of identical hard arrays
is one realization. The proof uses neither zero ordinates nor their number. -/
structure Certificate (D : Nat → R → R → R) (Y : Nat) (width c B : R) where
  root : R
  positive : 0 < root
  root_eq : root^128=(Y:R)
  cells : Nat
  u : Nat → R
  t : Nat → R
  inBox : ∀ j < cells+1, InBox width (u j) (t j)
  alpha : Nat → R
  mask : Nat → Nat → R
  attenuates : ∀ j < cells+1, ∀ i < blockSize Y, (mask j i)^2 ≤ 1
  test : Nat → R
  signal : c*root^281 ≤ probe (blockSize Y)
    (mixture (cells+1) alpha mask (fun j i => D (evenTarget Y i) (u j) (t j))) test
  cost : energy (blockSize Y) test ≤ B*root^128
  normalized : energy (cells+1) alpha ≤ 1

theorem hard_of_certificate {D : Nat → R → R → R} {Y : Nat} {width c B : R}
    (hc : 0 ≤ c) (hb : 0 ≤ B) (h : Certificate D Y width c B) :
    ∃ r u t : R, 0 < r ∧ r^128=(Y:R) ∧ InBox width u t ∧
      c^2*r^434 ≤ B * energy (blockSize Y) (fun i => D (evenTarget Y i) u t) := by
  let F := fun j i => D (evenTarget Y i) (h.u j) (h.t j)
  obtain ⟨j,hj,top⟩ := max_attained h.cells (fun k => energy (blockSize Y) (F k))
  have en := envelope_bound (blockSize Y) (h.cells+1) h.alpha h.mask F h.attenuates _ top
  have q := AO5.probe_217 h.positive hc h.signal h.cost
  have na : 0 ≤ energy (h.cells+1) h.alpha := sum_nonneg (fun _ _ => OrderedRing.sq_nonneg)
  have s₁ := OrderedRing.mul_le_mul_of_nonneg_right h.normalized na
  have s₂ : (energy (h.cells+1) h.alpha)^2 ≤ 1 := by have := h.normalized; grind only
  have ne : 0 ≤ energy (blockSize Y) (F j) := sum_nonneg (fun _ _ => OrderedRing.sq_nonneg)
  have s₃ := OrderedRing.mul_le_mul_of_nonneg_right s₂ ne
  have cap : energy (blockSize Y) (mixture (h.cells+1) h.alpha h.mask F) ≤ energy (blockSize Y) (F j) := by
    grind only
  exact ⟨h.root,h.u j,h.t j,h.positive,h.root_eq,h.inBox j hj,
    Std.le_trans q (OrderedRing.mul_le_mul_of_nonneg_left cap hb)⟩

def Detected (D : Nat → R → R → R) (width : Nat → R) :=
  ∃ c B : R, 0 < c ∧ 0 < B ∧ ∀ start : Nat, ∃ Y ≥ start,
    Nonempty (Certificate D Y (width Y) c B)

/-- The three analytic constructions can have different constants and
different unbounded sequences. Their finite probe evidence implies a
displaced hard energy bound with exponent 434/128 on the original blocks. -/
theorem energy_dichotomy (RH : Prop) (Θ : R) (D : Nat → R → R → R) (width : Nat → R)
    (critical : RH → Detected D width)
    (moderate : ¬RH → Θ ≤ 13/16 → Detected D width)
    (jump : 13/16 < Θ → Detected D width) :
    ∃ c B : R, 0 < c ∧ 0 < B ∧ ∀ start : Nat, ∃ Y ≥ start, ∃ r u t : R,
      0 < r ∧ r^128=(Y:R) ∧ InBox (width Y) u t ∧
      c^2*r^434 ≤ B*energy (blockSize Y) (fun i => D (evenTarget Y i) u t) := by
  have h : Detected D width := by
    by_cases z : RH
    · exact critical z
    · by_cases small : Θ ≤ 13/16
      · exact moderate z small
      · exact jump (by grind only)
  obtain ⟨c,B,hc,hb,det⟩ := h
  refine ⟨c,B,hc,hb,fun start => ?_⟩
  obtain ⟨Y,hY,⟨cert⟩⟩ := det start
  exact ⟨Y,hY,hard_of_certificate (Std.le_of_lt hc) (Std.le_of_lt hb) cert⟩

end AP5
