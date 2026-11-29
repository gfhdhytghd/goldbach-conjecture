import ShortGap1Plus1RH.Weights

namespace ShortGap1Plus1RH

def cells : List Nat := (List.range 56).map (· + 8)

/-- b=j/10, d=b(1-b). Lower rectangles in units of 1/10000. -/
def cellUnits (j i : Nat) : Nat :=
  let d := j*(10-j)
  min (10000*100*i^2/(d*128^2)) (10000*d*128^2/(100*(128-i)^2))

def leftUnits (j : Nat) : Nat := (cells.map (cellUnits j)).sum

theorem cover_grid :
    ([1,2,3,4,5].map leftUnits) = [104374,171184,203839,211017,207995] := by
  decide +kernel

theorem cover_mass : leftUnits 4 = 211017 := by decide +kernel

theorem weights_increasing : cells.all (fun i =>
    decide (cellUnits 4 i ≤ cellUnits 4 (i+1))) = true := by decide +kernel

/-- A lower atanh partial sum for log with a separate positive tail majorant. -/
def logSeries (terms : Nat) (z : Rat) : Rat :=
  sumQ (List.range terms) (fun j => 2*z^(2*j+1)/(2*j+1 : Nat))

def logTail (terms : Nat) (z : Rat) : Rat :=
  2*z^(2*terms+1)/((2*terms+1 : Nat)*(1-z^2))

theorem log_two_enclosure :
    (69314718055994/100000000000000 : Rat) < logSeries 16 (1/3) ∧
    logSeries 16 (1/3) + logTail 16 (1/3) < 69314718055995/100000000000000 := by
  decide +kernel

theorem sharp_coefficient_enclosure :
    (4162737962011/10^12 : Rat)*(69314718055995/10^14)^2 < 2 ∧
    2 < (4162737962012/10^12 : Rat)*(69314718055994/10^14)^2 := by
  decide +kernel

def atanSeries (terms : Nat) (z : Rat) : Rat :=
  sumQ (List.range terms) (fun j => (-1)^j*z^(2*j+1)/(2*j+1 : Nat))

theorem machin_lower :
    (314/100 : Rat) < 16*atanSeries 4 (1/5)-4*atanSeries 5 (1/239) := by
  decide +kernel

theorem uniform_endpoints :
    (4 : Rat)*(61*(694/1000))^2 < 2*60^2 ∧
    (2 : Rat) < 5*(69/100)^2 ∧
    (60*(694/1000) : Rat)^2/2^30 < 2/10^6 ∧
    5*(60*(694/1000) : Rat)^2/2^60 < 1/10^13 ∧
    (1+1/10^13 : Rat)*(15/16) < 1 ∧
    (1/10^13 : Rat) + (2/10^6)/(4*(314/100)) < 1/10^6 := by
  decide +kernel

def eta : Rat := 1/128
def centerSq : Rat := 6/25
def bandwidth : Rat := 2^22
def tubeRadius : Rat := 1/2048
def retention : Rat := (1-2*tubeRadius)*(1 - 4/((314/100)*bandwidth*tubeRadius))
def spectralCap : Rat := (2028/1000)*(2000001/1000000)/((1-eta)*(314/100)*retention)

theorem retention_budget : (9984/10000 : Rat) < retention ∧ retention ≤ 1 := by
  decide +kernel

theorem norm_budgets :
    spectralCap/4 < (571/1000 : Rat)^2 ∧
    (2/10^6 : Rat)/(4*centerSq*(1-eta)^2) < (15/10000 : Rat)^2 ∧
    (12/5 : Rat)*16^3/(eta*(1-eta)*2^60) < 1/10^6 ∧
    (571/1000 : Rat) + 15/10000 + 1/10^6 < 573/1000 ∧
    (573/1000 : Rat)^2 < 329/1000 ∧
    (329/1000 : Rat) < 211017/640000-2/10^5 := by
  decide +kernel

theorem poisson_row_budget {row logHeight zeta logCircle rem : Rat}
    (hrow : row ≤ logHeight + 2*(zeta+rem-logCircle/2))
    (hz : zeta ≤ 3/4) (hl : 5/3 ≤ logCircle)
    (hr : rem ≤ ((9/2)^2/4+3/2)/14^2) :
    row ≤ logHeight := by grind

/-- Lemma 2.6 of Chirre--Hagen is input via its two different weighted sums.
    prefix and tail count only the positive ordinates, including multiplicities. -/
theorem zero_density_budget {δ T ell piValue S low high : Rat}
    (hd : 0 ≤ δ) (ht : 0 ≤ T) (hsplit : δ*T = ell)
    (hlow : 2*piValue*low ≤ T*S^2)
    (hhigh : 2*piValue*T*high ≤ (1028/1000 : Rat)*S^2) :
    piValue*(2*(δ^2*low+ell^2*high)) ≤ (2028/1000 : Rat)*δ*ell*S^2 := by
  subst ell
  have hd2 := Rat.pow_nonneg (n := 2) hd
  have h₁ := Rat.mul_le_mul_of_nonneg_left hlow hd2
  have h₂ := Rat.mul_le_mul_of_nonneg_left hhigh (Rat.mul_nonneg hd2 ht)
  grind

/-- The two-frequency Gram sum for exp(-2|u|), frequencies 0 and 1. -/
theorem two_frequency_gram :
    (2 + 2*(4/(4+1^2)) : Rat) = 18/5 ∧ (2 : Rat) < 18/5 := by decide +kernel

theorem power_increment (a j : Nat) :
    a^(j+1)+(j+1)*a^j ≤ (a+1)^(j+1) := by
  induction j with
  | zero => simp [Nat.pow_succ]
  | succ j ih =>
    have h := Nat.mul_le_mul_right (a+1) ih
    simp only [Nat.pow_succ] at *
    grind

theorem same_exponent_spacing {a b k : Nat} (ha : 1 ≤ a) (hab : a < b) (hk : 2 ≤ k) :
    4*a^k ≤ (b^k-a^k)^2 := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j+2 := ⟨k-2, by omega⟩
  have inc : a^(j+2)+(j+1+1)*a^(j+1) ≤ (a+1)^(j+2) := power_increment a (j+1)
  have widen := Nat.pow_le_pow_left (show a+1 ≤ b by omega) (j+2)
  have mul := Nat.mul_le_mul_right (a^(j+1)) (show 2 ≤ j+1+1 by omega)
  have gap : 2*a^(j+1) ≤ b^(j+2)-a^(j+2) := by omega
  have sq := Nat.pow_le_pow_left gap 2
  rw [Nat.mul_pow, ← Nat.pow_mul] at sq
  have exp := Nat.pow_le_pow_right (show 0 < a by omega) (show j+2 ≤ (j+1)*2 by omega)
  exact Nat.le_trans (Nat.mul_le_mul_left 4 exp) sq

private theorem bin_steps {k : Nat} (hk : 15 ≤ k) :
    (k+1)^4 ≤ 2*k^4 ∧ (k+1)^2 ≤ 2*k^2 := by
  have h : 15*(k+1) ≤ 16*k := by omega
  have h₄ := Nat.pow_le_pow_left h 4
  have h₂ := Nat.pow_le_pow_left h 2
  rw [Nat.mul_pow, Nat.mul_pow] at h₄ h₂
  omega

private theorem dyadic_growth (j : Nat) :
    10^13 * (2*(60+j)^2) ≤ 2^(60+j) ∧
    694^4 * (60+j+1)^4 ≤ 4*2^(60+j) := by
  induction j with
  | zero => decide +kernel
  | succ j ih =>
    obtain ⟨hd, hL⟩ := ih
    have hs := (bin_steps (k := 60+j) (by omega)).2
    have hl := (bin_steps (k := 60+j+1) (by omega)).1
    rw [show 60+(j+1) = (60+j)+1 by omega, Nat.pow_succ 2]
    omega

/-- The range estimates also have a purely integer uniform certificate.
    Here 694(k+1)/1000 is an upper bound on log(n), k = floor(log₂ n). -/
theorem dyadic_range {n : Nat} (hn : analyticStart ≤ n) :
    4*(694*(n.log2+1))^2 ≤ 1000^2*width n ∧
    10^13*width n ≤ n ∧ (694*(n.log2+1))^4 ≤ 4*n := by
  have hn0 : n ≠ 0 := by intro h; subst n; exact (by decide +kernel : ¬ analyticStart ≤ 0) hn
  have hk : 60 ≤ n.log2 := (Nat.le_log2 hn0).2 hn
  have h2 := Nat.log2_self_le hn0
  have hd := dyadic_growth (n.log2-60)
  rw [show 60 + (n.log2-60) = n.log2 by omega] at hd
  have hscale : 60*(n.log2+1) ≤ 61*n.log2 := by omega
  have hs := Nat.pow_le_pow_left hscale 2
  rw [Nat.mul_pow, Nat.mul_pow] at hs
  unfold width
  rw [Nat.mul_pow 694 _ 2, Nat.mul_pow 694 _ 4]
  omega

end ShortGap1Plus1RH
