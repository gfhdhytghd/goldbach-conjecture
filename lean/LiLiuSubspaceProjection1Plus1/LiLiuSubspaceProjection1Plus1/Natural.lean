import LiLiuSubspaceProjection1Plus1.Sieve.Weights
import LiLiuSubspaceProjection1Plus1.Projection

namespace Window.Sieve
open Mask

/-- Any of these three independent elementary bounds majorizes (log N)^2
at the physical levels R=floor(N^(1/10)), D=R^2, N>exp(10). -/
def logSqEnvelope (N D R : Nat) : Rat :=
  min (100*(harmonic R)^2) (min (14*(N:Rat)/(D:Rat)^4)
                                ((N:Rat)/(2*(D:Rat)*N.log2)))

/-- Rational lower bound for the full singular series. -/
def densityFloor (N D : Nat) (even : 2∣N) : Rat :=
  max 1 (correction N (primeSites N D even)/2)

/-- Positive majorant for ||T_win||_HS/S. Formula (7) gives 99/14
as an upper bound for 2 pi times the integral of W(Nu)u^(-3). -/
def normEnvelope (N D R : Nat) (even : 2∣N) : Rat :=
  (99/14:Rat)*max (((pairs N).length:Rat)*logSqEnvelope N D R /
    (2*(N:Rat)*densityFloor N D even)) (1/6)

theorem effective_pair_mass (N D R : Nat) (even : 2∣N)
    (nn : 1<N) (hr : 0<R) (rd : R*R≤D) :
    ((pairs N).length:Rat)*logSqEnvelope N D R ≤ 215*(N:Rat)*densityFloor N D even := by
  let v := logSqEnvelope N D R
  let S := densityFloor N D even
  let c := correction N (primeSites N D even)
  let h := (harmonic R)^2
  have n : (0:Rat)<N := by exact_mod_cast (show 0<N by omega)
  have d : (0:Rat)<D := by exact_mod_cast (show 0<D by have := Nat.mul_pos hr hr; omega)
  have p : (0:Rat)<N.log2 := by
    exact_mod_cast (show 0<N.log2 by apply (Nat.le_log2 (by omega : N≠0)).mpr; simpa)
  have dd := Rat.pow_pos (n:=4) d
  have expPos := Rat.mul_pos (Rat.mul_pos (by decide : (0:Rat)<2) d) p
  have hp : 0<h := Rat.pow_pos (harmonic_positive hr)
  have cp : 0<c := corr_pos N _
  have s1 : (1:Rat)≤S := Std.left_le_max ..
  have corr : c≤2*S := by
    have half : c/2≤S := Std.right_le_max ..
    grind
  have v0 : 0≤v := by
    have t1 := Rat.mul_pos (show (0:Rat)<100 by decide) hp
    have t2 := (Rat.lt_div_iff dd).mpr (show (0:Rat)*(D:Rat)^4<14*N by grind)
    have t3 := (Rat.lt_div_iff expPos).mpr (show (0:Rat)*(2*(D:Rat)*N.log2)<N by grind)
    unfold v logSqEnvelope; grind
  have v1 : v≤100*h := by dsimp [v,logSqEnvelope,h]; grind
  have v2 : v≤14*N/(D:Rat)^4 := by dsimp [v,logSqEnvelope]; grind
  have v3 : v≤(N:Rat)/(2*(D:Rat)*N.log2) := by dsimp [v,logSqEnvelope]; grind
  have cost2 := Rat.mul_le_mul_of_nonneg_right v2 (Rat.le_of_lt dd)
  have cost3 := Rat.mul_le_mul_of_nonneg_right v3 (Rat.le_of_lt expPos)
  rw [Rat.div_mul_cancel (Rat.ne_of_gt dd)] at cost2
  rw [Rat.div_mul_cancel (Rat.ne_of_gt expPos)] at cost3
  have sieve := goldbach_harmonic_sieve N N D R even hr rd
  have card := pair_count N D even
  have cast : ((pairs N).length:Rat)≤(siftCount N N (primeSites N D even):Rat)+2*(D:Rat)*N.log2 := by
    exact_mod_cast (show (pairs N).length≤siftCount N N (primeSites N D even)+2*D*N.log2 by simpa [Nat.mul_assoc] using card)
  change (siftCount N N (primeSites N D even):Rat)≤(N:Rat)*c/h+(D:Rat)^4 at sieve
  have comb : ((pairs N).length:Rat)≤(N:Rat)*c/h+(D:Rat)^4+2*(D:Rat)*N.log2 := by grind only
  have mainpos := (Rat.lt_div_iff hp).mpr (show (0:Rat)*h<(N:Rat)*c by simpa using Rat.mul_pos n cp)
  have main := Rat.mul_le_mul_of_nonneg_left v1 (Rat.le_of_lt mainpos)
  have cancel := Rat.div_mul_cancel (a:=(N:Rat)*c) (b:=h) (Rat.ne_of_gt hp)
  have hc := Rat.mul_le_mul_of_nonneg_left corr (Rat.le_of_lt n)
  have hn := Rat.mul_le_mul_of_nonneg_left s1 (Rat.le_of_lt n)
  have final := Rat.mul_le_mul_of_nonneg_right comb v0
  change ((pairs N).length:Rat)*v≤215*(N:Rat)*S
  grind only

/-- Unconditional, arithmetic natural-scale operator majorant. No sieve
estimate, density table or operator estimate occurs in the hypotheses. -/
theorem natural_scale (N D R : Nat) (even : 2∣N)
    (nn : 1<N) (hr : 0<R) (rd : R*R≤D) : normEnvelope N D R even ≤ 761 := by
  have mass := effective_pair_mass N D R even nn hr rd
  let s := densityFloor N D even
  have big : 1≤s := Std.left_le_max ..
  have n : (0:Rat)<N := by exact_mod_cast (show 0<N by omega)
  have den := Rat.mul_pos (Rat.mul_pos (by decide : (0:Rat)<2) n) (show 0<s by grind)
  have cap : ((pairs N).length:Rat)*logSqEnvelope N D R/(2*(N:Rat)*s)≤215/2 := by
    apply Classical.byContradiction; intro bad
    have opp := (Rat.lt_div_iff den).mp (Rat.not_le.mp bad)
    change ((pairs N).length:Rat)*logSqEnvelope N D R≤215*(N:Rat)*s at mass
    grind
  let ratio := ((pairs N).length:Rat)*logSqEnvelope N D R/(2*(N:Rat)*s)
  change (99/14:Rat)*max ratio (1/6)≤761
  have mx : max ratio (1/6)≤215/2 := Std.max_le_iff.mpr ⟨cap,by decide +kernel⟩
  exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_left mx (by decide +kernel : (0:Rat)≤99/14)) (by decide +kernel)


/-- Integer tenth root, bounded by the search interval; the zero branch also
defines the level at N=0. -/
def level (N : Nat) : Nat→Nat
  | 0 => 0
  | n+1 => if (n+1)^10≤N then n+1 else level N n

theorem level_spec (N k : Nat) :
    level N k≤k ∧ (level N k)^10≤N ∧
    ∀ r≤k, r^10≤N → r≤level N k := by
  induction k with
  | zero => simp [level]
  | succ k ih =>
    by_cases ok : (k+1)^10≤N
    · simp [level,ok]; exact fun _ h _ => h
    · simp only [level,ok,ite_false]
      refine ⟨by omega,ih.2.1,?_⟩
      intro r bound pow
      have rk : r≤k := by by_cases eq : r=k+1 <;> simp_all <;> omega
      exact ih.2.2 r rk pow

def operatorMajor (N : Nat) (even : 2∣N) :=
  let r := level N N
  normEnvelope N (r*r) r even

theorem all_even_natural (N : Nat) (even : 2∣N) (nn : 1<N) : operatorMajor N even≤761 := by
  have r := (level_spec N N).2.2 1 (by omega) (by simpa using (show 1≤N by omega))
  exact natural_scale N _ (level N N) even nn (by omega) (Nat.le_refl _)

end Window.Sieve
