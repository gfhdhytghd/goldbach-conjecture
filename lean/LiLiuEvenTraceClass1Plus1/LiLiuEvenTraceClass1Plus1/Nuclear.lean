import LiLiuEvenTraceClass1Plus1.Natural
import LiLiuEvenTraceClass1Plus1.Elementary
namespace Window.Even
open Std Lean.Grind

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

/-- Matrix entries of the symmetrized outer product of two normalized vectors. -/
theorem rank_two_polarization (r s ux uy vx vy : R) :
    r*s*((ux+vx)*(uy+vy)-(ux-vx)*(uy-vy))/4 =
    (r*s/2)*(ux*vy+vx*uy) := by grind only

/-- The two positive rank-one costs from normalized polarization sum to r*s. -/
theorem rank_two_cost (r s c : R) (hr : 0≤r) (hs : 0≤s) (hc : -1≤c ∧ c≤1) :
    let pos := r*s*((2+2*c)/4)
    let neg := r*s*((2-2*c)/4)
    0≤pos ∧ 0≤neg ∧ pos+neg=r*s := by
  have h := OrderedRing.mul_nonneg hr hs
  have := OrderedRing.mul_nonneg h (show 0≤(2+2*c)/4 by grind)
  have := OrderedRing.mul_nonneg h (show 0≤(2-2*c)/4 by grind)
  dsimp; grind only

/-- Sharp for the comparison W=constant; clears 64*u*(1-u). -/
theorem paired_kernel_geometry (u v : R) (hu : 0≤u) (hv : 0≤v) (sum : u+v=1) :
    4*(4-9*u^2)*(4-9*v^2) ≤ 49*u*v := by
  have pos := OrderedRing.mul_nonneg hu hv
  have identity : 49*u*v-4*(4-9*u^2)*(4-9*v^2) =
      (u-v)^2*(80+81*u*v) := by
    have eq : v=1-u := by grind
    rw [eq]; grind only
  have := OrderedRing.mul_nonneg (OrderedRing.sq_nonneg (a:=u-v)) (show 0≤80+81*u*v by grind)
  grind only

theorem measure_cost {I : Type} (xs : List I) (mass fee : I→R) (C : R)
    (positive : ∀ i∈xs, 0≤mass i) (cap : ∀ i∈xs, fee i≤C) :
    totalOn xs (fun i => mass i*fee i) ≤ C*totalOn xs mass := by
  rw [← sum_scale]
  apply sum_le
  intro i hi
  have := OrderedRing.mul_le_mul_of_nonneg_left (cap i hi) (positive i hi)
  grind only

/-- The rank-one trace is an overlap, including for different atom coordinates. -/
theorem overlap_trace {I X : Type} (atoms : List I) (cells : List X)
    (mass : I→R) (density : X→R) (k j : I→X→R) :
    totalOn cells (fun x => totalOn atoms (fun a => mass a*(density x*k a x*j a x))) =
    totalOn atoms (fun a => mass a*totalOn cells (fun x => density x*k a x*j a x)) := by
  rw [sum_swap]
  simp only [sum_scale]

theorem midpoint_nonunit (N : Nat) (even : 2∣N) (hn : 4≤N) :
    ¬Nat.Coprime (N/2) N := by
  obtain ⟨k,rfl⟩ := even
  have half : 2*k/2=k := by omega
  rw [half]
  intro cop
  have d : k∣2*k := ⟨2,Nat.mul_comm ..⟩
  have e := Nat.dvd_gcd (Nat.dvd_refl k) d
  change Nat.gcd k (2*k)=1 at cop
  rw [cop] at e
  have := Nat.eq_one_of_dvd_one e
  omega

theorem midpoint_atom_zero (N : Nat) (even : 2∣N) (hn : 4≤N) :
    mangoldtBase N (N/2)=0 := by
  have nonunit := midpoint_nonunit N even hn
  change Nat.gcd (N/2) N≠1 at nonunit
  simp [mangoldtBase,nonunit]

/-- Rational trace-norm majorant, with actual computable Selberg pair count. -/
def nuclearMajor (N : Nat) (even : 2∣N) : Rat :=
  let r := Sieve.level N N
  let d := r*r
  let s := Sieve.densityFloor N d even
  let h := ((Sieve.pairs N).length:Rat)*Sieve.logSqEnvelope N d r/((N:Rat)*s)
  2*Elementary.piHigh*(7/16)*Elementary.weightHigh*(1/3+h)

theorem nuclear_all_even (N : Nat) (even : 2∣N) (hn : 22026<N) :
    nuclearMajor N even < 16374/100 ∧ nuclearMajor N even < 761 := by
  let r := Sieve.level N N
  have hr := (Sieve.level_spec N N).2.2 1 (by omega) (by simpa using (show 1≤N by omega))
  let s := Sieve.densityFloor N (r*r) even
  let n : Rat := N
  let a := ((Sieve.pairs N).length:Rat)*Sieve.logSqEnvelope N (r*r) r
  have h : a≤215*n*s := Sieve.effective_pair_mass N (r*r) r even (by omega) (by dsimp [r]; omega) (Nat.le_refl _)
  have sp : (1:Rat)≤s := Std.left_le_max ..
  have np : (0:Rat)<n := by dsimp [n]; exact_mod_cast (show 0<N by omega)
  have den := Rat.mul_pos np (show 0<s by grind)
  have cap : a/(n*s)≤215 := by
    apply Classical.byContradiction; intro bad
    have := (Rat.lt_div_iff den).mp (Rat.not_le.mp bad)
    grind only
  change 2*Elementary.piHigh*(7/16)*Elementary.weightHigh*(1/3+a/(n*s)) < 16374/100 ∧ _
  have first : nuclearMajor N even<16374/100 := by
    change 2*Elementary.piHigh*(7/16)*Elementary.weightHigh*(1/3+a/(n*s))<16374/100
    unfold Elementary.piHigh Elementary.weightHigh; grind
  exact ⟨first,Std.lt_trans first (by decide +kernel)⟩

/-- Comparison with the first two Neumann--Dirichlet modes at N=32768.
The manuscript proves W>1/5 and supplies the Sturm--Liouville min--max input. -/
theorem finite_counterexample_cuts (p : Rat) (piBounds : 314/100≤p ∧ p≤22/7) :
    49/1000 < 2*p/(5*((5/18)*(3*p)^2+3/4)) ∧
    55/10000 < 2*p/(5*((5/18)*(9*p)^2+3/4)) := by
  have hp := Rat.mul_nonneg (show 0≤22/7-p by grind) (show 0≤22/7+p by grind)
  have sq := Rat.mul_nonneg (show 0≤p by grind) (show 0≤p by grind)
  constructor
  · apply (Rat.lt_div_iff (by grind : 0<5*((5/18)*(3*p)^2+3/4))).mpr
    grind
  · apply (Rat.lt_div_iff (by grind : 0<5*((5/18)*(9*p)^2+3/4))).mpr
    grind

end Window.Even
