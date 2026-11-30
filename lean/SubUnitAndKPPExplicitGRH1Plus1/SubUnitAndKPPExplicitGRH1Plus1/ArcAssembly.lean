import SubUnitAndKPPExplicitGRH1Plus1.Theorems

namespace SubUnitAndKPPExplicitGRH1Plus1
open Std Lean.Grind
attribute [local instance] Semiring.natCast
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

def weightedDot {ι : Type} (I : List ι) (w f g : ι → R) : R :=
  (I.map fun i => w i * f i * g i).sum

theorem weighted_bessel {ι : Type} (I : List ι) (rows : List (ι → R)) (f w root : ι → R)
    (weight : ∀ i ∈ I, w i = (root i)^2)
    (unit : ∀ u ∈ rows, weightedDot I w u u = 1)
    (orth : rows.Pairwise fun u v => weightedDot I w u v = 0) :
    (rows.map fun u => (weightedDot I w f u)^2).sum ≤ weightedDot I w f f := by
  let lift := fun (u : ι → R) i => root i * u i
  have eq (u v : ι → R) : dot I (lift u) (lift v) = weightedDot I w u v := by
    unfold dot weightedDot
    apply congrArg List.sum
    exact List.map_congr_left fun i hi => by dsimp [lift]; rw [weight i hi]; grind only
  have b := finite_bessel I (rows.map lift) (lift f) (by
    intro x hx
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hx
    exact (eq u u).trans (unit u hu)) (by
      apply List.pairwise_map.mpr
      exact orth.imp (fun {u v} h => (eq u v).trans h))
  simpa only [List.map_map, Function.comp_def, eq] using b

/-- The real part of the product of two complex factors with opposite
imaginary signs. The application is the tilted sech Fourier transform. -/
theorem transform_sign (a b c d : R) (ha : 0 ≤ a) (hc : 0 ≤ c) (hbd : b*d ≤ 0) :
    0 ≤ a*c-b*d := by
  have := OrderedRing.mul_nonneg ha hc
  grind only

/-- Positivity permits replacement of *every* absolute Gauss coefficient by
the same ceiling before applying the signed explicit formula to their sum. -/
theorem averaged_upper {ι : Type} (I : List ι) (coefficient zeros : ι → R) (u : R)
    (hu : ∀ i ∈ I, coefficient i ≤ u) (hz : ∀ i ∈ I, 0 ≤ zeros i) :
    (I.map fun i => coefficient i*zeros i).sum ≤ u*(I.map zeros).sum := by
  induction I with
  | nil => simp [Semiring.mul_zero, Std.le_refl]
  | cons i I ih =>
    have a := OrderedRing.mul_le_mul_of_nonneg_right (hu i (by simp)) (hz i (by simp))
    have b := ih (fun j hj => hu j (by simp [hj])) (fun j hj => hz j (by simp [hj]))
    simp only [List.map_cons, List.sum_cons]
    grind only

/-- The complete-square step at the core, with both published amplitudes. -/
theorem split_energy (outSq p t : R) (hS : outSq+p^2 ≤ 501/1000)
    (hM : t^2 ≤ 9/16) :
    (2/5:R)^2*outSq+(19/250:R)^2*(p+t)^2 ≤ (2/5:R)^2*(523/1000) := by
  have sq := OrderedRing.sq_nonneg (a := (((2/5:R)^2-(19/250:R)^2)*p-(19/250:R)^2*t))
  grind only

/-- Inputs at the Fourier-integral boundary in (6), (9), and (10).
The two norm estimates and the core Bessel estimate are kept separate. -/
structure GlobalArc (s : RealScale R) (x : R) where
  observed : Nat → Coefficient R
  model : Nat → Coefficient R
  outsideSq : R
  primeCoreNorm : R
  modelCoreNorm : R
  primeMass : outsideSq+primeCoreNorm^2 ≤ 501/1000
  modelMass : modelCoreNorm^2 ≤ 9/16
  powerBound : ∀ k ∈ blockFrequencies s (x*(1/2)^2) x,
    IsExceptional k → (observed k).re ≤ 1/100000
  mainTerm : ∀ k ∈ blockFrequencies s (x*(1/2)^2) x,
    IsExceptional k → (1/100000:R)+3819/10000 ≤ (model k).re
  integralBessel : energy (blockFrequencies s (x*(1/2)^2) x) observed model ≤
    ((2/5)^2*outsideSq+(19/250)^2*(primeCoreNorm+modelCoreNorm)^2)*
      ((25/34)*s.weight x)

theorem global_from_arc_estimates (s : RealScale R)
    (verified : exceptionalCount s (verifiedLimit R) = 0)
    (arcs : ∀ x : R, verifiedLimit R < x → Nonempty (GlobalArc s x))
    (x : R) (hx : 4 ≤ x) : (exceptionalCount s x : R) ≤ (17/20)*s.sqrt x*(s.log x)^3 := by
  apply global_from_fourier s verified _ x hx
  intro y hy
  obtain ⟨a⟩ := arcs y hy
  have hv : 1 ≤ y := by change (4000000000000000000:R) < y at hy; grind
  have hw := s.weight_nonneg hv
  have ek := split_energy a.outsideSq a.primeCoreNorm a.modelCoreNorm a.primeMass a.modelMass
  have product := OrderedRing.mul_le_mul_of_nonneg_right ek (by grind : 0 ≤ (25/34:R)*s.weight y)
  exact ⟨⟨a.observed, a.model, a.powerBound, a.mainTerm, by have := a.integralBessel; grind only⟩⟩

/-- Quantities in (11)--(13), with their dimensional factors removed.
The Fejér form uses an interval mass and a global quadratic norm. -/
structure ShortArc (s : RealScale R) (x h : R) where
  observed : Nat → Coefficient R
  model : Nat → Coefficient R
  cellMass : R
  intervalMass : R
  totalMass : R
  cellBound : cellMass ≤ 3000000
  intervalPos : 0 ≤ intervalMass
  intervalBound : intervalMass ≤ 6*cellMass+8
  totalBound : totalMass ≤ 12
  powerBound : ∀ k ∈ blockFrequencies s x (x+h),
    IsExceptional k → (observed k).re ≤ 1/100000
  mainTerm : ∀ k ∈ blockFrequencies s x (x+h),
    IsExceptional k → (1/100000:R)+9/100 ≤ (model k).re
  fejer : energy (blockFrequencies s x (x+h)) observed model ≤
    totalMass*intervalMass*(8*64*(3/2)^3)*shortWeight s x h

theorem short_from_arc_estimates (s : RealScale R) (log4 : 1 ≤ s.log 4)
    (arcs : ∀ x h : R, 4 ≤ x → 1024 ≤ h → h ≤ x → verifiedLimit R < x+h →
      Nonempty (ShortArc s x h))
    (x h : R) (hx : 4 ≤ x) (hh : 1 ≤ h) (hle : h ≤ x) :
    (shortCount s x h : R) ≤ 60000000000000*s.sqrt h*(s.log x)^3 := by
  apply short_from_fourier s log4 _ x h hx hh hle
  intro u v hu hv huv ht
  obtain ⟨a⟩ := arcs u v hu hv huv ht
  have hb := a.intervalBound
  have hc := a.cellBound
  have mt := OrderedRing.mul_le_mul_of_nonneg_right a.totalBound a.intervalPos
  have ef : a.totalMass*a.intervalMass*(8*64*(3/2:R)^3) ≤ 414720000000 := by grind only
  have logpos := s.log_mono (x := 4) (by grind) hu
  have cube := OrderedRing.mul_nonneg (OrderedRing.sq_nonneg (a := s.log u))
    (by grind : 0 ≤ s.log u)
  have pos := OrderedRing.mul_nonneg (s.sqrt_nonneg v (by grind)) (by grind : 0 ≤ (s.log u)^3)
  have result := OrderedRing.mul_le_mul_of_nonneg_right ef (show 0 ≤ shortWeight s u v from pos)
  exact ⟨⟨a.observed, a.model, a.powerBound, a.mainTerm, Std.le_trans a.fejer result⟩⟩

end SubUnitAndKPPExplicitGRH1Plus1
