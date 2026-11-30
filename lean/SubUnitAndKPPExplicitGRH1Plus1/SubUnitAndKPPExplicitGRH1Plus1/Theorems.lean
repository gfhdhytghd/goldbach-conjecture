import SubUnitAndKPPExplicitGRH1Plus1.Reductions

namespace SubUnitAndKPPExplicitGRH1Plus1
open Std Lean.Grind
attribute [local instance] Semiring.natCast
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

abbrev verifiedLimit (R : Type) [OfNat R 4000000000000000000] : R := 4000000000000000000

noncomputable def shortCount (s : RealScale R) (x h : R) : Nat :=
  exceptionalCount s (x+h) - exceptionalCount s x

theorem shortCount_eq (s : RealScale R) {x h : R} (hx : 0 ≤ x) (hh : 0 ≤ h) :
    shortCount s x h = (blockFrequencies s x (x+h)).countP exceptional := by
  unfold shortCount
  rw [count_block s hx (show x ≤ x+h by grind)]
  omega

/-- Exact two-endpoint parity bound, including real cutoffs between integers. -/
theorem parity_count (s : RealScale R) {x h : R} (hx : 0 ≤ x) (hh : 0 ≤ h) :
    shortCount s x h ≤ s.floorNat (x+h)/2 - s.floorNat x/2 := by
  rw [shortCount_eq s hx hh]
  let a := s.floorNat x
  let b := s.floorNat (x+h)
  let I := (blockFrequencies s x (x+h)).filter exceptional
  let halves := I.map (·/2)
  have memI (k : Nat) (hk : k ∈ I) : a < k ∧ k ≤ b ∧ k % 2 = 0 := by
    obtain ⟨hm, he⟩ := List.mem_filter.mp hk
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hm
    have := List.mem_range.mp hi
    have ev := (exceptional_spec.mp he).2.1
    dsimp [a, b] at *
    omega
  have uniqueBlock : (blockFrequencies s x (x+h)).Nodup := by
    unfold blockFrequencies List.Nodup
    apply List.Pairwise.map _ _ List.nodup_range
    intro i j ne eq
    omega
  have nodup : halves.Nodup := by
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp_of_mem _ (uniqueBlock.filter exceptional)
    intro i j hi hj hne eq
    have := memI i hi
    have := memI j hj
    omega
  let evenRange := (List.range (b/2-a/2)).map (a/2+1+·)
  have sub : halves ⊆ evenRange := by
    intro i hi
    obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hi
    obtain ⟨lo,up,ev⟩ := memI k hk
    exact List.mem_map.mpr ⟨k/2-(a/2+1), List.mem_range.mpr (by omega), by omega⟩
  have size := nodup.length_le_of_subset sub
  simpa [halves, I, evenRange, List.countP_eq_length_filter] using size

/-- The circle estimate and main-term lower bound in Sections 4 and 6.
The energy is normalized by Y², where x=(37/20)Y. -/
def GlobalFourierInputs (s : RealScale R) : Prop := ∀ x : R, (verifiedLimit R) < x →
  Nonempty (FourierBlock (blockFrequencies s (x*(1/2)^2) x)
    (1/100000) (3819/10000) ((523/8500)*s.weight x))

theorem global_from_fourier (s : RealScale R)
    (verified : exceptionalCount s (verifiedLimit R) = 0) (input : GlobalFourierInputs s)
    (x : R) (hx : 4 ≤ x) : (exceptionalCount s x : R) ≤ (17/20)*s.sqrt x*(s.log x)^3 := by
  have agg := geometric_telescoping (r := (1/2:R)) (Cseg := (17/40:R)) (C₀ := (17/20:R))
    s (exceptionalCount s) (cut := (verifiedLimit R))
    (by change (4:R) ≤ 4000000000000000000; grind) (by grind) (by grind) (by grind)
    (by grind) (fun ha hab => count_mono s ha hab) verified
  have seg (y : R) (hy : (verifiedLimit R) < y) :
      (exceptionalCount s y : R) - (exceptionalCount s (y*(1/2)^2) : R) ≤ 17/40*s.weight y := by
    obtain ⟨f⟩ := input y hy
    have vy : (1:R) ≤ y := by change (4000000000000000000:R) < y at hy; grind
    have hw := s.weight_nonneg vy
    have deriv := f.count (by grind)
    have positive : 0 ≤ y*(1/2:R)^2 := by grind
    have upper : y*(1/2:R)^2 ≤ y := by grind
    have count := count_block s positive upper
    rw [count, Semiring.natCast_add]
    grind only
  have bound := agg seg x hx
  unfold RealScale.weight at bound
  grind only

def shortWeight (s : RealScale R) (x h : R) : R := s.sqrt h*(s.log x)^3

/-- The signed local moment, its Fejér localization, and the model gap, on the
range where the count is not dispatched by elementary size. -/
def ShortFourierInputs (s : RealScale R) : Prop := ∀ x h : R,
    4 ≤ x → 1024 ≤ h → h ≤ x → (verifiedLimit R) < x+h →
    Nonempty (FourierBlock (blockFrequencies s x (x+h))
      (1/100000) (9/100) (414720000000*shortWeight s x h))

private theorem logCubeOne (s : RealScale R) (log4 : 1 ≤ s.log 4) {x : R} (hx : 4 ≤ x) :
    1 ≤ (s.log x)^3 := by
  have h := Std.le_trans log4 (s.log_mono (by grind) hx)
  have sq := square_mono (a := (1:R)) (b := s.log x) (by grind) h
  have := OrderedRing.mul_le_mul_of_nonneg_left sq (by grind : 0 ≤ s.log x)
  grind only

theorem short_from_fourier (s : RealScale R) (log4 : 1 ≤ s.log 4)
    (input : ShortFourierInputs s) (x h : R) (hx : 4 ≤ x) (hh : 1 ≤ h) (hle : h ≤ x) :
    (shortCount s x h : R) ≤ 60000000000000 * s.sqrt h * (s.log x)^3 := by
  have lc := logCubeOne s log4 hx
  have hs := s.sqrt_sq h (by grind)
  have root := s.sqrt_nonneg h (by grind)
  have r1 : 1 ≤ s.sqrt h := by
    apply Classical.byContradiction
    intro bad
    have := OrderedRing.mul_pos (a := 1-s.sqrt h) (b := 1+s.sqrt h) (by grind) (by grind)
    grind
  have prod := OrderedRing.mul_le_mul_of_nonneg_left lc root
  have parity := parity_count s (x := x) (h := h) (by grind) (by grind)
  have top := s.floor_le (x+h) (by grind)
  have lower := s.lt_succ x
  have floors := s.floor_mono (a := x) (b := x+h) (by grind) (by grind)
  have size : (shortCount s x h : R) ≤ h+1 := by
    have hn : shortCount s x h + s.floorNat x ≤ s.floorNat (x+h) := by omega
    have cmp := OrderedRing.natCast_le_natCast_of_le (R := R) _ _ hn
    rw [Semiring.natCast_add] at cmp
    rw [Semiring.natCast_succ] at lower
    grind only
  by_cases small : h < 1024
  · grind only
  by_cases finite : x+h ≤ (verifiedLimit R)
  · change x+h ≤ (4000000000000000000:R) at finite
    have cap : s.sqrt h ≤ 2000000000 := by
      apply Classical.byContradiction
      intro bad
      have := OrderedRing.mul_pos (a := s.sqrt h-2000000000) (b := s.sqrt h+2000000000)
        (by grind) (by grind)
      grind only
    have := OrderedRing.mul_le_mul_of_nonneg_right cap root
    grind only
  · obtain ⟨f⟩ := input x h hx (by grind) hle (by grind)
    have w := OrderedRing.mul_nonneg root (by grind : 0 ≤ (s.log x)^3)
    have b := f.count (by grind)
    rw [← shortCount_eq s (by grind) (by grind)] at b
    unfold shortWeight at b
    grind only

end SubUnitAndKPPExplicitGRH1Plus1
