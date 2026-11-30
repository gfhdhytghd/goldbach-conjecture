import SubUnitAndKPPExplicitGRH1Plus1.AnalyticBudgets

namespace SubUnitAndKPPExplicitGRH1Plus1
open Std Lean.Grind
attribute [local instance] Semiring.natCast

structure Band where
  step : Nat
  height : Nat
  increment : Nat
  deriving DecidableEq

def link : List (Nat × Nat) → Nat → List Band
  | [], _ => []
  | (step,h)::rest, prev => ⟨step,h,h^2-prev^2⟩ :: link rest h

/-- Put the greatest level first. Its squared height is the sum of the
increments of all the bands below it, including its own. -/
def layers : List Band :=
  (link [(15,178),(16,198),(17,218),(18,239),(19,259),(20,280),(21,300),
         (22,319),(23,338),(24,356),(25,373),(26,389),(27,404),(28,418),(29,421)] 0).reverse

def linked : List Band → Bool
  | [] => true
  | b::bs => ((b::bs).map Band.increment).sum == b.height^2 && linked bs

/-- Odd Taylor polynomial, a lower bound for exp(-t) for every t ≥ 0. -/
def expNegLow (t : Rat) : Rat := (Budget.expStage (-t) 9).2

def enoughGap (b : Band) : Bool := Id.run do
  let top : Rat := 13/8
  let t := top*((b.step:Rat)/48)^2
  let a := min (t*expNegLow t) (top*expNegLow top)
  let tail := 1/(2*Budget.piLo^2*(2/125)*37000)
  return decide (a*(2/5) ≥ (8/5)*(1/100)/(2*Budget.piLo^2*(2/125)) ∧
    (b.height:Rat)/1000+1/100000 ≤ a*(33/25-10/3700)-tail)

theorem layer_table : linked layers = true ∧ layers.all enoughGap = true ∧
    (layers.all (fun b => 12 ≤ b.step && b.step ≤ 36)) = true ∧
    (layers.map Band.increment).sum = 177241 ∧
    (layers.map (fun b => b.increment*b.step)).sum = 3757844 := by decide +kernel

theorem layered_budget : (637/500:Rat)^2 ≤ 13/8 ∧
    (2/5:Rat)^2*(523/1000)*1000000 ≤ 65700*(637/500) ∧
    65700 ≤ Budget.globalConstant*(177241-3757844/48) ∧ Budget.globalConstant < 3/4 := by decide +kernel

def charge (bands : List Band) (active : Band → Bool) : Nat :=
  (bands.map fun b => if active b then b.increment else 0).sum

private theorem charge_le_total (bands : List Band) (active : Band → Bool) :
    charge bands active ≤ (bands.map Band.increment).sum := by
  induction bands with
  | nil => simp [charge]
  | cons b bs h =>
    simp only [charge, List.map_cons, List.sum_cons] at *
    split <;> omega

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

theorem charge_le_energy (bands : List Band) (active : Band → Bool) (D : R)
    (ok : linked bands = true) (pos : 0 ≤ D)
    (point : ∀ b ∈ bands, active b = true → (b.height:R)^2 ≤ D) :
    (charge bands active : R) ≤ D := by
  induction bands with
  | nil => simpa [charge, Semiring.natCast_zero] using pos
  | cons b bs ih =>
    obtain ⟨head,tail⟩ := Bool.and_eq_true_iff.mp ok
    by_cases h : active b = true
    · have natBd := charge_le_total (b::bs) active
      rw [beq_iff_eq.mp head] at natBd
      have cast := OrderedRing.natCast_le_natCast_of_le (R := R) _ _ natBd
      have pow : ((b.height^2:Nat):R) = (b.height:R)^2 := by
        simp [Nat.pow_succ, Semiring.natCast_mul]; grind
      rw [pow] at cast
      exact Std.le_trans cast (point b (by simp) h)
    · simpa [charge, h] using ih tail (fun c hc => point c (by simp [hc]))

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem total_nat {ι : Type} (I : List ι) (f : ι → Nat) :
    total I (fun i => (f i:R)) = ((I.map f).sum : Nat) := by
  induction I with
  | nil => simp [total, Semiring.natCast_zero]
  | cons i I ih => simp only [total, List.map_cons, List.sum_cons, Semiring.natCast_add] at *; rw [ih]

private theorem sum_indicator {ι : Type} (I : List ι) (p : ι → Bool) (c : R) :
    total I (fun i => if p i then c else 0) = c*(I.countP p : R) := by
  induction I with
  | nil => simp [total, Semiring.natCast_zero, Semiring.mul_zero]
  | cons i I ih =>
    cases h : p i <;> simp [total, h, Semiring.natCast_succ] at * <;> grind only

def indices (s : RealScale R) (x : R) := List.range (s.floorNat x+1)
def ratio (R : Type) [Field R] (b : Band) : R := (b.step:R)/48
def below (s : RealScale R) (x : R) (b : Band) := s.floorNat (x*(ratio R b)^2)
noncomputable def activeAt (s : RealScale R) (x : R) (k : Nat) (b : Band) : Bool :=
  exceptional k && decide (below s x b < k)

private theorem count_gate (s : RealScale R) {x y : R} (hy : 0 ≤ y) (hxy : y ≤ x) :
    ((indices s x).countP (fun k => exceptional k && decide (s.floorNat y < k))) +
      exceptionalCount s y = exceptionalCount s x := by
  have hb := s.floor_mono hy hxy
  have split : s.floorNat x+1 = s.floorNat y+1+(s.floorNat x-s.floorNat y) := by omega
  unfold indices exceptionalCount
  rw [split, List.range_add, List.countP_append, List.countP_append]
  have zero : (List.range (s.floorNat y+1)).countP
      (fun k => exceptional k && decide (s.floorNat y < k)) = 0 := by
    apply List.countP_eq_zero.mpr
    intro k hk
    have := List.mem_range.mp hk
    simp [show ¬s.floorNat y < k by omega]
  have tail := List.countP_congr (l := (List.range (s.floorNat x-s.floorNat y)).map (s.floorNat y+1+·))
      (p := fun k => exceptional k && decide (s.floorNat y < k)) (q := exceptional) (by
        intro k hk
        obtain ⟨i,_,rfl⟩ := List.mem_map.mp hk
        simp [show s.floorNat y < s.floorNat y+1+i by omega])
  omega

private theorem layer_ratio {b : Band} (hb : b ∈ layers) :
    (1/4:R) ≤ ratio R b ∧ ratio R b ≤ 3/4 := by
  have t := List.all_eq_true.mp layer_table.2.2.1 b hb
  obtain ⟨l,u⟩ := Bool.and_eq_true_iff.mp t
  have lo := OrderedRing.natCast_le_natCast_of_le (R := R) _ _ (of_decide_eq_true l)
  have hi := OrderedRing.natCast_le_natCast_of_le (R := R) _ _ (of_decide_eq_true u)
  unfold ratio
  grind

private theorem ratio_sq_bounds {b : Band} (hb : b ∈ layers) :
    (1/16:R) ≤ (ratio R b)^2 ∧ (ratio R b)^2 ≤ 9/16 := by
  obtain ⟨l,u⟩ := layer_ratio (R := R) hb
  have := square_mono (a := (1/4:R)) (by grind) l
  have := square_mono (a := ratio R b) (by grind) u
  grind only

/-- Bounds on the common spectrum. All levels use the same energy on all
integer frequencies up to x. The differences here are in units Y/1000. -/
structure LayerSpectrum (s : RealScale R) (x : R) where
  observed : Nat → Coefficient R
  model : Nat → Coefficient R
  gap : ∀ k ∈ indices s x, ∀ b ∈ layers, activeAt s x k b = true →
    (b.height:R) ≤ (model k).re-(observed k).re
  energyBound : energy (indices s x) observed model ≤ 65700*s.weight x

private theorem weighted_count (s : RealScale R) (x : R) (hx : 4 ≤ x) (f : LayerSpectrum s x) :
    total layers (fun b => (b.increment:R)*
      ((exceptionalCount s x:R)-(exceptionalCount s (x*(ratio R b)^2):R))) ≤ 65700*s.weight x := by
  let I := indices s x
  let cost := fun (k : Nat) (b : Band) => if activeAt s x k b then (b.increment:R) else 0
  have point (k) (hk : k ∈ I) :
      total layers (cost k) ≤ distanceSq (f.observed k) (f.model k) := by
    have im := OrderedRing.sq_nonneg (a := (f.model k).im-(f.observed k).im)
    have re := OrderedRing.sq_nonneg (a := (f.model k).re-(f.observed k).re)
    have c := charge_le_energy layers (activeAt s x k) (distanceSq (f.observed k) (f.model k))
      layer_table.1 (by unfold distanceSq; grind only) (by
        intro b hb ha
        have bh : (0:R) ≤ (b.height:R) := OrderedRing.natCast_nonneg
        have := square_mono bh (f.gap k hk b hb ha)
        unfold distanceSq; grind only)
    have cast : total layers (cost k) = (charge layers (activeAt s x k) : R) := by
      unfold charge
      rw [← total_nat]
      apply congrArg List.sum
      exact List.map_congr_left (fun b _ => by dsimp [cost]; split <;> simp [*, Semiring.natCast_zero])
    rw [cast]
    exact c
  have t := total_le I _ _ point
  rw [total_swap I layers cost] at t
  have localCount (b) (hb : b ∈ layers) : total I (fun k => cost k b) =
      (b.increment:R)*((exceptionalCount s x:R)-(exceptionalCount s (x*(ratio R b)^2):R)) := by
    obtain ⟨l,u⟩ := ratio_sq_bounds (R := R) hb
    have lo := OrderedRing.mul_le_mul_of_nonneg_left l (by grind : 0 ≤ x)
    have up := OrderedRing.mul_le_mul_of_nonneg_left u (by grind : 0 ≤ x)
    have counts := count_gate s (y := x*(ratio R b)^2) (x := x) (by grind) (by grind)
    have casts := congrArg (fun n : Nat => (n:R)) counts
    rw [Semiring.natCast_add] at casts
    dsimp [cost]
    rw [sum_indicator]
    change (b.increment:R)*((indices s x).countP _ : R) = _
    unfold activeAt below
    grind only
  have align := List.map_congr_left localCount
  rw [show total layers (fun b => total I (fun k => cost k b)) = _ from congrArg List.sum align] at t
  exact Std.le_trans t f.energyBound

private theorem layer_sum_difference (I : List Band) (v : R) (F : Band → R) :
    total I (fun b => (b.increment:R)*(v-F b)) +
      total I (fun b => (b.increment:R)*F b) = (((I.map Band.increment).sum:Nat):R)*v := by
  induction I with
  | nil => simp [total, Semiring.natCast_zero]; grind only
  | cons b I ih =>
    simp only [total, List.map_cons, List.sum_cons, Semiring.natCast_add] at *
    grind only

theorem global_two_thirds (s : RealScale R)
    (verified : exceptionalCount s (verifiedLimit R) = 0)
    (arcs : ∀ x : R, verifiedLimit R < x → Nonempty (LayerSpectrum s x))
    (x : R) (hx : 4 ≤ x) : (exceptionalCount s x : R) ≤ (2/3)*s.sqrt x*(s.log x)^3 := by
  have base (y : R) (hy : 4 ≤ y) (hb : y ≤ verifiedLimit R) :
      (exceptionalCount s y:R) ≤ (2/3)*s.weight y := by
    have h := count_mono s (by grind : 0 ≤ y) hb
    rw [verified] at h
    rw [show exceptionalCount s y = 0 by omega, Semiring.natCast_zero]
    have := s.weight_nonneg (x := y) (by grind)
    grind only
  have inductionBound (n : Nat) : ∀ y : R, 4 ≤ y → y ≤ verifiedLimit R + (n:R) →
        (exceptionalCount s y:R) ≤ (2/3)*s.weight y := by
    induction n with
    | zero =>
      intro y hy hb
      apply base y hy
      simpa only [Semiring.natCast_zero, Semiring.add_zero] using hb
    | succ n ih =>
      intro y hy hb
      by_cases above : verifiedLimit R < y
      · obtain ⟨a⟩ := arcs y above
        have pos := s.weight_nonneg (x := y) (by grind)
        have past (b) (mem : b ∈ layers) :
            (b.increment:R)*(exceptionalCount s (y*(ratio R b)^2):R) ≤
            ((2/3:R)*s.weight y/48)*((b.increment*b.step:Nat):R) := by
          obtain ⟨lo,up⟩ := ratio_sq_bounds (R := R) mem
          have l := OrderedRing.mul_le_mul_of_nonneg_left lo (by grind only : 0 ≤ y)
          have u := OrderedRing.mul_le_mul_of_nonneg_left up (by grind only : 0 ≤ y)
          change (4000000000000000000:R) < y at above
          have lower : 4 ≤ y*(ratio R b)^2 := by grind only
          have upper : y*(ratio R b)^2 ≤ verifiedLimit R+(n:R) := by
            rw [Semiring.natCast_succ] at hb
            grind only
          have eb := ih _ lower upper
          obtain ⟨rlo,rhi⟩ := layer_ratio (R := R) mem
          have w := s.weight_contract (r := ratio R b) (x := y) (by grind) (by grind)
            (by grind) (by grind)
          have cost : (exceptionalCount s (y*(ratio R b)^2):R) ≤
              ((2/3:R)*s.weight y/48)*(b.step:R) := by
            have first := Std.le_trans eb (OrderedRing.mul_le_mul_of_nonneg_left w (by grind : (0:R) ≤ 2/3))
            calc
              _ ≤ (2/3:R)*(ratio R b*s.weight y) := first
              _ = _ := by unfold ratio; grind only
          have weighted := OrderedRing.mul_le_mul_of_nonneg_left cost
            (show (0:R) ≤ (b.increment:R) from OrderedRing.natCast_nonneg)
          rw [Semiring.natCast_mul]
          grind only
        have p := total_le layers _ _ past
        rw [total_scale, total_nat, layer_table.2.2.2.2] at p
        have z := weighted_count s y hy a
        have d := layer_sum_difference layers (exceptionalCount s y:R)
          (fun b => (exceptionalCount s (y*(ratio R b)^2):R))
        rw [layer_table.2.2.2.1] at d
        grind only
      · exact base _ hy (by grind)
  let n := s.floorNat x + 1
  have hn := s.lt_succ x
  have hb : x ≤ verifiedLimit R+(n:R) := by
    change x ≤ (4000000000000000000:R) + ((s.floorNat x+1:Nat):R)
    grind only
  have t := inductionBound n x hx hb
  unfold RealScale.weight at t
  grind only

end SubUnitAndKPPExplicitGRH1Plus1
