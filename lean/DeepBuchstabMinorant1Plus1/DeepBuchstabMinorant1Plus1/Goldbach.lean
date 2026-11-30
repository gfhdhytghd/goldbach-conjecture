import DeepBuchstabMinorant1Plus1.Arithmetic
import DeepBuchstabMinorant1Plus1.Certificate
import DeepBuchstabMinorant1Plus1.Polytope
import Init.Data.Nat.Sqrt.Lemmas

namespace DeepBuchstabMinorant1Plus1

/-- floor(60000 log_x p), capped at 60000. All relevant primes satisfy p ≤ x. -/
def exponentIndex (x p : Nat) : Nat :=
  (((List.range (Grid.scale+1)).reverse).find? fun j => x^j ≤ p^Grid.scale).getD 0

def sieveCut (x : Nat) : Nat :=
  ((List.range (x+2)).find? fun k => x^Grid.z ≤ k^Grid.scale).getD (x+1)

def leastPrime (n : Nat) : Nat :=
  ((List.range (n+1)).find? fun p => decide (Prime p ∧ p ∣ n)).getD n

def slabTag (index pos : Nat) : Grid.Steps → Nat
  | [] => 0
  | (stop,tag)::rest =>
    if index < stop then (if pos ≤ index then tag else 0)
    else slabTag index stop rest

def locate (pi qi a b w : Nat) : Grid.Cover → Nat × Grid.Cover
  | .fork sw nw se ne =>
    let h := w/2
    if pi < a+h then
      if qi < b+h then locate pi qi a b h sw else locate pi qi a (b+h) h nw
    else if qi < b+h then locate pi qi (a+h) b h se else locate pi qi (a+h) (b+h) h ne
  | leaf => (b,leaf)

def selected (x p q : Nat) : Nat × Grid.Cover :=
  let pi := exponentIndex x p
  let qi := exponentIndex x q
  if Grid.z ≤ pi && pi < Grid.z+Grid.rootWidth && Grid.z ≤ qi && qi < Grid.z+Grid.rootWidth then
    locate pi qi Grid.z Grid.z Grid.rootWidth Grid.Certificate.grid.plan
  else (0,.plain)

def properComposite (n : Nat) : Bool := 2 ≤ n && !decide (Prime n)

def recovery (x z q h : Nat) (entry : Nat × Grid.Cover) : Int :=
  match entry.2 with
  | .direct _ => sift q h
  | .expand _ _ tail =>
    twoStep z q h fun r v =>
      if 0 < slabTag (exponentIndex x r) Grid.z tail then sift v (h/r/v) else 0
  | .recover steps =>
    let r := leastPrime h
    let tag := slabTag (exponentIndex x r) entry.1 steps
    if properComposite h && 1 < tag && (tag < 16384 || properComposite (h/r))
    then sift q h else 0
  | _ => 0

private theorem sift_nonnegative (z n : Nat) : 0 ≤ sift z n := by
  unfold sift
  split <;> decide

theorem recovery_le {x z q h : Nat} (hz : z ≤ q) (entry : Nat × Grid.Cover) :
    recovery x z q h entry ≤ sift q h := by
  obtain ⟨b,leaf⟩ := entry
  cases leaf <;> simp only [recovery]
  all_goals first
    | exact Int.le_refl _
    | exact sift_nonnegative _ _
    | (split <;> first | exact Int.le_refl _ | exact sift_nonnegative _ _)
    | (apply twoStep_minorant hz; intros; split <;> first | exact Int.le_refl _ | exact sift_nonnegative _ _)

def weight (x n : Nat) : Int :=
  let z := sieveCut x
  let y := x.sqrt+1
  if z ≤ y ∧ 2 ≤ y ∧ y ≤ n ∧ n ≤ x then
    twoStep z y n (fun p q => recovery x z q (n/p/q) (selected x p q))
  else 0

theorem weight_le_prime (x n : Nat) : weight x n ≤ primeIndicator n := by
  dsimp only [weight]
  split
  next h =>
    have eq : primeIndicator n = sift (x.sqrt+1) n := by
      simp only [primeIndicator,sift,prime_iff_rough_below_square h.2.1 h.2.2.1
        (Nat.lt_of_le_of_lt h.2.2.2 (Nat.lt_succ_sqrt x))]
    rw [eq]
    apply twoStep_minorant h.1
    intro p q _ _ _ _ hq _ _ _
    exact recovery_le hq _
  next => simp [primeIndicator]; split <;> decide

def inInterval (x h p : Nat) := x ≤ 2*p+2*h ∧ 2*p ≤ x+2*h
instance (x h p : Nat) : Decidable (inInterval x h p) := by unfold inInterval; infer_instance

def targets (x h : Nat) := (List.range' (x+1) h).filter fun n => decide (4 ≤ n ∧ n%2=0)

def Centered (n h : Nat) : Prop :=
  ∃ p q, Prime p ∧ Prime q ∧ n=p+q ∧
    2*p ≤ n+2*h ∧ n ≤ 2*p+2*h ∧ 2*q ≤ n+2*h ∧ n ≤ 2*q+2*h

def coefficient (x h n : Nat) : Int :=
  ((List.range (n+1)).map fun p =>
    if Prime p ∧ inInterval x h p ∧ inInterval x h (n-p)
    then weight ((x+2*h)/2) (n-p) else 0).sum

private theorem positive_entry {xs : List Nat} {v : Nat → Int} (pos : 0 < (xs.map v).sum) :
    ∃ p ∈ xs, 0 < v p := by
  induction xs with
  | nil => simp at pos
  | cons i xs ih =>
    simp only [List.map_cons, List.sum_cons] at pos
    by_cases good : 0 < v i
    · exact ⟨i,by simp,good⟩
    · obtain ⟨p,hp,hv⟩ := ih (by omega)
      exact ⟨p,by simp [hp],hv⟩

theorem centered_of_positive {x h n : Nat} (hn : x ≤ n) (pos : 0 < coefficient x h n) :
    Centered n h := by
  obtain ⟨p,hp,hval⟩ := positive_entry pos
  have ple := List.mem_range.mp hp
  split at hval
  next ok =>
    obtain ⟨pp,left,right⟩ := ok
    have pq : Prime (n-p) := by
      have cap := weight_le_prime ((x+2*h)/2) (n-p)
      by_cases pr : Prime (n-p)
      · exact pr
      · simp [primeIndicator, pr] at cap; omega
    unfold inInterval at left right
    exact ⟨p,n-p,pp,pq,by omega,by omega,by omega,by omega,by omega⟩
  next => omega

private theorem charge (v m : Nat → Int) (d : Nat) (xs : List Nat)
    (floor : ∀ i ∈ xs, (d : Int) ≤ m i) :
    (xs.filter (fun i => decide (v i ≤ 0))).length * d^2 ≤
      (xs.map fun i => (v i-m i).natAbs^2).sum := by
  induction xs with
  | nil => simp
  | cons i xs ih =>
    have rest := ih (fun j hj => floor j (by simp [hj]))
    have hi := floor i (by simp)
    by_cases bad : v i ≤ 0
    · have h1 : (d : Int) ≤ ((v i-m i).natAbs : Int) := by omega
      have h2 : d^2 ≤ (v i-m i).natAbs^2 := Nat.pow_le_pow_left (by omega) 2
      simp [bad, Nat.succ_mul] at *
      omega
    · simp [bad]; omega

/-- Mean-square data for the specific mixed coefficient. The integer main term
can be the floor of the real main term. -/
structure EnergyBound (x h a C : Nat) where
  main : Nat → Int
  d : Nat
  pos : 0 < d
  floor : ∀ n ∈ targets x h, (d : Int) ≤ main n
  energy : ((targets x h).map fun n => (coefficient x h n-main n).natAbs^2).sum *
    (x.log2+1)^a ≤ C*h*d^2

def squaredError (xs : List Nat) (actual model : Nat → Int) : Nat :=
  (xs.map fun n => (actual n-model n).natAbs^2).sum

private theorem add_square (a b : Nat) : (a+b)^2 ≤ 2*(a^2+b^2) := by
  rcases Nat.le_total a b with h | h
  · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
    grind
  · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
    grind

theorem squaredError_split (xs : List Nat) (actual major model : Nat → Int) :
    squaredError xs actual model ≤
      2*(squaredError xs actual major + squaredError xs major model) := by
  induction xs with
  | nil => simp [squaredError]
  | cons i rest ih =>
    have point := Int.natAbs_add_le (actual i-major i) (major i-model i)
    rw [show actual i-major i+(major i-model i)=actual i-model i by omega] at point
    have h := Nat.le_trans (Nat.pow_le_pow_left point 2)
      (add_square (actual i-major i).natAbs (major i-model i).natAbs)
    simp only [squaredError, List.map_cons, List.sum_cons] at *
    omega

/-- Convert the separate major-arc approximation and complementary energy
estimate to the bound on the actual arithmetic coefficient. Integer main
and major coefficients permit rounding real quantities in both estimates. -/
def EnergyBound.ofArcErrors {x h a cMajor cMinor d : Nat} (major model : Nat → Int)
    (positive : 0 < d) (lower : ∀ n ∈ targets x h, (d : Int) ≤ model n)
    (onMajor : squaredError (targets x h) major model*(x.log2+1)^a ≤ cMajor*h*d^2)
    (offMajor : squaredError (targets x h) (coefficient x h) major*(x.log2+1)^a ≤ cMinor*h*d^2) :
    EnergyBound x h a (2*(cMajor+cMinor)) := by
  refine ⟨model,d,positive,lower,?_⟩
  have sum := Nat.mul_le_mul_right ((x.log2+1)^a)
    (squaredError_split (targets x h) (coefficient x h) major model)
  change squaredError (targets x h) (coefficient x h) model * (x.log2+1)^a ≤ _
  apply Nat.le_trans sum
  calc
    _ = 2*(squaredError (targets x h) (coefficient x h) major*(x.log2+1)^a+
      squaredError (targets x h) major model*(x.log2+1)^a) := by
      rw [Nat.mul_assoc, Nat.add_mul]
    _ ≤ 2*(cMinor*h*d^2+cMajor*h*d^2) := Nat.mul_le_mul_left 2 (Nat.add_le_add offMajor onMajor)
    _ = _ := by simp [Nat.add_mul, Nat.mul_add, Nat.mul_assoc, Nat.add_comm]

theorem centered_block {x h a C : Nat} (est : EnergyBound x h a C) :
    ∃ E : List Nat, E.Nodup ∧ E ⊆ targets x h ∧ E.length*(x.log2+1)^a ≤ C*h ∧
      ∀ n ∈ targets x h, n ∉ E → Centered n h := by
  let xs := targets x h
  let E := xs.filter fun n => decide (coefficient x h n ≤ 0)
  have paid : E.length*est.d^2 ≤ _ := charge (coefficient x h) est.main est.d xs est.floor
  have scaled := Nat.le_trans (Nat.mul_le_mul_right ((x.log2+1)^a) paid) est.energy
  rw [Nat.mul_right_comm E.length] at scaled
  have nd : xs.Nodup := List.Pairwise.filter _ (List.nodup_range' 1)
  refine ⟨E, List.Pairwise.filter _ nd, fun _ hi => (List.mem_filter.mp hi).1, ?_, ?_⟩
  · exact Nat.le_of_mul_le_mul_right scaled (Nat.pow_pos est.pos)
  · intro n hn good
    have hpos : 0 < coefficient x h n := by
      by_cases bad : coefficient x h n ≤ 0
      · exact False.elim (good (List.mem_filter.mpr ⟨hn,by simp [bad]⟩))
      · omega
    have mem := (List.mem_filter.mp hn).1
    have := List.mem_range'_1.mp mem
    exact centered_of_positive (by omega) hpos

/-- Two rational exponents bracket any fixed real short-interval exponent. -/
def Bracket (lo hi : Rat) (x h : Nat) :=
  x^lo.num.toNat ≤ h^lo.den ∧ h^hi.den ≤ x^hi.num.toNat

theorem centered_goldbach_of_energy {lo hi : Rat}
    (est : ∀ a : Nat, ∃ C x₀ : Nat, ∀ x h, x₀ ≤ x → Bracket lo hi x h →
      Nonempty (EnergyBound x h a C)) :
    ∀ a : Nat, ∃ C x₀ : Nat, ∀ x h, x₀ ≤ x → Bracket lo hi x h →
      ∃ E : List Nat, E.Nodup ∧ E ⊆ targets x h ∧ E.length*(x.log2+1)^a ≤ C*h ∧
      ∀ n ∈ targets x h, n ∉ E → Centered n h := by
  intro a
  obtain ⟨C,x₀,blocks⟩ := est a
  refine ⟨C,x₀,fun x h hx hh => ?_⟩
  obtain ⟨block⟩ := blocks x h hx hh
  exact centered_block block

def PowerFloor (θ : Rat) (x h : Nat) : Prop :=
  h^θ.den ≤ x^θ.num.toNat ∧ x^θ.num.toNat < (h+1)^θ.den

/-- The two analytic estimates refer to the same actual mixed coefficient.
The logarithmic denominator pays for the exceptional set on this output window. -/
def ArcEstimates (width : Nat → Nat → Prop) : Prop :=
  ∀ a : Nat, ∃ c₁ c₂ x₀ : Nat, ∀ x h, x₀ ≤ x → width x h →
    ∃ (major model : Nat → Int) (d : Nat), 0 < d ∧
    (∀ n ∈ targets x h, (d : Int) ≤ model n) ∧
    squaredError (targets x h) major model*(x.log2+1)^a ≤ c₁*h*d^2 ∧
    squaredError (targets x h) (coefficient x h) major*(x.log2+1)^a ≤ c₂*h*d^2

def CenteredConclusion (width : Nat → Nat → Prop) : Prop :=
  ∀ a : Nat, ∃ C x₀ : Nat, ∀ x h, x₀ ≤ x → width x h →
    ∃ E : List Nat, E.Nodup ∧ E ⊆ targets x h ∧ E.length*(x.log2+1)^a ≤ C*h ∧
      ∀ n ∈ targets x h, n ∉ E → Centered n h

theorem centered_from_arcs {width : Nat → Nat → Prop} (est : ArcEstimates width) :
    CenteredConclusion width := by
  intro a
  obtain ⟨c₁,c₂,x₀,blocks⟩ := est a
  refine ⟨2*(c₁+c₂),x₀,fun x h hx hw => ?_⟩
  obtain ⟨major,model,d,positive,lower,onMajor,offMajor⟩ := blocks x h hx hw
  exact centered_block (EnergyBound.ofArcErrors major model positive lower onMajor offMajor)

theorem centered_nine_sixteenths (est : ArcEstimates (PowerFloor (9/16))) :
    Grid.baseExponent < 9/16 ∧ Grid.Certificate.grid.value < Grid.unit ∧
    CenteredConclusion (PowerFloor (9/16)) := by
  exact ⟨Grid.base_cutoff_slack.2.2.2.2.2,Grid.Certificate.positive_density_budget,
    centered_from_arcs est⟩

theorem centered_at_frontier (est : ArcEstimates (PowerFloor Grid.baseExponent)) :
    CenteredConclusion (PowerFloor Grid.baseExponent) := centered_from_arcs est

end DeepBuchstabMinorant1Plus1
