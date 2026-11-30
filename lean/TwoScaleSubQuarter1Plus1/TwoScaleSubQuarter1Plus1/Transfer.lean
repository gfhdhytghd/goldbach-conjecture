import TwoScaleSubQuarter1Plus1.Schedule
import Init.Grind.Ordered.Field

namespace TwoScaleSubQuarter1Plus1
open Std Lean.Grind
attribute [local instance] Semiring.natCast

/-- All integers in the half-open window (x,x+h]. -/
def window (x h : Nat) : List Nat := List.range' (x + 1) h

theorem mem_window {x h n : Nat} : n ∈ window x h ↔ x < n ∧ n ≤ x+h := by
  simp only [window, List.mem_range'_1]
  omega

def multipleCount (x h d : Nat) : Nat := (window x h).countP (fun n => decide (d ∣ n))

theorem multiple_count_exact (x h d : Nat) :
    multipleCount x h d + x / d = (x+h) / d := by
  induction h with
  | zero => simp [multipleCount, window]
  | succ h ih =>
    unfold multipleCount window at *
    rw [List.range'_1_concat, List.countP_append]
    have align : x+1+h = (x+h)+1 := by omega
    rw [align, ← Nat.add_assoc x h 1, Nat.succ_div]
    by_cases hit : d ∣ x+h+1 <;> simp [hit] <;> omega

theorem progression_discard (x h : Nat) {d : Nat} (hd : 0 < d) :
    multipleCount x h d ≤ h/d + 1 := by
  have eq := multiple_count_exact x h d
  rw [Nat.add_div hd] at eq
  split at eq <;> omega

def Prime (p : Nat) : Prop := 2 ≤ p ∧ ∀ d, d ∣ p → d = 1 ∨ d = p

def isPrime (p : Nat) : Bool :=
  decide (2 ≤ p) && (List.range' 2 (p-2)).all (fun d => decide (¬ d ∣ p))

theorem isPrime_iff {p : Nat} : isPrime p ↔ Prime p := by
  simp only [isPrime, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range'_1]
  constructor
  · rintro ⟨hp, all⟩
    refine ⟨hp, fun d dvd => ?_⟩
    have dp := Nat.le_of_dvd (by omega : 0 < p) dvd
    have dp' := Nat.pos_of_dvd_of_pos dvd (by omega : 0 < p)
    apply Classical.byContradiction
    intro neither
    exact all d (by omega) dvd
  · rintro ⟨hp, divs⟩
    refine ⟨hp, fun d mem dvd => ?_⟩
    have := divs d dvd
    omega

def Goldbach (n : Nat) : Prop := ∃ p q, Prime p ∧ Prime q ∧ p+q = n

def hasPair (n : Nat) : Bool :=
  (List.range (n+1)).any (fun p => isPrime p && isPrime (n-p))

theorem hasPair_iff {n : Nat} : hasPair n ↔ Goldbach n := by
  simp only [hasPair, List.any_eq_true, List.mem_range, Bool.and_eq_true, isPrime_iff]
  constructor
  · rintro ⟨p, hp, h₁, h₂⟩
    exact ⟨p,n-p,h₁,h₂,by omega⟩
  · rintro ⟨p,q,hp,hq,rfl⟩
    exact ⟨p,by omega,hp,by simpa using hq⟩

def missing (n : Nat) : Bool := decide (4 ≤ n ∧ n % 2 = 0) && !hasPair n

theorem missing_iff {n : Nat} : missing n ↔ 4 ≤ n ∧ n%2 = 0 ∧ ¬ Goldbach n := by
  simp [missing, ← hasPair_iff, and_assoc]

def exceptions (x h : Nat) : Nat := (window x h).countP missing

variable {K : Type} [Field K] [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]

def total {R : Type} [Zero R] [Add R] (xs : List Nat) (f : Nat → R) : R :=
  (xs.map f).sum

section Algebra
omit [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]

theorem total_congr {s : List Nat} {f g : Nat → K} (eq : ∀ i ∈ s, f i = g i) :
    total s f = total s g := congrArg List.sum (List.map_congr_left eq)

@[simp] theorem total_nil (f : Nat → K) : total [] f = 0 := rfl
@[simp] theorem total_cons (i : Nat) (s : List Nat) (f : Nat → K) :
    total (i :: s) f = f i + total s f := by simp [total]

@[simp] theorem total_zero (s : List Nat) : total s (fun _ => (0 : K)) = 0 := by
  induction s <;> simp [*] <;> grind

end Algebra


/-- Each nonzero summand has two genuine primes, including the equal-prime case.
The weight can encode both supports and can depend on the local output block. -/
def primeMass (weights : Nat → Nat → K) (support : List Nat) (n : Nat) : K :=
  total support fun p =>
    if p ≤ n ∧ isPrime p ∧ isPrime (n-p) then weights n p else 0

omit [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K] in
theorem missing_mass {n : Nat} (hn : ¬Goldbach n) (weights : Nat → Nat → K) (support : List Nat) :
    primeMass weights support n = 0 := by
  unfold primeMass
  conv => rhs; rw [← total_zero (K := K) support]
  apply total_congr
  intro p _
  split
  · rename_i hp
    exact False.elim (hn ⟨p, n-p, isPrime_iff.mp hp.2.1, isPrime_iff.mp hp.2.2, by omega⟩)
  · rfl

/-- Indicator charging with an explicit arithmetic discard. -/
theorem count_charge (s : List Nat) (bad drop : Nat → Bool) (en : Nat → K)
    {L : K} (pos : 0 ≤ L) (ne : ∀ n ∈ s, 0 ≤ en n)
    (charge : ∀ n ∈ s, bad n → drop n = false → L ≤ en n) :
    ((s.countP bad : Nat) : K)*L ≤ ((s.countP drop : Nat) : K)*L + total s en := by
  induction s with
  | nil => simp [Semiring.natCast_zero, Semiring.zero_mul]; grind
  | cons n s ih =>
    have ht := ih (fun j hj => ne j (List.mem_cons_of_mem _ hj))
      (fun j hj => charge j (List.mem_cons_of_mem _ hj))
    have p := ne n (by simp)
    have q := charge n (by simp)
    cases hb : bad n <;> cases hd : drop n <;>
      simp [hb, hd, Semiring.natCast_succ] at * <;> grind


/-- The analytic hypotheses distinguish the central coefficient, annular
coefficient, far coefficient and contribution of proper prime powers. -/
structure ArcBlock (K : Type) [Field K] [LE K] [LT K] (x h S D A : Nat) where
  support : List Nat
  weights : Nat → Nat → K
  drop : Nat → Bool
  center : Nat → K
  annulus : Nat → K
  far : Nat → K
  higherPowers : Nat → K
  gap : K
  positive : 0 < gap
  identity : ∀ n ∈ window x h, primeMass weights support n + higherPowers n =
    center n + annulus n + far n
  centralLower : ∀ n ∈ window x h, 4 ≤ n → n%2=0 → drop n = false → 3*gap ≤ center n
  signedAnnulus : ∀ n ∈ window x h, 4 ≤ n → n%2=0 → drop n = false → -gap ≤ annulus n
  powerCost : ∀ n ∈ window x h, higherPowers n ≤ gap
  discards : (window x h).countP drop * S ≤ D*h
  energy : total (window x h) (fun n => (far n)^2) * (S : K) ≤ (A : K)*(h : K)*gap^2

theorem block_transfer {x h S D A : Nat} (b : ArcBlock K x h S D A) :
    exceptions x h*S ≤ (D+A)*h := by
  have pos := b.positive
  have charge := count_charge (window x h) missing b.drop (fun n => (b.far n)^2)
    (OrderedRing.sq_nonneg (a := b.gap)) (fun _ _ => OrderedRing.sq_nonneg) (by
      intro n hn miss keep
      obtain ⟨four, even, vanishes⟩ := missing_iff.mp miss
      have eq := b.identity n hn
      rw [missing_mass vanishes] at eq
      have main := b.centralLower n hn four even keep
      have outer := b.signedAnnulus n hn four even keep
      have powers := b.powerCost n hn
      have := OrderedRing.mul_nonneg (a := -b.far n-b.gap) (b := -b.far n+b.gap) (by grind) (by grind)
      grind)
  change (exceptions x h : K)*b.gap^2 ≤ _ at charge
  have weighted := OrderedRing.mul_le_mul_of_nonneg_right charge (OrderedRing.natCast_nonneg (R := K) (a := S))
  have dc := OrderedRing.natCast_le_natCast_of_le (R := K) _ _ b.discards
  simp only [Semiring.natCast_mul] at dc
  have := OrderedRing.mul_le_mul_of_nonneg_right dc (OrderedRing.sq_nonneg (a := b.gap))
  have en := b.energy
  have pp : 0 < b.gap^2 := by have := OrderedRing.mul_pos pos pos; grind
  apply Classical.byContradiction
  intro no
  have strict := OrderedRing.natCast_lt_natCast_of_lt (R := K) _ _ (Nat.lt_of_not_ge no)
  simp only [Semiring.natCast_mul, Semiring.natCast_add] at strict
  have := OrderedRing.mul_lt_mul_of_pos_right strict pp
  grind

def floorPower (x value : Nat) (e : Rat) : Prop :=
  0 < e.den ∧ value^e.den ≤ x^e.num.toNat ∧ x^e.num.toNat < (value+1)^e.den

/-- Integer formulation of E(x, floor(x^θ)) floor(x^d) ≤ C floor(x^θ).
For a large tiled window the arc data can be normalized to unit gap on
each block before concatenation. Analytic bounds are explicit premises. -/
theorem two_prime_transfer {θ : Rat} (hθ : 1/4 < θ) (_unit : θ ≤ 1) {D A X₀ : Nat}
    (estimates : ∀ x h S, X₀ ≤ x → floorPower x h θ → floorPower x S (rate θ) →
      Nonempty (ArcBlock K x h S D A)) :
    0 < rate θ ∧ ∀ x h S, X₀ ≤ x → floorPower x h θ → floorPower x S (rate θ) →
      exceptions x h * S ≤ (D+A)*h := by
  refine ⟨(schedule hθ).2.2.1, ?_⟩
  intro x h S hx hh hs
  obtain ⟨b⟩ := estimates x h S hx hh hs
  exact block_transfer b

end TwoScaleSubQuarter1Plus1
