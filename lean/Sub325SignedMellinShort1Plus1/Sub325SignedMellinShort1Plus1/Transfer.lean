import Sub325SignedMellinShort1Plus1.Schedule
import Init.Grind.Ordered.Field

/-! The AM4 finite prime-pair transfer. All asymptotic conclusions below
require an explicit family of analytic blocks at the candidate parameters. -/

/-- The divisor definition of primality, for this standalone Init/Std package. -/
def Nat.Prime (p : Nat) : Prop := 2 ≤ p ∧ ∀ d, d ∣ p → d = 1 ∨ d = p

namespace Sub325SignedMellinShort1Plus1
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


def isPrime (p : Nat) : Bool :=
  decide (2 ≤ p) && (List.range' 2 (p-2)).all (fun d => decide (¬ d ∣ p))

theorem isPrime_iff {p : Nat} : isPrime p ↔ Nat.Prime p := by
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

def Goldbach (n : Nat) : Prop := ∃ p q, Nat.Prime p ∧ Nat.Prime q ∧ p+q = n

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

/-- Integer bisection for consecutive powers bracketing a given integer. -/
private def rootBetween (v d lo hi : Nat) (ordered : lo < hi)
    (lower : lo^d ≤ v) (upper : v < hi^d) : {r : Nat // r^d ≤ v ∧ v < (r+1)^d} :=
  if gap : lo+1 < hi then
    let mid := (lo+hi)/2
    if below : mid^d ≤ v then
      rootBetween v d mid hi (by dsimp [mid]; omega) below upper
    else
      rootBetween v d lo mid (by dsimp [mid]; omega) lower (Nat.lt_of_not_ge below)
  else
    have adjacent : hi = lo+1 := by omega
    ⟨lo, lower, adjacent ▸ upper⟩
termination_by hi-lo
decreasing_by all_goals omega

private def rationalFloorWitness (x : Nat) (e : Rat) : {r : Nat // floorPower x r e} :=
  let v := x^e.num.toNat
  let r := rootBetween v e.den 0 (v+1) (by omega) (by simp [Nat.zero_pow e.den_pos])
    (Nat.lt_of_lt_of_le (Nat.lt_succ_self v) (Nat.le_self_pow e.den_nz (v+1)))
  ⟨r.val, e.den_pos, r.property⟩

/-- For nonnegative e this computes the integer floor of x raised to e. -/
def rationalFloor (x : Nat) (e : Rat) : Nat := (rationalFloorWitness x e).val

theorem rationalFloor_spec (x : Nat) (e : Rat) : floorPower x (rationalFloor x e) e :=
  (rationalFloorWitness x e).property

theorem floorPower_unique {x r s : Nat} {e : Rat} (hr : floorPower x r e)
    (hs : floorPower x s e) : r = s := by
  have le {i j : Nat} (hi : floorPower x i e) (hj : floorPower x j e) : i ≤ j := by
    apply Classical.byContradiction
    intro neg
    have := Nat.pow_le_pow_left (show j+1 ≤ i by omega) e.den
    exact (Nat.not_lt_of_ge (Nat.le_trans this hi.2.1)) hj.2.2
  exact Nat.le_antisymm (le hr hs) (le hs hr)

theorem exceptions_append (x h k : Nat) :
    exceptions x (h+k) = exceptions x h + exceptions (x+h) k := by
  unfold exceptions window
  rw [← List.range'_append_1, List.countP_append, show x+1+h=x+h+1 by omega]

theorem exceptions_mono (x : Nat) {h k : Nat} (hk : h ≤ k) :
    exceptions x h ≤ exceptions x k := by
  have eq := exceptions_append x h (k-h)
  rw [Nat.add_sub_of_le hk] at eq
  omega

/-- A final block may overshoot once. Every block has its own analytic gap. -/
theorem tiled_count {x h S D A U : Nat}
    (blocks : ∀ z, x ≤ z → z < x+h → ∃ l, 0 < l ∧ l ≤ U ∧
      Nonempty (ArcBlock K z l S D A)) :
    exceptions x h*S ≤ (D+A)*(h+U) := by
  suffices loop : ∀ remaining start, x ≤ start → start+remaining = x+h →
      exceptions start remaining*S ≤ (D+A)*(remaining+U) from
    loop h x (by omega) rfl
  intro remaining
  induction remaining using Nat.strongRecOn with
  | ind remaining ih =>
    intro start low eq
    by_cases empty : remaining = 0
    · subst remaining
      simp [exceptions, window]
    obtain ⟨l,pl,lu,⟨block⟩⟩ := blocks start low (by omega)
    have first := block_transfer block
    by_cases last : remaining ≤ l
    · exact Nat.le_trans (Nat.mul_le_mul_right S (exceptions_mono start last))
        (Nat.le_trans first (Nat.mul_le_mul_left _ (by omega)))
    have rest := ih (remaining-l) (by omega) (start+l) (by omega) (by omega)
    have add := Nat.add_le_add first rest
    rw [← Nat.add_mul, ← exceptions_append, ← Nat.mul_add] at add
    simpa only [show l+(remaining-l)=remaining by omega,
      show l+(remaining-l+U)=remaining+U by omega] using add

theorem conditional_two_prime_transfer {θ : Rat} (hθ : candidateBoundary < θ) (_unit : θ ≤ 1) {D A X₀ : Nat}
    (blocks : ∀ x h S, X₀ ≤ x → floorPower x h θ → floorPower x S (candidateRate θ) →
      ∀ z, x ≤ z → z < x+h → ∃ l, floorPower z l (blockExponent θ) ∧ 0 < l ∧ l ≤ 2*h ∧
        Nonempty (ArcBlock K z l S D A)) :
    0 < candidateRate θ ∧ ∀ x h S, X₀ ≤ x → floorPower x h θ → floorPower x S (candidateRate θ) →
      exceptions x h*S ≤ (D+A)*(3*h) := by
  refine ⟨rate_pos hθ, ?_⟩
  intro x h S hx hh hs
  have t := tiled_count (K := K) (x := x) (h := h) (S := S) (D := D) (A := A) (U := 2*h)
    (by
      intro z low high
      obtain ⟨l,_,rest⟩ := blocks x h S hx hh hs z low high
      exact ⟨l,rest⟩)
  simpa only [show h+2*h=3*h by omega] using t

/-- Raising both sides to the product of the two rational denominators
expresses E ≤ 6 C X^(θ-candidateRate θ) entirely in natural-number arithmetic. -/
theorem conditional_two_prime_power_bound {θ : Rat} (hθ : candidateBoundary < θ) (unit : θ ≤ 1)
    {D A X₀ : Nat}
    (blocks : ∀ x h S, X₀ ≤ x → floorPower x h θ → floorPower x S (candidateRate θ) →
      ∀ z, x ≤ z → z < x+h → ∃ l, floorPower z l (blockExponent θ) ∧ 0 < l ∧ l ≤ 2*h ∧
        Nonempty (ArcBlock K z l S D A))
    {x h S : Nat} (xpos : 0 < x) (hx : X₀ ≤ x) (hh : floorPower x h θ)
    (hs : floorPower x S (candidateRate θ)) :
    let k := θ.den*(candidateRate θ).den
    let m := θ.num.toNat*(candidateRate θ).den
    let r := (candidateRate θ).num.toNat*θ.den
    (exceptions x h)^k ≤ (6*(D+A))^k * x^(m-r) := by
  dsimp only
  let δ := candidateRate θ
  let k := θ.den*δ.den
  let m := θ.num.toNat*δ.den
  let r := δ.num.toNat*θ.den
  change (exceptions x h)^k ≤ (6*(D+A))^k * x^(m-r)
  have dpos : 0 < δ := rate_pos hθ
  have tpos : 0 < θ := by unfold candidateBoundary at hθ; grind
  have dle : δ ≤ θ := rate_le_target hθ
  have ri := (Rat.le_iff _ _).mp dle
  have rle : r ≤ m := by
    have nneg := Rat.num_nonneg.mpr (Rat.le_of_lt dpos)
    have tneg := Rat.num_nonneg.mpr (Rat.le_of_lt tpos)
    have ii : (r : Int) ≤ (m : Int) := by
      simpa only [r,m,Int.natCast_mul,Int.toNat_of_nonneg nneg,Int.toNat_of_nonneg tneg] using ri
    omega
  have hp : h^k ≤ x^m := by
    simpa only [k,m,Nat.pow_mul] using Nat.pow_le_pow_left hh.2.1 δ.den
  have sp : x^r ≤ (S+1)^k := by
    dsimp [r,k]
    rw [Nat.mul_comm θ.den δ.den,Nat.pow_mul,Nat.pow_mul]
    exact Nat.pow_le_pow_left (Nat.le_of_lt hs.2.2) θ.den
  have sp0 : 0 < S := by
    by_cases zero : S=0
    · have imp := hs.2.2
      have one := Nat.pow_pos (n := δ.num.toNat) xpos
      change x^δ.num.toNat < (S+1)^δ.den at imp
      simp [zero] at imp
      omega
    · omega
  have sx := Nat.le_trans sp (Nat.pow_le_pow_left (show S+1 ≤ 2*S by omega) k)
  have et := (conditional_two_prime_transfer (K := K) hθ unit blocks).2 x h S hx hh hs
  have twice : exceptions x h*(2*S) ≤ (6*(D+A))*h := by
    have := Nat.mul_le_mul_left 2 et
    grind
  have scale : (exceptions x h)^k * x^r ≤ (6*(D+A))^k * x^m := by
    calc
      _ ≤ (exceptions x h)^k * (2*S)^k := Nat.mul_le_mul_left _ sx
      _ ≤ (6*(D+A))^k * h^k := by simpa only [Nat.mul_pow] using Nat.pow_le_pow_left twice k
      _ ≤ _ := Nat.mul_le_mul_left _ hp
  have split : x^m=x^(m-r)*x^r := by rw [← Nat.pow_add]; congr 1; omega
  rw [split,← Nat.mul_assoc] at scale
  exact Nat.le_of_mul_le_mul_right scale (Nat.pow_pos xpos)

/-- The integer floor of each power is constructed inside the conclusion. -/
theorem conditional_two_prime_floor_bound {θ : Rat} (hθ : candidateBoundary < θ) (unit : θ ≤ 1)
    {D A X₀ : Nat}
    (blocks : ∀ u, X₀ ≤ u → ∀ z, u ≤ z → z < u+rationalFloor u θ →
      let l := rationalFloor z (blockExponent θ)
      0 < l ∧ l ≤ 2*rationalFloor u θ ∧
        Nonempty (ArcBlock K z l (rationalFloor u (candidateRate θ)) D A))
    {x : Nat} (xpos : 0 < x) (hx : X₀ ≤ x) :
    let k := θ.den*(candidateRate θ).den
    let m := θ.num.toNat*(candidateRate θ).den
    let r := (candidateRate θ).num.toNat*θ.den
    (exceptions x (rationalFloor x θ))^k ≤ (6*(D+A))^k * x^(m-r) := by
  apply conditional_two_prime_power_bound (K := K) hθ unit (X₀ := X₀) ?_ xpos hx
    (rationalFloor_spec x θ) (rationalFloor_spec x (candidateRate θ))
  intro u h S hu hh hs z low high
  have heq := floorPower_unique hh (rationalFloor_spec u θ)
  have seq := floorPower_unique hs (rationalFloor_spec u (candidateRate θ))
  subst h
  subst S
  exact ⟨_, rationalFloor_spec z (blockExponent θ), blocks u hu z low high⟩

/-- Ordered-field form for arbitrary real target and saving scales.
At W=X^θ, V=X^d the conclusion is the desired inequality times X^d. -/
theorem field_power_transfer {x h S D A : Nat} {W V : K}
    (floorW : (h : K) ≤ W) (floorV : V < (S : K)+1) (positive : 0 < S)
    (blocks : ∀ z, x ≤ z → z < x+h → ∃ l, 0 < l ∧ l ≤ 2*h ∧
      Nonempty (ArcBlock K z l S D A)) :
    (exceptions x h : K)*V ≤ 6*((D : K)+(A : K))*W := by
  have count := tiled_count (K := K) blocks
  have cast := OrderedRing.natCast_le_natCast_of_le (R := K) _ _ count
  simp only [Semiring.natCast_mul, Semiring.natCast_add, ← Semiring.ofNat_eq_natCast 2] at cast
  have one := OrderedRing.natCast_le_natCast_of_le (R := K) 1 S positive
  simp only [Semiring.natCast_one] at one
  have vup : V ≤ 2*(S : K) := by grind
  have left := OrderedRing.mul_le_mul_of_nonneg_left vup
    (OrderedRing.natCast_nonneg (R := K) (a := exceptions x h))
  have d0 := OrderedRing.natCast_nonneg (R := K) (a := D)
  have a0 := OrderedRing.natCast_nonneg (R := K) (a := A)
  have right := OrderedRing.mul_le_mul_of_nonneg_left floorW (show 0 ≤ (D : K)+(A : K) by grind)
  grind

end Sub325SignedMellinShort1Plus1
