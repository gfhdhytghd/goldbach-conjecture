import BilinearParityBreak1Plus1.Basic

namespace BilinearParityBreak1Plus1

/-- Usual positive-integer primality, with bounded quantification for replay. -/
def Prime (p : Nat) : Prop := 2 ≤ p ∧ ∀ d : Fin p, d.val ∣ p → d.val = 1
instance (p : Nat) : Decidable (Prime p) := by unfold Prime; infer_instance

/-- The bounded test is exactly usual primality on the natural numbers. -/
theorem prime_iff_divisors (p : Nat) :
    Prime p ↔ 2 ≤ p ∧ ∀ d : Nat, d ∣ p → d = 1 ∨ d = p := by
  constructor
  · rintro ⟨hp, h⟩
    refine ⟨hp, fun d hd => ?_⟩
    have le := Nat.le_of_dvd (by omega : 0 < p) hd
    by_cases eq : d = p
    · exact Or.inr eq
    · exact Or.inl (h ⟨d, by omega⟩ hd)
  · rintro ⟨hp, h⟩
    exact ⟨hp, fun d hd => (h d.val hd).resolve_right (Nat.ne_of_lt d.isLt)⟩

def primeCostNat (n : Nat) : Rat := if Prime n then 1 else 0
def shifted (N n : Nat) : Rat := primeCostNat (N-n)
def slab (X : Nat) := (List.range (X+1)).filter (fun n => X < 2*n)

structure Exponent where
  num : Nat
  den : Nat
  positive : 0 < den := by decide
  deriving DecidableEq

/-- Exact versions of d ≤ X^γ and (X/2)^a < d for positive integral d. -/
def AtMost (X d : Nat) (g : Exponent) : Prop := d^g.den ≤ X^g.num
def AboveHalfScale (X d : Nat) (a : Exponent) : Prop := X^a.num < 2^a.num * d^a.den

structure Probe where
  factors : List (Nat × Rat)
  lower : Nat → Nat
  upper : Nat → Nat
  cofactor : Nat → Rat
  bilinear : Bool
  error : Rat

/-- Coefficients already include signed dual multipliers. Type II has one
separated cofactor coefficient and no divisor-dependent interval. -/
def Probe.legal (P : Probe) (X : Nat) (g a b : Exponent) : Prop :=
  0 ≤ P.error ∧ ∀ z ∈ P.factors, 0 < z.1 ∧
    (if P.bilinear then AboveHalfScale X z.1 a ∧ AtMost X z.1 b else AtMost X z.1 g)

def Probe.eval (P : Probe) (n : Nat) : Rat :=
  sumOn P.factors fun (d,c) =>
    if d ∣ n then
      if P.bilinear then c * P.cofactor (n/d)
      else if P.lower d ≤ n/d ∧ n/d ≤ P.upper d then c else 0
    else 0

def momentNat (X : Nat) (f w : Nat → Rat) := sumOn (slab X) fun n => f n * w n

def Probe.matches (P : Probe) (N X : Nat) (ref : Nat → Rat) : Prop :=
  let obs := momentNat X P.eval (shifted N)
  let model := momentNat X P.eval ref
  model - P.error ≤ obs ∧ obs ≤ model + P.error

def budget (rows : List Probe) (X : Nat) (ref : Nat → Rat) : Rat :=
  sumOn rows fun r => momentNat X r.eval ref - r.error

/-- A finite I/II certificate with a pointwise prime minorant. All observational
premises test divisor or separated bilinear sums on the actual shifted primes. -/
structure ArithmeticCertificate (N X : Nat) (g a b : Exponent)
    (rows : List Probe) (ref : Nat → Rat) : Prop where
  range : X ≤ N
  legal : ∀ r ∈ rows, r.legal X g a b
  estimates : ∀ r ∈ rows, r.matches N X ref
  minorant : ∀ n ∈ slab X, sumOn rows (fun r => r.eval n) ≤ primeCostNat n

theorem arithmetic_lower_bound {N X g a b rows ref}
    (C : ArithmeticCertificate N X g a b rows ref) :
    budget rows X ref ≤ momentNat X primeCostNat (shifted N) := by
  have bnd := sum_mono (s := rows) (fun r hr => (C.estimates r hr).1)
  apply Rat.le_trans bnd
  unfold momentNat
  rw [sum_swap]
  apply sum_mono
  intro n hn
  rw [← sum_mul]
  have h : 0 ≤ shifted N n := by unfold shifted primeCostNat; split <;> decide
  exact Rat.mul_le_mul_of_nonneg_right (C.minorant n hn) h

theorem typeI_plus_narrow_typeII_implies_1plus1_goldbach {N X g a b rows ref}
    (C : ArithmeticCertificate N X g a b rows ref) (h : 0 < budget rows X ref) :
    ∃ p₁ p₂, Prime p₁ ∧ Prime p₂ ∧ N = p₁+p₂ := by
  have hb := arithmetic_lower_bound C
  have pos : 0 < momentNat X primeCostNat (shifted N) := by grind
  apply Classical.byContradiction
  intro none
  have vanish : ∀ n ∈ slab X, primeCostNat n * shifted N n = 0 := by
    intro n hn
    have mem := (List.mem_filter.mp hn).1
    have le := List.mem_range.mp mem
    have bound := C.range
    by_cases hp : Prime n
    · have hq : ¬Prime (N-n) := by
        intro hq; exact none ⟨n,N-n,hp,hq,by omega⟩
      simp [shifted,primeCostNat,hq,Rat.mul_zero]
    · simp [primeCostNat,hp,Rat.zero_mul]
  have z : momentNat X primeCostNat (shifted N) = 0 :=
    (sum_congr vanish).trans (sum_zero _)
  rw [z] at pos
  exact (by decide : ¬ (0:Rat)<0) pos

namespace Example32

def typeI : Probe :=
  ⟨[(1,1),(2,-1),(3,-1),(5,-1)], fun _ => 0, fun _ => 32, fun _ => 1, false, 0⟩
def typeII : Probe :=
  ⟨[(5,1)], fun _ => 0, fun _ => 32, fun e => if 2 ∣ e ∨ 3 ∣ e then 1 else 0, true, 1⟩
def rows := [typeI,typeII]
def ref (_ : Nat) : Rat := 1

theorem pointwise : ∀ n ∈ slab 32, sumOn rows (fun r => r.eval n) ≤ primeCostNat n := by decide +kernel

theorem discrepancies : typeI.matches 32 32 ref ∧ typeII.matches 32 32 ref := by unfold Probe.matches; decide +kernel

def gamma : Exponent := ⟨4,7,by decide⟩
def left : Exponent := ⟨9,20,by decide⟩
def right : Exponent := ⟨1,2,by decide⟩

theorem admissible : ArithmeticCertificate 32 32 gamma left right rows ref := by
  constructor
  · decide
  · intro r hr
    simp [rows] at hr
    rcases hr with h|h <;> subst r <;> unfold Probe.legal
    all_goals
      simp only [typeI, typeII, Bool.false_eq_true, ite_false, ite_true, AtMost,
        AboveHalfScale, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true]
      decide +kernel
  · intro r hr
    simp [rows] at hr
    exact hr.elim (fun e => e ▸ discrepancies.1) (fun e => e ▸ discrepancies.2)
  · exact pointwise

theorem budgets : budget [typeI] 32 ref = 0 ∧ budget rows 32 ref = 1 := by decide +kernel

theorem goldbach : ∃ p₁ p₂, Prime p₁ ∧ Prime p₂ ∧ 32 = p₁+p₂ :=
  typeI_plus_narrow_typeII_implies_1plus1_goldbach admissible (by rw [budgets.2]; decide)

end Example32
end BilinearParityBreak1Plus1
