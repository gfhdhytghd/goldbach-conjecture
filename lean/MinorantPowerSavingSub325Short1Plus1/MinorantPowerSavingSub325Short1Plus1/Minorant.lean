import Std

/-- Divisor definition, local to this dependency-free package. -/
def Nat.Prime (p : Nat) : Prop := 2 ≤ p ∧ ∀ d, d ∣ p → d=1 ∨ d=p

namespace MinorantPowerSavingSub325Short1Plus1

def subsetProducts : List Nat → List Nat
  | [] => [1]
  | p :: tail =>
    let rest := subsetProducts tail
    rest ++ rest.map (p*·)

structure Marking where
  label : Nat → Nat
  base : Nat
  lower : Nat
  upper : Nat

def rough (c : Marking) (ps : List Nat) : Bool := ps.all (fun p => c.base ≤ c.label p)

def mediumCount (c : Marking) (ps : List Nat) : Nat :=
  ps.eraseDups.countP (fun p => c.base ≤ c.label p && c.label p < c.lower)

def balanced (c : Marking) (ps : List Nat) : Bool :=
  (subsetProducts (ps.map c.label)).any (fun n => c.lower ≤ n && n ≤ c.upper)

/-- The base sieve, negative medium-prime row, negative large least-prime row
and the recoverable part of the positive row. Distinct medium divisors count
once even on nonsquarefree inputs. The function is used on m>1. -/
def buchstabWeight (c : Marking) (ps : List Nat) : Int :=
  let t := mediumCount c ps
  if rough c ps then
    1 - (t : Int) - (if ps.length ≠ 1 ∧ t=0 then 1 else 0) +
      (if balanced c ps then ((t-1 : Nat) : Int) else 0)
  else 0

theorem composite_rows (c : Marking) (ps : List Nat) (h : ps.length ≠ 1) :
    buchstabWeight c ps =
      -(if rough c ps && !balanced c ps then (((mediumCount c ps)-1 : Nat) : Int) else 0) := by
  unfold buchstabWeight
  cases hr : rough c ps <;> cases hb : balanced c ps <;>
    cases hm : mediumCount c ps <;> simp [h] <;> omega

theorem singleton_upper (c : Marking) (p : Nat) : buchstabWeight c [p] ≤ 1 := by
  unfold buchstabWeight
  cases hr : rough c [p] <;> cases hb : balanced c [p] <;>
    cases hm : mediumCount c [p] <;> simp <;> omega

noncomputable def primeIndicator (n : Nat) : Int := by
  classical
  exact if Nat.Prime n then 1 else 0

theorem pointwise_minorant (c : Marking) {m : Nat} (ps : List Nat)
    (fac : ps.prod=m) (pr : ∀ p ∈ ps, Nat.Prime p) :
    buchstabWeight c ps ≤ primeIndicator m := by
  classical
  by_cases h : ps.length = 1
  · cases ps with
    | nil => simp at h
    | cons p tail =>
      have eq : tail = [] := by simpa using h
      subst tail
      have hp := pr p (by simp)
      have em : p=m := by simpa using fac
      simpa [← em, primeIndicator,hp] using singleton_upper c p
  · rw [composite_rows c ps h]
    unfold primeIndicator
    split <;> split <;> omega

/-- The first small prime that crosses A overshoots it by at most its own
size factor Z. All prior factors and the crossing prime stay on the left. -/
theorem greedy_split (d A Z : Nat) (xs : List Nat) (start : d < A)
    (small : ∀ p ∈ xs, p ≤ Z) :
    d*xs.prod < A ∨ ∃ left p right, xs = left ++ p :: right ∧
      d*left.prod < A ∧ A ≤ d*left.prod*p ∧ d*left.prod*p ≤ A*Z := by
  induction xs generalizing d with
  | nil => simp [start]
  | cons x xs ih =>
    have hx := small x (by simp)
    by_cases cross : A ≤ d*x
    · right
      exact ⟨[],x,xs,rfl,by simpa,by simpa,
        by simpa using Nat.mul_le_mul (Nat.le_of_lt start) hx⟩
    · have step := ih (d*x) (by omega) (fun p hp => small p (by simp [hp]))
      rcases step with done | ⟨a,p,b,eq,below,above,upper⟩
      · left; simpa [Nat.mul_assoc] using done
      · right; exact ⟨x::a,p,b,by simp [eq],by simpa [Nat.mul_assoc] using below,
           by simpa [Nat.mul_assoc] using above, by simpa [Nat.mul_assoc] using upper⟩

/-- Signed contributions before and at the first crossing. The list is the
increasing list of small prime divisors of the input integer. Once a divisor
crosses the threshold, all subsets of its remaining suffix cancel unless
that suffix is empty. The empty list has just the empty subset. -/
def stoppedRows (A d : Nat) : List Nat → Int × Int
  | [] => (1, 0)
  | p :: rest =>
    let skipped := stoppedRows A d rest
    let included := if A ≤ d*p then (0, if rest.isEmpty then 1 else 0)
                else stoppedRows A (d*p) rest
    (skipped.1-included.1, skipped.2-included.2)

theorem stopped_rows_exact (A d : Nat) (divisors : List Nat) :
    (stoppedRows A d divisors).1 + (stoppedRows A d divisors).2 =
      (if divisors.isEmpty then 1 else 0) := by
  induction divisors generalizing d with
  | nil => rfl
  | cons p rest ih =>
    have skipped := ih d
    have included := ih (d*p)
    simp only [stoppedRows, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
    split <;> grind

end MinorantPowerSavingSub325Short1Plus1

namespace MinorantPowerSavingSub325Short1Plus1

theorem averaged_minorant {m : Nat} (ps : List Nat) (prod_eq : ps.prod=m)
    (pr : ∀ p ∈ ps, Nat.Prime p) (marks : List (Rat × Marking))
    (nonneg : ∀ pair ∈ marks, 0 ≤ pair.1)
    (unit : (marks.map Prod.fst).sum=1) :
    (marks.map (fun (w,c) => w * (buchstabWeight c ps : Rat))).sum ≤ (primeIndicator m : Rat) := by
  suffices bound : ∀ li : List (Rat × Marking), (∀ pair ∈ li, 0 ≤ pair.1) →
      (li.map (fun (w,c) => w * (buchstabWeight c ps : Rat))).sum ≤
      (li.map Prod.fst).sum * (primeIndicator m : Rat) by
    simpa [unit] using bound marks nonneg
  intro li
  induction li with
  | nil => simp
  | cons item rest ih =>
    obtain ⟨w,c⟩ := item
    intro hw
    have pos : 0 ≤ w := hw (w,c) (by simp)
    have ht := ih (fun pair hp => hw pair (by simp [hp]))
    have hi := pointwise_minorant c ps prod_eq pr
    have hq : (buchstabWeight c ps : Rat) ≤ (primeIndicator m : Rat) := by exact_mod_cast hi
    have hp := Rat.mul_le_mul_of_nonneg_left hq pos
    simp only [List.map_cons, List.sum_cons]
    grind

theorem masked_minorant {p : Nat} {value mask : Rat} (hm : 0 ≤ mask)
    (cap : mask ≤ 1) (h : value ≤ (primeIndicator p : Rat)) :
    mask*value ≤ (primeIndicator p : Rat) := by
  classical
  have prod := Rat.mul_le_mul_of_nonneg_left h hm
  unfold primeIndicator at *
  split at * <;> simp_all <;> grind

end MinorantPowerSavingSub325Short1Plus1

namespace MinorantPowerSavingSub325Short1Plus1

/-- On the long support a rough composite without medium primes is a pair. -/
theorem no_large_triple (c : Marking) {m : Nat} (ps : List Nat)
    (fac : ps.prod = m) (large : 8*m < c.lower^3)
    (smallMark : ∀ p ∈ ps, c.label p ≤ 2*p)
    (pr : ∀ p ∈ ps, Nat.Prime p) (hr : rough c ps)
    (hm : mediumCount c ps = 0) : ps.length ≤ 2 := by
  have big : ∀ p ∈ ps, c.lower ≤ 2*p := by
    intro p hp
    have marked := smallMark p hp
    have above := List.all_eq_true.mp hr p hp
    have none := List.countP_eq_zero.mp hm p (List.mem_eraseDups.mpr hp)
    simp at above none
    grind
  cases ps with
  | nil => simp
  | cons p rest =>
    cases rest with
    | nil => simp
    | cons q more =>
      cases more with
      | nil => simp
      | cons r tail =>
        have pl := big p (by simp)
        have ql := big q (by simp)
        have rl := big r (by simp)
        have positiveTail : 0 < tail.prod := by
          have positiveList : ∀ l : List Nat, (∀ i ∈ l, 0 < i) → 0 < l.prod := by
            intro l
            induction l with
            | nil => simp
            | cons n ns ih =>
              intro h
              exact Nat.mul_pos (h n (by simp)) (ih (fun i hi => h i (by simp [hi])))
          apply positiveList
          intro i hi
          have hp := (pr i (by simp [hi])).1
          omega
        have triple := Nat.mul_le_mul (Nat.mul_le_mul pl ql) rl
        have extend := Nat.mul_le_mul_left (p*(q*r)) (show 1 ≤ tail.prod by omega)
        simp only [List.prod_cons] at fac
        have full : 8*(p*(q*r)) ≤ 8*m := by
          rw [← fac]
          apply Nat.mul_le_mul_left
          simpa [Nat.mul_assoc] using extend
        have impossible : c.lower^3 ≤ 8*(p*(q*r)) := by grind
        omega

/-- Literal negative semiprime row. Roughness has already been tested. -/
def literalWeight (c : Marking) (ps : List Nat) : Int :=
  let t := mediumCount c ps
  if rough c ps then
    1 - (t : Int) - (if ps.length=2 ∧ t=0 then 1 else 0) +
      (if balanced c ps then ((t-1 : Nat) : Int) else 0)
  else 0

theorem literal_on_support (c : Marking) {m : Nat} (ps : List Nat)
    (fac : ps.prod = m) (hm : 1 < m) (large : 8*m < c.lower^3)
    (marks : ∀ p ∈ ps, c.label p ≤ 2*p) (pr : ∀ p ∈ ps, Nat.Prime p) :
    literalWeight c ps = buchstabWeight c ps := by
  have pos : 0 < ps.length := by cases ps <;> simp_all
  unfold literalWeight buchstabWeight
  cases hr : rough c ps
  · simp
  · by_cases empty : mediumCount c ps = 0
    · have n := no_large_triple c ps fac large marks pr hr empty
      have iff : ps.length=2 ↔ ps.length ≠ 1 := by omega
      simp [iff,empty]
    · simp [empty]

theorem literal_prime_minorant (c : Marking) {m : Nat} (ps : List Nat)
    (fac : ps.prod = m) (hm : 1 < m) (large : 8*m < c.lower^3)
    (marks : ∀ p ∈ ps, c.label p ≤ 2*p) (pr : ∀ p ∈ ps, Nat.Prime p) :
    literalWeight c ps ≤ primeIndicator m := by
  rw [literal_on_support c ps fac hm large marks pr]
  exact pointwise_minorant c ps fac pr

end MinorantPowerSavingSub325Short1Plus1
