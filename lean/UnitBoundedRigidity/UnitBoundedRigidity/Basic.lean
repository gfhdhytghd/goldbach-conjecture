import Std

namespace UnitBoundedRigidity

/-- Divisor characterization, with a finite decidable quantifier. -/
def Prime (p : Nat) : Prop := 2 ≤ p ∧ ∀ d : Fin p, d.val ∣ p → d.val = 1

instance (p : Nat) : Decidable (Prime p) :=
  inferInstanceAs (Decidable (2 ≤ p ∧ ∀ d : Fin p, d.val ∣ p → d.val = 1))

theorem square_nonneg (x : Rat) : 0 ≤ x^2 := by
  rcases Rat.le_total (a := 0) (b := x) with h | h
  · have := Rat.mul_nonneg h h
    grind
  · have := Rat.mul_nonneg (a := -x) (b := -x) (by grind) (by grind)
    grind

theorem abs_le_iff (x c : Rat) : x.abs ≤ c ↔ -c ≤ x ∧ x ≤ c := by
  rcases Rat.le_total (a := 0) (b := x) with h | h
  · rw [Rat.abs_of_nonneg h]; grind
  · rw [Rat.abs_of_nonpos h]; grind

/-- A prime coordinate and the independent divisibility probability at that coordinate. -/
structure Site where
  prime : Nat
  isPrime : Prime prime
  g : Rat
  positive : 0 < g
  ltOne : g < 1

def Site.h (p : Site) : Rat := p.g / (1 - p.g)

theorem Site.h_pos (p : Site) : 0 < p.h :=
  Rat.mul_pos p.positive (Rat.inv_pos.mpr (by have := p.ltOne; grind))

theorem Site.h_relation (p : Site) : p.g * (1 + p.h) = p.h := by
  have hc := Rat.div_mul_cancel (a := p.g) (b := 1-p.g)
    (by have := p.ltOne; grind)
  change p.h * (1-p.g) = p.g at hc
  grind

/-- One bit per prime in the input list. The empty mask represents the divisor 1. -/
inductive Mask : List Site → Type
  | nil : Mask []
  | bit {p : Site} {s : List Site} (selected : Bool) (tail : Mask s) : Mask (p :: s)
  deriving DecidableEq

namespace Mask

def empty : (s : List Site) → Mask s
  | [] => nil
  | _ :: s => bit false (empty s)

def value : Mask s → Nat
  | nil => 1
  | @bit p _ b d => if b then p.prime * value d else value d

def g : Mask s → Rat
  | nil => 1
  | @bit p _ b d => if b then p.g * g d else g d

def h : Mask s → Rat
  | nil => 1
  | @bit p _ b d => if b then p.h * h d else h d

def mu : Mask s → Rat
  | nil => 1
  | bit b d => if b then -mu d else mu d

def join : Mask s → Mask s → Mask s
  | nil, nil => nil
  | bit a d, bit b e => bit (a || b) (join d e)

def meet : Mask s → Mask s → Mask s
  | nil, nil => nil
  | bit a d, bit b e => bit (a && b) (meet d e)

/-- The incidence matrix of subset inclusion. -/
def inc : Mask s → Mask s → Rat
  | nil, nil => 1
  | bit a j, bit b d => if a && !b then 0 else inc j d

@[simp] theorem value_empty (s) : (empty s).value = 1 := by induction s <;> simp [empty,value, *]
@[simp] theorem g_empty (s) : (empty s).g = 1 := by induction s <;> simp [empty,g, *]
@[simp] theorem h_empty (s) : (empty s).h = 1 := by induction s <;> simp [empty,h, *]
@[simp] theorem mu_empty (s) : (empty s).mu = 1 := by induction s <;> simp [empty,mu, *]

theorem g_pos (d : Mask s) : 0 < d.g := by
  induction d with
  | nil => decide
  | @bit p _ b d ih => cases b <;> first | exact ih | exact Rat.mul_pos p.positive ih

theorem h_pos (d : Mask s) : 0 < d.h := by
  induction d with
  | nil => decide
  | @bit p _ b d ih => cases b <;> first | exact ih | exact Rat.mul_pos p.h_pos ih

theorem mu_sign (d : Mask s) : d.mu = 1 ∨ d.mu = -1 := by
  induction d with
  | nil => exact Or.inl rfl
  | bit b d ih => cases b <;> simp [mu] <;> grind

theorem value_join_ge (d e : Mask s) : e.value ≤ (join d e).value := by
  induction d with
  | nil => cases e; exact Nat.le_refl _
  | @bit p _ a d ih =>
    cases e with
    | bit b e =>
      have he := ih e
      have hp : 1 ≤ p.prime := by have := p.isPrime.1; omega
      cases a <;> cases b <;> simp only [join,value,Bool.or_false,Bool.or_true,
        Bool.false_eq_true,ite_false,ite_true]
      · exact he
      · exact Nat.mul_le_mul_left _ he
      · exact Nat.le_trans he (Nat.le_mul_of_pos_left _ hp)
      · exact Nat.mul_le_mul_left _ he

theorem join_comm (d e : Mask s) : join d e = join e d := by
  induction d with
  | nil => cases e; rfl
  | bit a d ih => cases e with | bit b e => simp only [join, ih e, Bool.or_comm a b]

/-- Count each Boolean mask exactly once. -/
def total : (s : List Site) → (Mask s → Rat) → Rat
  | [], f => f nil
  | p :: s, f => total s (fun d => f (.bit (p := p) false d)) +
                  total s (fun d => f (.bit true d))

theorem total_congr {s} {f u : Mask s → Rat} (eqn : ∀ d, f d = u d) :
    total s f = total s u := congrArg (total s) (funext eqn)

theorem total_add (s) (f u : Mask s → Rat) :
    total s (fun d => f d + u d) = total s f + total s u := by
  induction s with
  | nil => rfl
  | cons p s ih => simp only [total, ih]; grind

theorem total_scale (s) (a : Rat) (f : Mask s → Rat) :
    total s (fun d => a * f d) = a * total s f := by
  induction s with
  | nil => rfl
  | cons p s ih => simp only [total, ih]; grind

@[simp] theorem total_zero (s) : total s (fun _ => 0) = 0 := by
  induction s <;> simp [total, *, Rat.zero_add]

theorem total_swap (s t) (f : Mask s → Mask t → Rat) :
    total s (fun d => total t (f d)) = total t (fun e => total s (fun d => f d e)) := by
  induction s with
  | nil => rfl
  | cons p s ih => simp only [total, total_add, ih]

theorem total_mono (s) {f u : Mask s → Rat} (hle : ∀ d, f d ≤ u d) :
    total s f ≤ total s u := by
  induction s with
  | nil => exact hle _
  | cons p s ih =>
    have h₀ := ih (fun d => hle (.bit false d))
    have h₁ := ih (fun d => hle (.bit true d))
    unfold total
    grind

theorem total_nonneg (s) {f : Mask s → Rat} (hn : ∀ d, 0 ≤ f d) : 0 ≤ total s f := by
  simpa using total_mono s (f := fun _ => 0) hn

theorem term_le_total {s} {f : Mask s → Rat} (hn : ∀ d, 0 ≤ f d) (d : Mask s) :
    f d ≤ total s f := by
  induction d with
  | nil => exact Rat.le_refl
  | @bit p s b d ih =>
    have hfalse := total_nonneg s (fun e => hn (.bit (p := p) false e))
    have htrue := total_nonneg s (fun e => hn (.bit (p := p) true e))
    have hd := ih (fun e => hn (.bit (p := p) b e))
    cases b <;> simp only [total] <;> grind

/-- Submask and supermask sums (the two zeta transforms). -/
def subSum (j : Mask s) (f : Mask s → Rat) : Rat :=
  match j with
  | nil => f nil
  | bit false j => subSum j (fun b => f (.bit false b))
  | bit true j => subSum j (fun b => f (.bit false b)) + subSum j (fun b => f (.bit true b))

def above (j : Mask s) (f : Mask s → Rat) : Rat :=
  match j with
  | nil => f nil
  | bit false j => above j (fun d => f (.bit false d)) + above j (fun d => f (.bit true d))
  | bit true j => above j (fun d => f (.bit true d))

theorem subSum_empty (s) (f : Mask s → Rat) : subSum (empty s) f = f (empty s) := by
  induction s with
  | nil => rfl
  | cons p s ih => simp only [empty, subSum, ih]

theorem above_empty (s) (f : Mask s → Rat) : above (empty s) f = total s f := by
  induction s with
  | nil => rfl
  | cons p s ih => simp only [empty, above, total, ih]

theorem subSum_scale (j : Mask s) (a : Rat) (f : Mask s → Rat) :
    subSum j (fun d => a * f d) = a * subSum j f := by
  induction j with
  | nil => rfl
  | bit b j ih => cases b <;> simp only [subSum, ih] <;> grind

theorem above_scale (j : Mask s) (a : Rat) (f : Mask s → Rat) :
    above j (fun d => a * f d) = a * above j f := by
  induction j with
  | nil => rfl
  | bit b j ih => cases b <;> simp only [above, ih] <;> grind

theorem above_add (j : Mask s) (f u : Mask s → Rat) :
    above j (fun d => f d + u d) = above j f + above j u := by
  induction j with
  | nil => rfl
  | bit b j ih => cases b <;> simp only [above, ih] <;> grind

theorem above_inc (j : Mask s) (f : Mask s → Rat) :
    above j f = total s (fun d => inc j d * f d) := by
  induction j with
  | nil => simp [above,total,inc]
  | bit b j ih => cases b <;> simp [above,total,inc,ih, Rat.zero_add]

theorem subSum_inc (k : Mask s) (f : Mask s → Rat) :
    subSum k f = total s (fun j => inc j k * f j) := by
  induction k with
  | nil => simp [subSum,total,inc]
  | bit b k ih => cases b <;> simp [subSum,total,inc,ih, Rat.add_zero]

theorem inc_meet (j d e : Mask s) : inc j (meet d e) = inc j d * inc j e := by
  induction j with
  | nil => cases d; cases e; simp [inc, meet]
  | bit a j ih =>
    cases d with | bit b d =>
      cases e with | bit c e =>
        cases a <;> cases b <;> cases c <;> simp [inc,meet,ih]

theorem inc_value_le {j d : Mask s} (hi : inc j d ≠ 0) : j.value ≤ d.value := by
  induction j with
  | nil => cases d; exact Nat.le_refl _
  | @bit p _ a j ih =>
    cases d with | bit b d =>
      have hp : 1 ≤ p.prime := by have := p.isPrime.1; omega
      cases a <;> cases b <;> simp [inc,value] at hi ⊢
      · exact ih hi
      · exact Nat.le_trans (ih hi) (Nat.le_mul_of_pos_left _ hp)
      · exact Nat.mul_le_mul_left _ (ih hi)

theorem above_supported {s} {D : Nat} {f : Mask s → Rat}
    (supp : ∀ d, D < d.value → f d = 0) (j : Mask s) (hj : D < j.value) :
    above j f = 0 := by
  rw [above_inc, ← total_zero s]
  apply total_congr
  intro d
  by_cases hi : inc j d = 0
  · simp [hi]
  · simp [supp d (Nat.lt_of_lt_of_le hj (inc_value_le hi))]

/-- Boolean-lattice Möbius inversion, with the sign on the intermediate mask. -/
theorem signed_inversion (j : Mask s) (f : Mask s → Rat) :
    above j (fun d => d.mu * above d f) = j.mu * f j := by
  induction j with
  | nil => rfl
  | @bit p s b j ih =>
    let f₀ (d : Mask s) := f (.bit (p := p) false d)
    let f₁ (d : Mask s) := f (.bit (p := p) true d)
    have neg (d : Mask s) : -d.mu * above d f₁ = (-1) * (d.mu * above d f₁) := by grind
    cases b
    · change above j (fun d => d.mu * (above d f₀ + above d f₁)) +
          above j (fun d => -d.mu * above d f₁) = j.mu * f₀ j
      simp only [Rat.mul_add, neg, above_add, above_scale, ih]
      grind
    · change above j (fun d => -d.mu * above d f₁) = -j.mu * f₁ j
      simp only [neg, above_scale, ih]
      grind


/-- Probability of a fixed bit, and of an entire vector of independent bits. -/
def bitProbability (g : Rat) (b : Bool) : Rat := if b then g else 1 - g

def independentMass : Mask s → Rat
  | nil => 1
  | @bit p _ b k => bitProbability p.g b * independentMass k

theorem independentMass_nonneg (d : Mask s) : 0 ≤ independentMass d := by
  induction d with
  | nil => decide
  | @bit p _ b d ih =>
    apply Rat.mul_nonneg _ ih
    have := p.positive
    have := p.ltOne
    cases b <;> simp [bitProbability] <;> grind

theorem independentMass_total (s) : total s independentMass = 1 := by
  induction s with
  | nil => rfl
  | cons p s ih => simp [total, independentMass, total_scale, bitProbability, ih]; grind

theorem total_mul_right (s) (f : Mask s → Rat) (a : Rat) :
    total s (fun d => f d * a) = total s f * a := by
  simpa only [Rat.mul_comm _ a] using total_scale s a f

end Mask
end UnitBoundedRigidity
