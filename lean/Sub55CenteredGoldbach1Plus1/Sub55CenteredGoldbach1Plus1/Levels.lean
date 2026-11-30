import Std
import Init.Grind.Ordered.Field

namespace Sub55CenteredGoldbach1Plus1.Levels

def den : Nat := 120000
def base : Nat := 1048576
def guardBit : Nat := 524288
def step : Nat := 120

def repeatDigit (d : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => d + base * repeatDigit d n

def pass (n total : Nat) : Bool :=
  let mask := repeatDigit guardBit n
  ((total+repeatDigit (guardBit-den-1) n) &&& mask) == mask

/-- An independently testable integer witness for an entire interval of cardinalities. -/
def validPower (m τ lo hi q k : Nat) : Bool :=
  let a := k*m
  let mv := fun r => 2*k*q*r+den*τ ≤ den*(r+a)
  let hx := fun r => 6*k*q*r+den*τ ≤ den*(r+2*a)
  let gm := fun r => 20*k*q*r ≤ den*(5*r+2*a) && 20*k*q*r+5*den*τ ≤ den*(5*r+8*a)
  2*k*q ≤ den && (if lo == 0 then 2*a > τ+2*hi else
    (mv lo && mv hi) || (hx lo && hx hi) || (gm lo && gm hi))

def rowOK (m τ : Nat) : Nat → Nat → Nat → Bool
  | 0, _, blob => blob == 0
  | n+1, lo, blob =>
    let q := blob%base
    let hi := min (lo+step) τ
    (q == 0 || ((List.range 12).any fun e => validPower m τ lo hi q (e+1))) &&
      rowOK m τ n (lo+step) (blob/base)

def digit (x j : Nat) := (x >>> (20*j)) % base

theorem checked_digit {n m τ lo x j : Nat} (hj : j<n) (h : rowOK m τ n lo x = true) :
    digit x j = 0 ∨ ∃ k, 0<k ∧ k≤12 ∧
      validPower m τ (lo+j*step) (min (lo+(j+1)*step) τ) (digit x j) k = true := by
  induction n generalizing lo x j with
  | zero => omega
  | succ n ih =>
    simp only [rowOK,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,List.any_eq_true,List.mem_range] at h
    cases j with
    | zero =>
      simp only [digit,Nat.mul_zero,Nat.shiftRight_zero,Nat.zero_mul,Nat.add_zero]
      rcases h.1 with h0|⟨e,em,ok⟩
      · exact Or.inl h0
      · exact Or.inr ⟨e+1,by omega,by omega,ok⟩
    | succ j =>
      have ii := ih (lo:=lo+step) (x:=x/base) (j:=j) (by omega) h.2
      have sh : digit x (j+1) = digit (x/base) j := by
        simp only [digit,show 20*(j+1)=20+20*j by omega,Nat.shiftRight_add]
        rw [Nat.shiftRight_eq_div_pow x 20]; rfl
      rw [sh]
      simpa only [Nat.add_mul,Nat.one_mul,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using ii

theorem digit_cap {n m τ lo x j : Nat} (hj : j<n) (h : rowOK m τ n lo x = true) :
    digit x j ≤ 60000 := by
  rcases checked_digit hj h with z|⟨k,kp,_,power⟩
  · omega
  · simp only [validPower,Bool.and_eq_true,decide_eq_true_eq] at power
    have large := Nat.mul_le_mul_right (digit x j) (show 2≤2*k by omega)
    unfold den at power
    omega

/-- For each tested band the packed guard gives a *strict* additive surplus.
The bounds prevent a carry from a lower band. A three-factor call uses d=0. -/
theorem packed_surplus {a b c d n j : Nat} (hj : j<n)
    (cap : ∀ i, i<n → digit a i≤60000 ∧ digit b i≤60000 ∧ digit c i≤60000 ∧ digit d i≤60000)
    (ok : pass n (a+b+c+d) = true) :
    den < digit a j+digit b j+digit c j+digit d j := by
  induction n generalizing j a b c d with
  | zero => omega
  | succ n ih =>
    have cz := cap 0 (by omega)
    simp only [digit,Nat.mul_zero,Nat.shiftRight_zero] at cz
    let t := a+b+c+d+repeatDigit (guardBit-den-1) (n+1)
    let mask := repeatDigit guardBit (n+1)
    have he : t &&& mask = mask := by simpa [pass,t,mask] using ok
    have ma : mask%base=guardBit := by simp [mask,repeatDigit,Nat.add_mul_mod_self_left,base,guardBit]
    have mq : mask/base=repeatDigit guardBit n := by
      simp [mask,repeatDigit,Nat.add_mul_div_left,base,guardBit]
    have dt : t%base=a%base+b%base+c%base+d%base+(guardBit-den-1) ∧
        t/base=a/base+b/base+c/base+d/base+repeatDigit (guardBit-den-1) n := by
      have ha := Nat.mod_add_div a base
      have hb := Nat.mod_add_div b base
      have hc := Nat.mod_add_div c base
      have hd := Nat.mod_add_div d base
      simp only [t,repeatDigit,base,guardBit,den] at *
      omega
    cases j with
    | zero =>
      have low := congrArg (·%2^20) he
      rw [Nat.and_mod_two_pow] at low
      change t%base &&& mask%base = mask%base at low
      rw [ma,dt.1] at low
      have hle := Nat.and_le_left (n:=a%base+b%base+c%base+d%base+(guardBit-den-1)) (m:=guardBit)
      rw [low] at hle
      simp only [digit,Nat.mul_zero,Nat.shiftRight_zero,den,guardBit] at *
      omega
    | succ j =>
      have shift (v i : Nat) : digit v (i+1) = digit (v/base) i := by
        simp only [digit,show 20*(i+1)=20+20*i by omega,Nat.shiftRight_add]
        rw [Nat.shiftRight_eq_div_pow v 20]; rfl
      simp only [shift]
      apply ih (j:=j) (by omega)
      · intro i hi
        simpa only [←shift] using cap (i+1) (by omega)
      · have high := congrArg (· >>> 20) he
        rw [Nat.shiftRight_and_distrib] at high
        simp only [Nat.shiftRight_eq_div_pow] at high
        change t/base &&& (mask/base) = mask/base at high
        rw [mq,dt.2] at high
        simpa only [pass,beq_iff_eq] using high

/-- An affine inequality at two endpoints holds everywhere between them. -/
theorem affine {l h t a b : Rat} (lt : l≤t) (th : t≤h) (left : a*l≤b) (right : a*h≤b) :
    a*t≤b := by
  by_cases pos : 0≤a
  · exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_left th pos) right
  · have h' := Rat.mul_le_mul_of_nonneg_left lt (show 0≤ -a by grind)
    grind

/-- Inverse form of the three-source large-value bounds. Variables p and v
are the length and deficit after raising the polynomial to a positive power. -/
def LevelBounds (p τ r v : Rat) : Prop :=
  (r≤2*v ∨ r≤τ-p+2*v) ∧
  (r≤2*v ∨ r≤τ-2*p+6*v) ∧
  (r≤2*v ∨ 5*r≤20*v-2*p ∨ 5*r≤5*τ+20*v-8*p)

/-- Applies any one of the three witnesses to a common cardinality r.
Plateau and endpoints are rational inequalities, without logarithmic losses. -/
theorem inverse_bound {p τ l h r v b : Rat} (rl : l≤r) (rh : r≤h) (rp : 0≤r)
    (plateau : 2*b≤1) (large : LevelBounds p τ r v)
    (method : ((2*b-1)*l≤p-τ ∧ (2*b-1)*h≤p-τ) ∨
      ((6*b-1)*l≤2*p-τ ∧ (6*b-1)*h≤2*p-τ) ∨
      (((20*b-5)*l≤2*p ∧ (20*b-5)*h≤2*p) ∧
       ((20*b-5)*l≤8*p-5*τ ∧ (20*b-5)*h≤8*p-5*τ))) : b*r≤v := by
  have lead := Rat.mul_le_mul_of_nonneg_right plateau rp
  rcases method with H|H|⟨H,J⟩
  · have := affine rl rh H.1 H.2
    rcases large.1 with h|h <;> grind
  · have := affine rl rh H.1 H.2
    rcases large.2.1 with h|h <;> grind
  · have := affine rl rh H.1 H.2
    have := affine rl rh J.1 J.2
    rcases large.2.2 with h|h|h <;> grind

end Sub55CenteredGoldbach1Plus1.Levels
