import Std

namespace TransferenceThreshold1Plus1.Walsh

abbrev Digit := Bool × Bool

/-- A word of d pairs of bits, representing the group (Z/2)^(2d). -/
def Word : Nat → Type
  | 0 => Unit
  | d+1 => Digit × Word d

instance wordDecEq : (d : Nat) → DecidableEq (Word d)
  | 0 => inferInstanceAs (DecidableEq Unit)
  | d+1 =>
    letI := wordDecEq d
    inferInstanceAs (DecidableEq (Digit × Word d))

def cubeSum : (d : Nat) → (Word d → Int) → Int
  | 0, f => f ()
  | d+1, f =>
    cubeSum d (fun x => f ((false,false),x)) + cubeSum d (fun x => f ((false,true),x)) +
    cubeSum d (fun x => f ((true,false),x)) + cubeSum d (fun x => f ((true,true),x))

private theorem mul_sum (d : Nat) (a : Int) (f : Word d → Int) :
    cubeSum d (fun x => a*f x) = a*cubeSum d f := by
  induction d with
  | zero => rfl
  | succ d ih => simp only [cubeSum, ih]; grind

def sign (b : Bool) : Int := if b then -1 else 1

private theorem sign_xor (a b : Bool) : sign (a ^^ b) = sign a * sign b := by
  cases a <;> cases b <;> decide

def dot (r x : Digit) : Bool := (r.1 && x.1) ^^ (r.2 && x.2)

def character : (d : Nat) → Word d → Word d → Int
  | 0, _, _ => 1
  | d+1, (r,rs), (x,xs) => sign (dot r x) * character d rs xs

def quadratic : (d : Nat) → Word d → Bool
  | 0, _ => false
  | d+1, (x,xs) => (x.1 && x.2) ^^ quadratic d xs

def zeroWord : (d : Nat) → Word d
  | 0 => ()
  | d+1 => ((false,false),zeroWord d)

def graph (d : Nat) (x : Word d) (b : Bool) : Int := if b = quadratic d x then 1 else 0

/-- Unnormalised Fourier inner product on Word d × Bool. -/
def coefficient (d : Nat) (r : Word d) (c : Bool) : Int :=
  cubeSum d fun x => character d r x * (graph d x false + sign c * graph d x true)

theorem pair_avoidance (d : Nat) (x : Word d) (b : Bool) :
    graph d x b + graph d x (!b) = 1 ∧ graph d x b * graph d x (!b) = 0 := by
  cases h : quadratic d x <;> cases b <;> simp [graph, h]

private def twist (c : Bool) (x : Digit) (r : Digit) : Int :=
  sign (dot r x) * (if c then sign (x.1 && x.2) else 1)

private def kernel : (d : Nat) → Word d → Bool → Word d → Int
  | 0, _, _, _ => 1
  | d+1, (r,rs), c, (x,xs) => twist c x r * kernel d rs c xs

private theorem kernel_eq (d : Nat) (r : Word d) (c : Bool) (x : Word d) :
    character d r x * (if c then sign (quadratic d x) else 1) = kernel d r c x := by
  induction d with
  | zero => cases c <;> rfl
  | succ d ih =>
    obtain ⟨r,rs⟩ := r
    obtain ⟨x,xs⟩ := x
    cases c <;> simp only [character, quadratic, sign_xor, kernel, twist, Bool.false_eq_true,
      ite_false, ite_true, ← ih] <;> grind

private theorem coefficient_kernel (d : Nat) (r : Word d) (c : Bool) :
    coefficient d r c = cubeSum d (kernel d r c) := by
  unfold coefficient
  apply congrArg (cubeSum d)
  funext x
  rw [← kernel_eq]
  cases c <;> cases h : quadratic d x <;> simp [graph, h, sign]

private def localSum (r : Digit) (c : Bool) : Int :=
  twist c (false,false) r + twist c (false,true) r +
  twist c (true,false) r + twist c (true,true) r

private theorem step (d : Nat) (r : Digit) (rs : Word d) (c : Bool) :
    coefficient (d+1) (r,rs) c = localSum r c * coefficient d rs c := by
  rw [coefficient_kernel (d+1) (r,rs) c, coefficient_kernel d rs c]
  simp only [cubeSum, kernel, mul_sum, localSum]
  grind

private theorem local_bent (r : Digit) : localSum r true = 2 * sign (r.1 && r.2) := by
  obtain ⟨a,b⟩ := r; cases a <;> cases b <;> decide

/-- Each of the 4^d frequencies with final bit 1 has absolute value exactly 2^d. -/
theorem bent_spectrum (d : Nat) (r : Word d) :
    coefficient d r true = (2 : Int)^d * sign (quadratic d r) := by
  induction d with
  | zero => rfl
  | succ d ih =>
    obtain ⟨r,rs⟩ := r
    rw [step, local_bent, ih, Int.pow_succ, quadratic, sign_xor]
    grind

/-- The DC mass is 4^d in a group of order 2*4^d. Every other final-bit-zero
    frequency vanishes. -/
theorem untwisted_spectrum (d : Nat) (r : Word d) :
    coefficient d r false = if r = zeroWord d then (4 : Int)^d else 0 := by
  induction d with
  | zero => cases r; rfl
  | succ d ih =>
    obtain ⟨⟨a,b⟩,rs⟩ := r
    rw [step, ih]
    cases a <;> cases b <;> by_cases hr : rs = zeroWord d <;>
      simp [zeroWord, hr, localSum, twist, dot, sign, Int.pow_succ] <;> grind

/-- Binary convolution at t=(0,...,0,1); subtraction equals addition in this group. -/
def binary (d : Nat) : Int :=
  cubeSum d fun x => graph d x false * graph d x true + graph d x true * graph d x false

theorem binary_zero (d : Nat) : binary d = 0 := by
  have z (d : Nat) : cubeSum d (fun _ => (0 : Int)) = 0 := by
    induction d <;> simp [cubeSum, *]
  unfold binary
  rw [← z d]
  apply congrArg (cubeSum d)
  funext x
  have h := (pair_avoidance d x false).2
  have h' := (pair_avoidance d x true).2
  simp only [Bool.not_false, Bool.not_true] at h h'
  grind

def xorWord : (d : Nat) → Word d → Word d → Word d
  | 0, _, _ => ()
  | d+1, (a,x), (b,y) => ((a.1 ^^ b.1, a.2 ^^ b.2), xorWord d x y)

/-- Once x,y are chosen, the three word coordinates must be x,y,x+y and
    the first two last bits are fixed by the graph. The required third bit
    is 1 xor quadratic(x) xor quadratic(y). -/
def ternary (d : Nat) : Int := cubeSum d fun x => cubeSum d fun y =>
  graph d (xorWord d x y) (!(quadratic d x ^^ quadratic d y))

theorem ternary_witness : binary 1 = 0 ∧ ternary 1 = 6 := by decide +kernel

end TransferenceThreshold1Plus1.Walsh
