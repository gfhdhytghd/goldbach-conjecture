import BilinearParityBreak1Plus1.Simplex
import BilinearParityBreak1Plus1.FactorLP

/-! Exact arithmetic of the two finite-rank cycle weights. The Dirichlet
integrals, the pushforward of labelled permutations and the analytic comparison
theorem that use these numbers are described in THEOREMS.md. -/
namespace BilinearParityBreak1Plus1.CycleBounds

/-- Probability that all j boxes are occupied after n uniform draws. -/
def occupancy (n j : Nat) : Rat :=
  sumOn (List.range (j+1)) (fun i =>
    (-1 : Rat)^i * chooseRat j i * ((j-i : Nat) : Rat)^n) / (j : Rat)^n

/-- Dirichlet cap probability by inclusion–exclusion. -/
def cap (n : Nat) (c : Rat) : Rat :=
  sumOn (List.range (n+1)) fun i =>
    let side := 1 - i*c
    if 0 < side then (-1 : Rat)^i * chooseRat n i * side^(n-1) else 0

def slope (n : Nat) : Rat := (n-1 : Nat) * chooseRat n (n/2)

private def faceLoss (n : Nat) : Rat := 3*n*(n-1 : Nat) + 2*slope n

def evenCharge (h j : Nat) : Rat := (2^(j-3) - 1 : Rat) * occupancy h j

def auxCap (h : Nat) : Rat :=
  ((List.range (h+1)).filter (fun j => 4 ≤ j && j % 2 == 0)).foldl
    (fun bound j => max bound (evenCharge h j)) 0

/-- These are the exact finite inequalities used in the cycle construction,
including the loss of smoothing all faces with a positive rough cutoff. -/
def Certificate (δ : Rat) (k h e : Nat) : Prop :=
  let B := occupancy k 3
  let A := auxCap h
  let w : Rat := 1 / 2^e
  let margin := (cap k δ - slope k*w)/B + (3/4)*(cap h (δ/2) - slope h*w)/A - 1
  let loss := faceLoss k/B + (3/4)*faceLoss h/A
  let η := min (δ/8) (margin/(2*loss))
  0 < B ∧ 0 < A ∧ (∀ j ∈ List.range (h+1), 4 ≤ j → j % 2 = 0 → evenCharge h j ≤ A) ∧
    0 < η ∧ η < δ ∧ 0 < margin - η*loss

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

theorem all_levels :
    ∀ s ∈ ([(1/2,3,8,11), (4/7,9,12,17), (3/5,11,12,19), (2/3,19,16,29),
      (3/4,36,21,49), (4/5,56,28,73), (9/10,224,55,257)] : List (Rat × Nat × Nat × Nat)),
      Certificate (1-s.1) s.2.1 s.2.2.1 s.2.2.2 := by
  unfold Certificate
  decide +kernel

/-! A small independent certificate for the all-placements triple bound.
The exponential estimates use a degree-24 Taylor sum and a geometric majorant
starting with term 25. The integration argument is in §5.3 of THEOREMS.md. -/
namespace Triple

private def term (s : Rat) : Nat → Rat
  | 0 => 1
  | j+1 => s * term s j / ((j+1 : Nat) : Rat)

def expLower (s : Rat) : Rat := sumOn (List.range 25) (term s)
def expUpper (s : Rat) : Rat := expLower s + term s 25 / (1-s/26)

theorem log_certificates :
    1 < (77/2000) * expLower (327/100) ∧ 1 < (17/1000) * expLower (102/25) ∧
    1 < (23/500) * expLower (77/25) ∧ (3/1000) * expUpper (29/5) < 1 ∧
    1 < (43/1000) * expLower (63/20) := by decide +kernel

def massFloor : Rat := (2/3) * sumOn (List.range 100) (fun j => 1/((2*j+1 : Nat) : Rat)^2)
def width : Rat := 43/2000
def farEnd : Rat := 47/100
def midEnd : Rat := 477/1000

def pairCorrection (a : Rat) : Rat := 2*width^2 / (1-2*a-width)

def farLoss : Rat := width*((327/100)+(102/25))/(2*farEnd*(1-farEnd))
def midLoss : Rat :=
  ((1-2*midEnd)*(1+77/25) - (1-2*(midEnd+width))*(1+29/5)) /
    (2*midEnd*(1-midEnd)) - pairCorrection farEnd
def nearLoss : Rat :=
  width*(1+63/20)/((1/2-width)*(1/2+width)) - pairCorrection midEnd

theorem uniform_margin : 1/2 < massFloor - max farLoss (max midLoss nearLoss) := by
  decide +kernel

end Triple
end BilinearParityBreak1Plus1.CycleBounds
