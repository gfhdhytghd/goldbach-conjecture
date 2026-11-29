import RigidityAndVariational.RitzGram

namespace TrackL.Ritz
open Data

def lower : Rat := 785386182008103349201439 / 566683977944357425643520
def upper : Rat := 1570772364016206698402879 / 1133367955888714851287040

def pivot (i : Nat) : Rat := if i < 25 then pivots.getD i 0 else inner * beta i
def subdiag (i : Nat) : Rat := below.getD i 0

/-- Previous bidiagonal contribution to the i-th diagonal entry. -/
def previous (i : Nat) : Rat := match i with
  | 0 => 0
  | j+1 => pivot j * subdiag j ^ 2

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem diagonal_certificate : ∀ i : Fin 91, 0 < beta i ∧ 0 < pivot i ∧
    inner*beta i - alpha i = pivot i + previous i := by decide +kernel

theorem off_diagonal_certificate : ∀ i : Fin 90, pivot i * subdiag i = -gamma i := by
  decide +kernel

theorem sector_boundary : gamma 12 = 0 ∧ subdiag 12 = 0 := by decide +kernel

theorem strict_margin : 0 < inner ∧ inner < upper := by decide +kernel

/-- The witness consists of 91 integer monomial coefficients in total-degree order. -/
def testVector := zval test

private def testCoordZ (k : Nat) : Int :=
  sum 91 fun i => (feature i).getD k 0 * test.getD i 0

private theorem cast_int_sum (n) (f : Nat → Int) :
    ((sum n f : Int) : Rat) = sum n (fun i => (f i : Rat)) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sum,Rat.intCast_add,ih]

theorem test_coordinates (k) : (testCoordZ k : Rat) = coords testVector k := by
  simp only [testCoordZ,cast_int_sum,Rat.intCast_mul]
  rfl

def testMassZ := sum 91 fun k => massDiag.getD k 0 * testCoordZ k ^ 2
def testEnergyZ := (sum 91 fun k => energyDiag.getD k 0 * testCoordZ k ^ 2) +
  2*(sum 90 fun k => energyOff.getD k 0 * testCoordZ k * testCoordZ (k+1))

theorem test_integer_certificate : 0 < testMassZ ∧
    785386182008103349201439 * testMassZ ≤ 566683977944357425643520 * testEnergyZ := by
  decide +kernel

theorem test_forms :
    (scale : Rat)*form 91 massEntry testVector = (testMassZ : Rat) ∧
    (scale : Rat)*form 91 energyEntry testVector = (testEnergyZ : Rat) := by
  rw [mass_gram,energy_gram]
  simp only [testMassZ,testEnergyZ,cast_int_sum,Rat.intCast_add,
    Rat.intCast_mul,Rat.intCast_pow,test_coordinates]
  exact ⟨rfl,rfl⟩

end TrackL.Ritz
