import RigidityAndVariational.RitzGram

namespace TrackL.Ritz
open Data

def analysisRow (k : Nat) := features.toList.map (fun col => col.getD k 0)
def synthesisRow (i : Nat) := basis.toList.map (fun col => col.getD i 0)
def ones := List.replicate 91 (1 : Int)

def basisCoefficient (i k : Nat) := zval (basisPoly k) i

def inverseOK (i j : Nat) : Bool :=
  let d : Int := if i=j then (basisScale : Int) else 0
  weightedDot ones (synthesisRow i) (feature j) == d &&
  weightedDot ones (analysisRow i) (basisPoly j) == d

private def Good (n) := ∀ i < n, allBelow 91 (inverseOK i) = true
private theorem grow {n} (prev : Good n) (last : allBelow 91 (inverseOK n) = true) : Good (n+1) := by
  intro i hi
  by_cases he : i = n
  · simpa [he] using last
  · exact prev i (by omega)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem basis_inverse_certificate : ∀ i < 91, ∀ j < 91, inverseOK i j = true := by
  have rows : Good 91 := by
    iterate 91 (refine grow ?_ (by decide +kernel))
    intro i hi; omega
  exact fun i hi => of_allBelow (rows i hi)

/-- In the first 25 synthesis columns all mixed coefficients vanish. Swapping
the monomial exponents acts by +1 on the first 13 and by -1 on the next 12. -/
theorem exchange_sectors : ∀ k : Fin 25, ∀ i : Fin 91,
    (0 < (mono i).1 ∧ 0 < (mono i).2 → basisCoefficient i k = 0) ∧
    basisCoefficient (index (mono i).2 (mono i).1) k =
      if k.val < 13 then basisCoefficient i k else -basisCoefficient i k := by
  set_option maxHeartbeats 0 in set_option maxRecDepth 100000 in decide +kernel

end TrackL.Ritz
