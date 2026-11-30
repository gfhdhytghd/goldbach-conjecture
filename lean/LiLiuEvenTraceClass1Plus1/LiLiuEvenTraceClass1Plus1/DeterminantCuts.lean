import LiLiuEvenTraceClass1Plus1.Fredholm

namespace Window.Even.Cuts
open Quadrature

/-- Affine and geometric majorants for exp, applied after enclosing log D(1).
An HS norm <1/16 gives a geometric tail with ratio at most 1/16. -/
def detAtOne (t : Target) : Rat×Rat :=
  let b := bounds t 192 2
  let square := upper t 63 0 * deltaSqUpper t
  (1-b.traceHi-square/(2*(1-1/16)), 1/(1+b.traceLo))

set_option maxRecDepth 150000
set_option maxHeartbeats 0

theorem det_one_32768 : 1009/1000 < (detAtOne .dyadic).1 ∧
    (detAtOne .dyadic).2 < 1025/1000 := by
  simp only [detAtOne,dyadic_grid]
  decide +kernel

theorem det_one_33646 : 990/1000 < (detAtOne .semiprime).1 ∧
    (detAtOne .semiprime).2 < 999/1000 := by
  simp only [detAtOne,semiprime_grid]
  decide +kernel
end Window.Even.Cuts
