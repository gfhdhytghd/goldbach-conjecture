import LiLiuSubspaceProjection1Plus1.Quadrature

namespace Window.Quadrature

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem dyadic_grid : upper .dyadic 63 0 = 2425023/40960000 := by decide +kernel
theorem semiprime_grid : upper .semiprime 63 0 = 954297/40960000 := by decide +kernel

theorem hs_32768 : HSSqLt .dyadic (1/16) :=
  ⟨63,0,by rw [dyadic_grid]; decide +kernel⟩

theorem hs_33646 : HSSqLt .semiprime (1/40) :=
  ⟨63,0,by rw [semiprime_grid]; decide +kernel⟩

end Window.Quadrature
