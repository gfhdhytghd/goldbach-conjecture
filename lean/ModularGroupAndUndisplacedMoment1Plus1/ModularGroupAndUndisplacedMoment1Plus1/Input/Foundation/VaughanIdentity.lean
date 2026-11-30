prelude
import ModularGroupAndUndisplacedMoment1Plus1.Input.Foundation.Arithmetic

namespace TrackQ
open Lean.Grind Dirichlet
variable {R : Type} [CommRing R]

def low (U : Nat) (f : Nat → R) (n : Nat) := if n ≤ U then f n else 0
def high (U : Nat) (f : Nat → R) (n : Nat) := if U < n then f n else 0

theorem cutoff_vanish (f : Nat → R) {n V} (h : V < n) : low V f n = 0 := by
  simp [low, Nat.not_le_of_lt h]

private theorem split_cut (U) (f : Nat → R) :
    (fun n => low U f n + high U f n) = f := by
  funext n
  by_cases h : n ≤ U <;> simp [low, high, *] <;> grind

private theorem invert_right (μ f : Nat → R)
    (hμ : ∀ j, 0 < j → conv μ (fun _ => 1) j = unitSeq j) {n} (hn : 0 < n) :
    conv μ (conv f (fun _ => 1)) n = f n := by
  rw [conv_left_comm _ f _ hn, conv_comm _ _ hn, ← unit_conv f hn]
  apply conv_congr hn
  intro d e hd _ _
  rw [hμ d hd]

/-- Exact four-term decomposition, including cutoffs equal to zero. -/
theorem vaughan_of_convolutions (μ Λ L : Nat → R)
    (hμ : ∀ j, 0 < j → conv μ (fun _ => 1) j = unitSeq j)
    (hL : ∀ j, 0 < j → conv (fun _ => 1) Λ j = L j)
    (U V n : Nat) (hn : 0 < n) :
    Λ n = low V Λ n + conv (low U μ) L n -
      conv (conv (low U μ) (low V Λ)) (fun _ => 1) n +
      conv (high U μ) (conv (high V Λ) (fun _ => 1)) n := by
  let one := fun _ : Nat => (1 : R)
  change Λ n = _
  have hlo : conv (conv (low U μ) (low V Λ)) one n =
      conv (low U μ) (conv one (low V Λ)) n := by
    rw [conv_assoc _ _ _ hn]
    apply conv_congr hn
    intro d e _ he _
    rw [conv_comm _ one he]
  have hlog : conv (low U μ) L n =
      conv (low U μ) (conv one (low V Λ)) n +
      conv (low U μ) (conv (high V Λ) one) n := by
    rw [← conv_add]
    apply conv_congr hn
    intro d e _ he _
    rw [conv_comm (high V Λ) one he, ← conv_add, split_cut, ← hL e he]
  have hhi : conv (low U μ) (conv (high V Λ) one) n +
      conv (high U μ) (conv (high V Λ) one) n = high V Λ n := by
    rw [conv_comm (low U μ) _ hn, conv_comm (high U μ) _ hn, ← conv_add, split_cut,
      conv_comm _ μ hn, invert_right _ _ hμ hn]
  have hs := congrFun (split_cut V Λ) n
  change Λ n = low V Λ n + conv (low U μ) L n -
    conv (conv (low U μ) (low V Λ)) one n + conv (high U μ) (conv (high V Λ) one) n
  rw [hlo, hlog]
  grind

/-- M3 for the actual Möbius function and the prime-power von Mangoldt coefficients. -/
theorem vaughan_identity (l : AdditiveLog R) (U V n : Nat) (hn : 0 < n) :
    let Λ := vonMangoldt l.L
    Λ n = low V Λ n + conv (low U muR) l.L n -
      conv (conv (low U muR) (low V Λ)) (fun _ => 1) n +
      conv (high U muR) (conv (high V Λ) (fun _ => 1)) n :=
  vaughan_of_convolutions muR (vonMangoldt l.L) l.L (fun _ => moebius_mul_one_cast)
    (fun _ => vonMangoldt_mul_one l) U V n hn

theorem vaughan_above_cutoff (l : AdditiveLog R) (U V n : Nat) (h : V < n) :
    let Λ := vonMangoldt l.L
    Λ n = conv (low U muR) l.L n - conv (conv (low U muR) (low V Λ)) (fun _ => 1) n +
      conv (high U muR) (conv (high V Λ) (fun _ => 1)) n := by
  simpa only [cutoff_vanish _ h, AddCommMonoid.zero_add] using vaughan_identity l U V n (by omega)

end TrackQ
