import SubPolyGamma0PureRH1Plus1.Transfer
import SubPolyGamma0PureRH1Plus1.Numerics

namespace AO5
open Std Lean.Grind TrackQ Dispersion AH1 AH4 AI2 AN5.Residues
attribute [local instance] Semiring.natCast

/-- Every level enters exactly at its singleton step. Iteration gives the low sum. -/
theorem low_successor {R : Type} [Field R] (N : Nat) {B : Nat} (pos : 0 < B)
    (spec : List (InnerPacket R)) (rows : List (MeanPacket R)) :
    centered N spec rows (low (B+1)) = centered N spec rows (low B) +
      centered N spec rows (fun e => if e=B then 1 else 0) := by
  apply centered_add
  intro e
  unfold low
  split <;> split <;> split <;> grind

/-- Scalar certificates are used only on detected dyadic origins. The probe
can be sign-adjusted separately at each origin. -/
theorem unbounded_probe_217 {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
    [IsLinearOrder R] [OrderedRing R] {c B : R} (hc : 0 ≤ c)
    (I : Nat → Nat) (f : Nat → Nat → R)
    (detected : ∀ Y₀ : Nat, ∃ Y ≥ Y₀, ∃ root : R, 0 < root ∧ root^128=(Y:R) ∧
      ∃ w : Nat → R, c*root^281 ≤ probe (I Y) (f Y) w ∧ energy (I Y) w ≤ B*root^128) :
    ∀ Y₀ : Nat, ∃ Y ≥ Y₀, ∃ root : R, 0 < root ∧ root^128=(Y:R) ∧
      c^2*root^434 ≤ B*energy (I Y) (f Y) := by
  intro Y₀
  obtain ⟨Y,hY,root,hp,eqn,w,signal,cap⟩ := detected Y₀
  exact ⟨Y,hY,root,hp,eqn,probe_217 hp hc signal cap⟩

namespace Numerics
open ZeroBoxes

/-- Replay the phase over the entire first-zero interval, in both components. -/
def phase : Rect :=
  let γ : Box := ⟨(Box.frac (first-radius) (10^10)).lo,(Box.frac (first+radius) (10^10)).hi⟩
  let (c,s) := Box.cis (γ.neg.mul Box.log2)
  let amplitude : Box := ⟨(Box.frac 7071 10000).lo,(Box.frac 7072 10000).hi⟩
  (⟨c,s⟩ : Rect).scale amplitude

theorem phase_box :
    let scale : Int := 2^78
    2*7071^2 < 10000^2 ∧ 10000^2 < 2*7072^2 ∧
    -67*scale ≤ 100*phase.re.lo ∧ 100*phase.re.hi ≤ -64*scale ∧
    scale ≤ 4*phase.im.lo ∧ 100*phase.im.hi ≤ 27*scale := by decide +kernel

theorem disc_geometry :
    centers.length=10 ∧ centers.all (fun a => decide (10^10*10 < a-radius ∧
      a+radius < 51*10^10) && centers.all (fun b =>
        decide (a=b ∨ 2*radius < (a-b).natAbs)))=true ∧ centers.Nodup := by decide +kernel

theorem mesh_cover (u : Rat) (lo : 32 ≤ u) (hi : u ≤ 128) :
    (32 ≤ u ∧ u ≤ 35) ∨ (35 ≤ u ∧ u ≤ 38) ∨ (38 ≤ u ∧ u ≤ 44) ∨
    (44 ≤ u ∧ u ≤ 50) ∨ (50 ≤ u ∧ u ≤ 56) ∨ (56 ≤ u ∧ u ≤ 68) ∨
    (68 ≤ u ∧ u ≤ 80) ∨ (80 ≤ u ∧ u ≤ 128) := by grind only

end Numerics
end AO5
