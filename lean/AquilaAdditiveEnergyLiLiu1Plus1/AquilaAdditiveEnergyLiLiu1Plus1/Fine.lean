import AquilaAdditiveEnergyLiLiu1Plus1.FineData
import AquilaAdditiveEnergyLiLiu1Plus1.Finite

namespace Aquila.Fine
open Std Lean.Grind Aquila.Pencil Aquila.Finite

private def radix : Nat := 18446744073709551616

/-- The fine lower stencil records its diagonal and the magnitude of its
nonpositive off-diagonal. The last off-diagonal is zero. -/
def signedChunk : Nat → Nat → Rows
  | 0, _ => []
  | n+1, w =>
    let tail := w / radix
    ((w % radix : Nat), -((tail % radix : Nat) : Rat)) ::
      signedChunk n (tail / radix)

abbrev Sample := Nat × Nat × Nat

/-- The upper pure spline stencil additionally records an integer test vector. -/
def sampleChunk : Nat → Nat → List Sample
  | 0, _ => []
  | n+1, w =>
    let tail := w / radix
    let next := tail / radix
    (w % radix, tail % radix, next % radix) :: sampleChunk n (next / radix)

def signedPacked : Target → List (Nat × Nat)
  | .first => FineData.signed22028 | .composite => FineData.signed30030
  | .dyadic => FineData.signed32768 | .doublePrime => FineData.signed33646

def samplePacked : Target → List (Nat × Nat)
  | .first => FineData.ground22028 | .composite => FineData.ground30030
  | .dyadic => FineData.ground32768 | .doublePrime => FineData.ground33646

def signedRows (t : Target) : Rows := (signedPacked t).flatMap fun c => signedChunk c.1 c.2
def samples (t : Target) : List Sample := (samplePacked t).flatMap fun c => sampleChunk c.1 c.2

def sampleRows (s : List Sample) : Rows := s.map fun (d,b,_) => ((d:Rat), -(b:Rat))

def sampleVector : List Sample → Nat → Rat
  | [], _ => 0
  | (_,_,v)::_, 0 => v
  | _::xs, i+1 => sampleVector xs i

def sampleEnergy : List Sample → Rat
  | [] => 0
  | (d,b,v)::xs =>
    (d:Rat)*(v:Rat)^2 - 2*(b:Rat)*v*(sampleVector xs 0) + sampleEnergy xs

theorem sample_interpretation (s : List Sample) :
    sampleEnergy s = form (sampleRows s) (sampleVector s) := by
  induction s with
  | nil => rfl
  | cons r s ih =>
    obtain ⟨d,b,v⟩ := r
    simp only [sampleEnergy, sampleRows, List.map_cons, form, sampleVector]
    change (d:Rat)*(v:Rat)^2-2*(b:Rat)*v*sampleVector s 0+sampleEnergy s =
      (d:Rat)*(v:Rat)^2+2*(-(b:Rat))*v*sampleVector s 0+form (sampleRows s) (sampleVector s)
    rw [← ih]
    grind

set_option maxRecDepth 250000
set_option maxHeartbeats 0

theorem signed_check (t : Target) : check (signedRows t) 0 = true := by
  cases t <;> decide +kernel

theorem pure_check (t : Target) : sampleEnergy (samples t) < 0 := by
  cases t <;> decide +kernel

theorem fine_signed_psd (t : Target) (x : Nat→Rat) : 0 ≤ form (signedRows t) x := by
  simpa using check_sound (signedRows t) 0 (signed_check t) x

theorem fine_pure_negative (t : Target) : ∃ x : Nat→Rat, form (sampleRows (samples t)) x < 0 := by
  exact ⟨_, (sample_interpretation (samples t)) ▸ pure_check t⟩

/-- Endpoints are integer billionths in units of the singular series.
The third entry is the outward upper ratio in billionths. -/
def cut : Target → Rat × Rat × Rat
  | .first => (5588566,64076038,87217721)
  | .composite => (1140566,62101277,18366225)
  | .dyadic => (980250,61571950,15920399)
  | .doublePrime => (4399778,61413780,71641544)

theorem fine_ratio (t : Target) {top ground : Rat}
    (signedCut : top*1000000000 ≤ (cut t).1) (groundCut : (cut t).2.1 < ground*1000000000) :
    top*1000000000 < (cut t).2.2*ground := by
  cases t <;> simp [cut] at * <;> grind

/-- The two interpretation hypotheses are the full-space lower comparison
and the restricted spline upper comparison for the physical pencil. -/
theorem prime_with_fine_drop (t : Target) {top ground : Rat}
    (lowerComparison : (∀ x, 0≤form (signedRows t) x) → top*1000000000≤(cut t).1)
    (splineComparison : (∃ x, form (sampleRows (samples t)) x<0) → (cut t).2.1<ground*1000000000) :
    (∃ p q, CenteredPair t.N p q) ∧ top*1000000000 < (cut t).2.2*ground := by
  refine ⟨?_,fine_ratio t (lowerComparison (fine_signed_psd t)) (splineComparison (fine_pure_negative t))⟩
  cases t with
  | first => exact ⟨_,_,four_examples.1⟩
  | composite => exact ⟨_,_,four_examples.2.1⟩
  | dyadic => exact ⟨_,_,four_examples.2.2.1⟩
  | doublePrime => exact ⟨_,_,four_examples.2.2.2⟩

end Aquila.Fine
