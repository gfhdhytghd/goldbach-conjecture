import KuznetsovKloosterman1Plus1.Foundation.CyclotomicPhase
import KuznetsovKloosterman1Plus1.Foundation.Physical
import KuznetsovKloosterman1Plus1.Foundation.Paired

namespace Dispersion
open Std Lean.Grind TrackQ TrackQ.Dirichlet
attribute [local instance] Semiring.natCast Ring.intCast

/-- A second, exact completion of the physical geometric side. It pairs the
prime endpoint with the Fourier index. No restriction on either endpoint. -/
theorem contract_kloosterman {A : Type} [CommRing A] {q : Nat} (E : AdditivePhase q A) (n T : Int) :
    sum q (fun s => kloosterman E (-n) (-s) * kloosterman E s T) =
    (q:A) * ((ramInt q (T-n) : Int) : A) := by
  rw [← kluyver_integer E]
  unfold ramanujan
  calc
    _ = sum q (fun s => sum q fun x => if x.Coprime q then
        E.e (-n*x) * (E.e (-(s:Int)*inverse q x) * kloosterman E s T) else 0) := by
      apply sum_congr
      intro s _
      conv => lhs; arg 1; unfold kloosterman
      rw [← sum_scale_right]
      apply sum_congr
      intro x _
      split
      next => rw [E.add]; grind
      next => grind
    _ = _ := sum_swap _ _ _
    _ = _ := by
      rw [← sum_scale]
      apply sum_congr
      intro x _
      by_cases hx : x.Coprime q
      · simp only [ite_eq_left hx, sum_scale]
        have u : UnitAt q (x:Int) := hx
        have hx' : Cong q (inverse q x * x) 1 := by rw [Int.mul_comm]; exact inverse_spec u
        have v := unitAt_of_inverse hx'
        rw [← kloosterman_completion E _ _ v]
        have hh := (inverse_unique v hx').symm
        rw [E.periodic ((show Cong q T T from rfl).mul hh)]
        have hp : E.e ((x:Int)*(T-n)) = E.e (-n*x)*E.e (T*x) := by
          rw [← E.add]; congr 1; grind
        rw [hp]; grind
      · simp only [ite_eq_right hx,sum_zero,Semiring.mul_zero]

/-- Integer projection of a sum of genuine Kloosterman products in a faithful
cyclotomic ring. Division is exact; its denominator is q times phi(q). -/
noncomputable def klCoefficient (q : Nat) (n T : Int) : Int :=
  if hq : 0 < q then
    let E := Cyclotomic.phase q hq
    (sum q (fun s => kloosterman E (-n) (-s) * kloosterman E s T)).val 0 /
      ((q:Int)*ramInt q 0)
  else 0

theorem klCoefficient_eq {q : Nat} (hq : 0 < q) (n T : Int) :
    klCoefficient q n T = ramInt q (T-n) := by
  unfold klCoefficient
  simp only [dite_eq_left hq]
  rw [contract_kloosterman]
  have he : ((q : Cyclotomic.Integers q) * ((ramInt q (T-n) : Int) : Cyclotomic.Integers q)) =
      (((q:Int)*ramInt q (T-n) : Int) : Cyclotomic.Integers q) := by
    rw [Ring.intCast_mul, Ring.intCast_natCast]
  rw [he, Cyclotomic.integer_trace]
  have hpos : 0 < ramInt q 0 := (phi_eq_ramInt hq) ▸ phi_pos hq
  have hd : (q:Int)*ramInt q 0 ≠ 0 := by
    exact Int.ne_of_gt (Int.mul_pos (by omega) hpos)
  have ha : (q:Int)*ramInt q (T-n)*ramInt q 0 = ramInt q (T-n)*((q:Int)*ramInt q 0) := by grind
  rw [ha, Int.mul_ediv_cancel _ hd]

private theorem ram_abs_shift {q : Nat} (hq : 0 < q) (a b N : Nat) :
    ramInt q (shiftSize a b N) = ramInt q ((N:Int)-a-b) := by
  apply divisor_congr hq
  intro d t _ _ _
  have ha : (shiftSize a b N : Int) = (N:Int)-a-b ∨
      (shiftSize a b N : Int) = -((N:Int)-a-b) := by dsimp [shiftSize]; omega
  rcases ha with h | h <;> simp [h]

variable {R : Type} [Field R] [LE R]

def kernelWeight (D : DeltaProfile R) (N q k : Nat) : R :=
  (normal D N)⁻¹ * sum (N+1) (fun v => if 0 < q ∧ q ∣ v then slice D k v else 0)

omit [LE R] in
theorem delta_as_kloosterman (D : DeltaProfile R) (a b N q : Nat) :
    deltaAt D N q (shiftSize a b N) =
    ((klCoefficient q b ((N:Int)-a) : Int) : R) * kernelWeight D N q (shiftSize a b N) := by
  unfold kernelWeight deltaAt
  by_cases hq : 0 < q
  · rw [klCoefficient_eq hq, ← ram_abs_shift hq]
    rw [show ∀ z y x : R, z*(y*x) = y*(z*x) from fun _ _ _ => by grind]
    apply congrArg ((normal D N)⁻¹ * ·)
    rw [← sum_scale]
    apply sum_congr
    intro v _
    split <;> grind
  · simp [hq, klCoefficient, Semiring.zero_mul, Semiring.mul_zero, Ring.intCast_zero]

/-- The actual q,s-Kloosterman contraction with its moving kernel and Vaughan coefficients. -/
noncomputable def klTypeII (D : DeltaProfile R) (l : PrimeLog R) (w : Nat → R) (U V N q : Nat) : R :=
  sum (N+1) fun a => sum (N+1) fun b =>
    (typeII l U V a * vonMangoldt l.L b * w a * w b) *
    (((klCoefficient q b ((N:Int)-a) : Int) : R) * kernelWeight D N q (shiftSize a b N))

theorem physical_klTypeII (D : DeltaProfile R) (l : PrimeLog R) (w : Nat → R) (U V N q : Nat) :
    physical D l w (typeII l U V) N q = klTypeII D l w U V N q := by
  apply sum_congr
  intro a _
  apply sum_congr
  intro b _
  rw [delta_as_kloosterman]

theorem centered_kloosterman (D : DeltaProfile R) (l : PrimeLog R) (w pole : Nat → R)
    (U V N : Nat) (tag : Nat → Nat) (j : Nat) :
    centeredII D l w pole U V N tag j = block N tag j (fun q => klTypeII D l w U V N q - pole q) := by
  apply block_congr
  intro q _
  rw [physical_klTypeII]

end Dispersion
