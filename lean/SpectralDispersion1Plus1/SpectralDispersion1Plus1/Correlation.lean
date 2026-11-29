import SpectralDispersion1Plus1.Dispersion

namespace Dispersion
open Lean.Grind TrackQ
attribute [local instance] Semiring.natCast

variable {R : Type} [CommRing R] {q : Nat}

/-- The finite Fourier coefficients need no division by h*k. Non-units can hit
a frequency more than once or miss it altogether. -/
def residueAmplitude (E : AdditivePhase q R) (sign : Int) (i : KlIndex) (N : Int) (t : Nat) : R :=
  sum q fun x => if x.Coprime q ∧ t = rep q (i.h*i.k*invRep q x) then
    E.e (sign*(i.s*x+N*i.h*invRep q x)) else 0

def synth (E : AdditivePhase q R) (sign : Int) (a : Nat → R) (m : Int) :=
  sum q fun t => a t * E.e (-sign*m*t)

theorem synth_kloosterman (E : AdditivePhase q R) (sign : Int) (i : KlIndex) (N m : Int) :
    synth E sign (residueAmplitude E sign i N) m =
      kloosterman E (sign*i.s) (sign*i.h*(N-m*i.k)) := by
  unfold synth residueAmplitude kloosterman
  simp only [← sum_scale_right]
  rw [sum_swap]
  apply sum_congr
  intro x _
  by_cases hx : x.Coprime q
  · rw [ite_eq_left hx]
    let f := fun t : Nat => E.e (sign*(i.s*x+N*i.h*invRep q x))*E.e (-sign*m*t)
    let r := rep q (i.h*i.k*invRep q x)
    apply Eq.trans _ ((sum_pick (rep_lt E.positive (i.h*i.k*invRep q x)) f).trans ?_)
    · apply sum_congr
      intro t _
      by_cases h : t = r
      · rw [ite_eq_left ⟨hx,h⟩,ite_eq_left h]
      · rw [ite_eq_right (fun hv => h hv.2),ite_eq_right h]; grind
    · dsimp only [f]
      rw [← E.add]
      have hr := (show Cong q (-sign*m) (-sign*m) from rfl).mul
        (rep_cong E.positive (i.h*i.k*invRep q x))
      apply E.periodic
      apply Eq.trans ((show Cong q (sign*(i.s*x+N*i.h*invRep q x)) _ from rfl).add hr)
      have hpoly (v : Int) : sign*(i.s*x+N*i.h*v) + -sign*m*(i.h*i.k*v) =
          sign*i.s*x + (sign*i.h*(N-m*i.k))*v := by grind
      rw [hpoly]
      exact (show Cong q (sign*i.s*x) (sign*i.s*x) from rfl).add
        ((show Cong q (sign*i.h*(N-m*i.k)) _ from rfl).mul (invRep_agrees E.positive hx))
  · rw [ite_eq_right hx]
    apply Eq.trans _ (sum_zero q)
    apply sum_congr
    intro t _
    rw [ite_eq_right (fun hv => hx hv.1)]; grind

/-- Exact cyclic shifted correlation. b is the conjugate amplitude in complex applications. -/
theorem shifted_correlation (E : AdditivePhase q R) (a b : Nat → R) (ell : Int) :
    sum q (fun m => synth E 1 a m * synth E (-1) b m * E.e (ell*m)) =
    (q:R) * sum q (fun t => a t*b (rep q (t-ell))) := by
  let core := fun (t v m : Nat) => (a t*b v)*E.e (m*(ell+v-t))
  calc
    _ = sum q (fun m => sum q fun t => sum q fun v => core t v m) := by
      apply sum_congr
      intro m _
      unfold synth
      rw [← sum_scale_right, ← sum_scale_right]
      apply sum_congr
      intro t _
      rw [← sum_scale, ← sum_scale_right]
      apply sum_congr
      intro v _
      have hphase : E.e ((m:Int)*(ell+v-t)) =
          E.e (-(1:Int)*m*t)*E.e (-(-1:Int)*m*v)*E.e (ell*m) := by
        rw [← E.add, ← E.add]; congr 1; grind
      dsimp [core]; rw [hphase]; grind
    _ = sum q (fun t => sum q fun v => sum q fun m => core t v m) := by
      rw [sum_swap]
      exact sum_congr fun _ _ => sum_swap .. 
    _ = _ := by
      rw [← sum_scale]
      apply sum_congr
      intro t _
      let r := rep q ((t:Int)-ell)
      apply Eq.trans _ ((sum_pick (rep_lt E.positive _) (fun v => (q:R)*(a t*b v))).trans rfl)
      apply sum_congr
      intro v hv
      dsimp only [core]
      rw [sum_scale,E.full]
      have iff' : (q:Int) ∣ ell+v-t ↔ v = r := by
        have hr := rep_cong E.positive ((t:Int)-ell)
        rw [show ell+v-t = (v:Int)-(t-ell) by grind, ← cong_iff]
        constructor
        · intro h
          exact (cong_small hv (rep_lt E.positive _)).mp (h.trans hr.symm)
        · intro h
          subst v
          exact hr
      by_cases h : v = r
      · rw [ite_eq_left (iff'.mpr h),ite_eq_left h]; grind
      · rw [ite_eq_right (fun hh => h (iff'.mp hh)),ite_eq_right h]; grind

def jointAmplitude (E : AdditivePhase q R) (sign : Int) (n : Nat) (I : Nat → KlIndex)
    (c : Nat → R) (N : Int) (t : Nat) :=
  sum n fun j => c j * residueAmplitude E sign (I j) N t

noncomputable def klPacket (E : AdditivePhase q R) (sign : Int) (n : Nat) (I : Nat → KlIndex)
    (c : Nat → R) (N m : Int) :=
  sum n fun j => c j * kloosterman E (sign*(I j).s) (sign*(I j).h*(N-m*(I j).k))

theorem synth_packet (E : AdditivePhase q R) (sign : Int) (n : Nat) (I : Nat → KlIndex)
    (c : Nat → R) (N m : Int) :
    synth E sign (jointAmplitude E sign n I c N) m = klPacket E sign n I c N m := by
  unfold synth jointAmplitude klPacket
  simp only [← sum_scale_right]
  rw [sum_swap]
  apply sum_congr
  intro j _
  rw [← synth_kloosterman E sign (I j), synth, ← sum_scale]
  exact sum_congr fun _ _ => Semiring.mul_assoc ..

theorem packet_shifted_correlation (E : AdditivePhase q R) (n : Nat) (I : Nat → KlIndex)
    (c conjugateC : Nat → R) (N ell : Int) :
    sum q (fun m => klPacket E 1 n I c N m * klPacket E (-1) n I conjugateC N m * E.e (ell*m)) =
    (q:R)*sum q (fun t => jointAmplitude E 1 n I c N t *
      jointAmplitude E (-1) n I conjugateC N (rep q (t-ell))) := by
  simp only [← synth_packet, shifted_correlation]

end Dispersion
