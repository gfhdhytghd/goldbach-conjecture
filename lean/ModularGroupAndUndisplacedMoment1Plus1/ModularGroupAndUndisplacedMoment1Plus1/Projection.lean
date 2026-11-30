prelude
import ModularGroupAndUndisplacedMoment1Plus1.Input.Foundation.OrderedSums

namespace AQ5
open Lean.Grind TrackQ Dispersion Std

-- Integer coordinates with a common frequency factor 3/64.
def frequency (a b : Int) := 5*a+8*b

theorem collision (a b k : Int) :
    frequency (a+8*k) (b-5*k) = frequency a b := by unfold frequency; grind only

theorem transverse (a b c d : Int) (h : frequency a b=frequency c d) (eq : a=c) :
    b=d := by unfold frequency at h; omega

/-- The two packets and their reflections give a real-valued resonance model. -/
theorem example_frequencies : frequency 1 (-1) = frequency 9 (-6) ∧
    frequency (-1) 1 = frequency (-9) 6 ∧ (1:Int) ≠ 9 := by decide

theorem exponent_ledger :
    (4-15/64-3/8 : Rat)=217/64 ∧
    (3/2-15/64-(3/8)*(1-13/16) : Rat)=153/128 ∧
    (3/2-2*(15/64) : Rat)<153/128 ∧ (1+3/8-15/64 : Rat)<153/128 ∧
    (3/2+3/8 : Rat)<1+153/128 ∧ (3-2*(2:Rat))<0 := by decide +kernel

/-- Energy exponents for the three successive singleton remainders.
The double-mean row occurs only above the physical modulus truncation. -/
theorem singleton_prices (r α : Rat) (hr : 0≤r) (hα : 3/16≤α) :
    1+2*(1-r) ≤ 3 ∧
    1+2*(1-r-α/2) ≤ 45/16 ∧
    (5/16≤r → 1+2*(3/2-2*r-α/2) ≤ 41/16) ∧
    (21/64≤r → 1-r≤3/4 ∧ 1-r-α/2≤3/4 ∧ 3/2-2*r-α/2≤3/4) := by
  grind only

-- Numerators of the unforced (i,f) and the forced arithmetic local factors.
def ind (x y u : Rat) := 1-x-y+x*u*(1+y-u)
def flat (x y u : Rat) := (1-x)*(1-u)*(1+u-y)

/-- After constant-probe subtraction the potentially large common term
has a second multiplier factor x and a vanishing level factor y-u. -/
theorem probe_subtraction (x y u : Rat) :
    x*u*((1-y)*(1-x)-ind x y u) = x*x*u*(1-u)*(y-u) := by unfold ind; grind only

theorem forced_errors (x y u : Rat) :
    (1-y)-(1+x)*ind x y u = x*y+x^2-x*u*(1+x)*(1+y-u) ∧
    (1-(1-u)*x-y)-(1-x)*(1+u-y) = 2*u*x-u-x*y := by unfold ind; grind only

/-- Cumulative dyadic counts have one base charge V per shell and a
geometric excess. After integration the excess is bounded independently
of the number of shells, even for an occupied innermost interval. -/
theorem cumulative_budget (n V C : Nat) (count : Nat → Nat)
    (bound : ∀ k < n, count k ≤ V+C*2^k) :
    (List.range n |>.map count).sum + C ≤ n*V+C*2^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h := ih (fun k hk => bound k (by omega))
    have e := bound n (by omega)
    rw [List.range_succ,List.map_append,List.sum_append_nat]
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero,Nat.pow_succ]
    grind only

/-- One finite block has independent target and spectral indices. -/
def blockEnergy {R : Type} [CommRing R] (Y : Nat) (a : Nat → R) :=
  sum (Y-(Y+1)/2+1) fun i => a (2*((Y+1)/2+i))^2

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

theorem energy_split (Y : Nat) (a b : Nat → R) :
    blockEnergy Y (fun N => a N+b N) ≤ 2*(blockEnergy Y a+blockEnergy Y b) := by
  unfold blockEnergy
  rw [← sum_add,← sum_scale]
  apply sum_mono
  intro i _
  have h := OrderedRing.sq_nonneg (a:=a (2*((Y+1)/2+i))-b (2*((Y+1)/2+i)))
  grind only

theorem energy_residual (Y : Nat) (one bad good : Nat → R)
    (signedMatch : ∀ N, one N=bad N+good N) :
    blockEnergy Y one ≤ 2*(blockEnergy Y bad+blockEnergy Y good) ∧
    blockEnergy Y bad ≤ 2*(blockEnergy Y one+blockEnergy Y good) := by
  constructor
  · have e : one = fun N => bad N+good N := funext signedMatch
    rw [e]; exact energy_split ..
  · have h := energy_split Y one (fun n => -good n)
    have e : (fun N => one N + -good N) = bad := funext (fun N => by rw [signedMatch]; grind only)
    rw [e] at h
    have sq : blockEnergy Y (fun N => -good N) = blockEnergy Y good := by
      apply sum_congr; intro i _; grind only
    rwa [sq] at h

end AQ5
