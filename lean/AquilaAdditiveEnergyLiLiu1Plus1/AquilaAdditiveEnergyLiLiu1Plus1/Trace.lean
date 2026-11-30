import AquilaAdditiveEnergyLiLiu1Plus1.Finite
import AquilaAdditiveEnergyLiLiu1Plus1.Matrices

namespace Aquila.Spectrum
open Std Lean.Grind
open Finite

/-- Rational mode majorant from the mixed frequencies, pi in (3.14,22/7).
The argument j counts from one. -/
def hi (j : Nat) : Rat :=
  (44/7)*(277/1000) / ((1/4)*(3*(314/100)*((2*j-1:Nat):Rat))^2+3/4)
def lo (j : Nat) : Rat :=
  (628/100:Rat)*(1/5) / ((5/18)*(3*(22/7)*((2*j-1:Nat):Rat))^2+3/4)

theorem benchmark_modes : 49/1000 < lo 1 ∧ hi 6 < 65/100000 ∧
    0 < lo 5 ∧ hi 1 < 8/100 := by decide +kernel

/-- A telescoping trace bound, valid for arbitrarily many tail modes. -/
theorem one_term (k : Rat) (hk : 0<k) :
    (2/25)/(2*k+1)^2 ≤ (1/50)/k - (1/50)/(k+1) := by
  have h := Rat.mul_pos hk (show 0<k+1 by grind)
  have s : 0<(2*k+1)^2 := by
    have := Rat.mul_pos (show 0<2*k+1 by grind) (show 0<2*k+1 by grind)
    grind only
  have pos := Rat.mul_pos h s
  apply Classical.byContradiction
  intro neg
  have v := Rat.mul_lt_mul_of_pos_right
    (show (1/50)/k - (1/50)/(k+1) < (2/25)/(2*k+1)^2 by grind) pos
  have eq1 : ((1/50)/k - (1/50)/(k+1))*(k*(k+1)*(2*k+1)^2)=(1/50)*(2*k+1)^2 := by grind
  have eq2 : ((2/25)/(2*k+1)^2)*(k*(k+1)*(2*k+1)^2)=(2/25)*k*(k+1) := by grind
  rw [eq1,eq2] at v
  grind only

def tailSum (mode : Nat→Rat) (k : Nat) : Nat→Rat
  | 0 => 0
  | n+1 => tailSum mode k n + mode (k+n+1)

theorem all_partial_tails (mode : Nat→Rat) (k n : Nat) (pos : 0<k)
    (major : ∀ j≥k, mode (j+1) ≤ (2/25)/(2*(j:Rat)+1)^2) :
    tailSum mode k n ≤ (1/50)/(k:Rat) - (1/50)/((k+n:Nat):Rat) := by
  induction n with
  | zero => simp [tailSum]; grind
  | succ n ih =>
    have h := major (k+n) (by omega)
    have kpos : (0:Rat) < ((k+n:Nat):Rat) := by
      have := (Rat.natCast_lt_natCast (a:=0) (b:=k+n)).2 (show 0<k+n by omega)
      exact this
    have v := one_term ((k+n:Nat):Rat) kpos
    have stepEq : ((k+(n+1):Nat):Rat) = ((k+n:Nat):Rat)+1 := by grind
    rw [stepEq]; simp only [tailSum]
    grind only

/-- Physical input bands in billionths, independently enclosed in the Python
Green diagonal and inertia calculations. The interval subtraction is exact. -/
structure HeadTrace where
  trLo : Int
  trHi : Int
  firstFive : List (Int × Int)
  tailLo : Int
  tailHi : Int
  deriving DecidableEq

def traceBox : Target → HeadTrace
  | .first => ⟨79956890, 79986390, [(64076038, 64081352), (7532166, 7532823), (2724112, 2724352), (1391624, 1391747), (842288, 842363)], 3384253, 3420162⟩
  | .composite => ⟨77489442, 77517743, [(62101277, 62106418), (7298510, 7299145), (2639562, 2639793), (1348424, 1348543), (816139, 816212)], 3279331, 3313831⟩
  | .dyadic => ⟨76827922, 76856155, [(61571950, 61577044), (7235877, 7236507), (2616897, 2617127), (1336844, 1336962), (809130, 809202)], 3251080, 3285457⟩
  | .doublePrime => ⟨76630254, 76658460, [(61413780, 61418860), (7217162, 7217790), (2610125, 2610354), (1333384, 1333502), (807036, 807107)], 3242641, 3276973⟩

theorem trace_cuts (t : Target) :
    (traceBox t).trLo-((traceBox t).firstFive.map Prod.snd).sum=(traceBox t).tailLo ∧
    (traceBox t).trHi-((traceBox t).firstFive.map Prod.fst).sum=(traceBox t).tailHi ∧
    3200000 < (traceBox t).tailLo ∧ (traceBox t).tailHi < 3500000 := by
  cases t <;> decide +kernel

theorem trace_transfer (t : Target) (total head tail : Rat)
    (account : total=head+tail) (a : ((traceBox t).trLo:Rat)≤total)
    (b : total≤((traceBox t).trHi:Rat))
    (c : ((((traceBox t).firstFive.map Prod.fst).sum:Int):Rat)≤head)
    (d : head≤((((traceBox t).firstFive.map Prod.snd).sum:Int):Rat)) :
    ((traceBox t).tailLo:Rat)≤tail ∧ tail≤((traceBox t).tailHi:Rat) := by
  have facts := trace_cuts t
  have eq1 := congrArg (fun z : Int => (z:Rat)) facts.1
  have eq2 := congrArg (fun z : Int => (z:Rat)) facts.2.1
  grind
end Aquila.Spectrum
