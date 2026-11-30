import AquilaAdditiveEnergyLiLiu1Plus1.Pencil
import AquilaAdditiveEnergyLiLiu1Plus1.Centered

namespace Aquila.Finite
open Std Lean.Grind Pencil

inductive Target where | first | composite | dyadic | doublePrime
  deriving DecidableEq

def Target.N : Target → Nat
  | .first => 22028 | .composite => 30030 | .dyadic => 32768 | .doublePrime => 33646

def Target.cap : Target → Rat
  | .first => 1/90 | .composite => 1/320 | .dyadic => 1/600 | .doublePrime => 1/150

def Target.densityCap : Target → Rat
  | .composite => 26/5 | _ => 4/3

/-- Untrusted candidate nodes on the right half. The lower pencil retains an
atom only after the divisibility, window and two primality checks below. -/
def Target.candidates : Target → List Nat
  | .first => [14551, 14479, 14437, 14407, 14389, 14347, 14341, 14149, 14011, 13807, 13759, 13711,
      13597, 13567, 13399, 13381, 13339, 13309, 13297, 13291, 13267, 13249, 13099, 12979,
      12919, 12841, 12829, 12637, 12589, 12517, 12409, 12379, 12289, 12241, 12211, 12157,
      12097, 11959, 11887, 11551, 11527, 11497, 11317, 11299, 11257, 11239, 11197, 11161,
      11119, 11071]
  | .composite => [19993, 19991, 19963, 19961, 19937, 19927, 19919, 19891, 19889, 19867, 19861, 19853,
      19819, 19777, 19763, 19759, 19727, 19717, 19709, 19699, 19697, 19687, 19661, 19603,
      19597, 19577, 19571, 19553, 19543, 19531, 19501, 19471, 19463, 19441, 19433, 19429,
      19423, 19417, 19403, 19391, 19379, 19373, 19319, 19301, 19259, 19249, 19231, 19183,
      19163, 19141, 19139, 19121, 19081, 19073, 19051, 19037, 18973, 18959, 18947, 18917,
      18913, 18911, 18899, 18869, 18859, 18787, 18773, 18757, 18743, 18731, 18719, 18713,
      18701, 18679, 18661, 18637, 18593, 18587, 18583, 18541, 18539, 18503, 18481, 18451,
      18443, 18433, 18413, 18397, 18353, 18341, 18329, 18313, 18311, 18287, 18253, 18251,
      18229, 18223, 18217, 18199, 18191, 18143, 18133, 18127, 18121, 18097, 18089, 18077,
      18061, 18059, 18049, 18043, 17989, 17987, 17981, 17959, 17957, 17929, 17923, 17921,
      17911, 17881, 17827, 17791, 17789, 17761, 17749, 17729, 17707, 17683, 17657, 17609,
      17597, 17579, 17573, 17551, 17539, 17519, 17491, 17489, 17483, 17477, 17419, 17417,
      17393, 17389, 17383, 17377, 17359, 17341, 17333, 17327, 17317, 17291, 17239, 17231,
      17209, 17207, 17189, 17137, 17123, 17107, 17077, 17047, 17029, 17027, 17021, 16993,
      16987, 16981, 16937, 16931, 16927, 16921, 16903, 16883, 16879, 16871, 16843, 16811,
      16763, 16703, 16699, 16693, 16691, 16649, 16633, 16631, 16619, 16573, 16567, 16561,
      16553, 16493, 16477, 16453, 16433, 16417, 16411, 16381, 16361, 16349, 16339, 16333,
      16319, 16301, 16273, 16267, 16249, 16231, 16223, 16189, 16127, 16097, 16067, 16063,
      16033, 16001, 15973, 15959, 15923, 15887, 15881, 15877, 15823, 15809, 15787, 15749,
      15737, 15727, 15683, 15661, 15643, 15641, 15629, 15619, 15607, 15583, 15581, 15569,
      15551, 15541, 15527, 15511, 15497, 15493, 15473, 15467, 15439, 15401, 15391, 15377,
      15373, 15361, 15331, 15313, 15307, 15299, 15289, 15277, 15271, 15263, 15259, 15233,
      15217, 15199, 15187, 15161, 15139, 15107, 15101, 15091, 15083, 15073, 15061, 15017]
  | .dyadic => [21649, 21529, 21517, 21481, 21277, 21067, 20947, 20929, 20809, 20731, 20719, 20611,
      20479, 20389, 20359, 20347, 20149, 20071, 20047, 20029, 20011, 19927, 19861, 19801,
      19759, 19609, 19597, 19501, 19477, 19471, 19441, 19429, 19387, 19231, 19141, 19087,
      19081, 19009, 18979, 18757, 18661, 18517, 18427, 18379, 18367, 18307, 18289, 18217,
      18211, 17989, 17971, 17881, 17839, 17737, 17707, 17581, 17569, 17551, 17509, 17497,
      17491, 17449, 17419, 17377, 17341, 17317, 17257, 17209, 17167, 17107, 17041, 17029,
      16981, 16879, 16831, 16699, 16657, 16519]
  | .doublePrime => [22367, 22277, 22247, 22157, 22067, 22013, 21929, 21863, 21839, 21737, 21713, 21503,
      21419, 21407, 21383, 21377, 21323, 21317, 21269, 21149, 21143, 21107, 20903, 20753,
      20747, 20693, 20663, 20639, 20543, 20483, 20333, 20249, 20183, 20177, 20147, 20123,
      19997, 19949, 19937, 19889, 19763, 19739, 19559, 19469, 19403, 19319, 19259, 19157,
      19013, 18947, 18899, 18803, 18749, 18593, 18539, 18413, 18287, 18269, 18233, 18149,
      18119, 18077, 17909, 17837, 17579, 17573, 17519, 17417, 17393, 17327, 17159, 17117,
      17099, 17093, 17027, 16943, 16883]

def logLow (n : Nat) : Rat :=
  let s := 2^n.log2
  let z : Rat := ((n-s : Nat) : Rat) / ((n+s : Nat) : Rat)
  n.log2*(693147/1000000 : Rat) + 2*(z+z^3/3+z^5/5)

def log2LowerSeries : Rat :=
  (((List.range 8).map fun j => (2:Rat)/((2*j+1:Nat)*3^(2*j+1):Nat))).sum

def oddDivs : Target → List Nat
  | .first => [5507] | .composite => [3,5,7,11,13] | .dyadic => [] | .doublePrime => [16823]

def partialDensity (t : Target) : Rat :=
  2 * (((List.range 98).filter fun p => p>2 && trialPrime p).map
    (fun p => 1-1/((p-1:Nat):Rat)^2)).prod *
    ((oddDivs t).map fun p => ((p-1:Nat):Rat)/((p-2:Nat):Rat)).prod

def atomMass (t : Target) (i : Nat) : Rat :=
  let n := t.N
  let p := (4*n-i)/6
  if 6*p+i=4*n ∧ n<2*p ∧ 3*p<2*n ∧ trialPrime p ∧ trialPrime (n-p) then
    logLow p * logLow (n-p) / (n*t.densityCap)
  else 0

theorem atom_genuine (t : Target) (i : Nat) (pos : 0<atomMass t i) :
    ∃ p q, CenteredPair t.N p q ∧ 6*p+i=4*t.N := by
  simp only [atomMass] at pos
  split at pos
  next h =>
    obtain ⟨grid,mid,up,p,q⟩ := h
    refine ⟨_,_,⟨prime_of_trial p,prime_of_trial q,?_⟩,grid⟩
    omega
  next => exact False.elim (by grind)

private def unionGrid : Nat → List Nat → List Nat → List Nat
  | 0, _, _ => []
  | _+1, [], ys => ys
  | _+1, xs, [] => xs
  | k+1, x::xs, y::ys =>
    if x<y then x::unionGrid k xs (y::ys)
    else if y<x then y::unionGrid k (x::xs) ys
    else x::unionGrid k xs ys

def mesh (t : Target) : List Nat :=
  unionGrid (130+t.candidates.length) ((List.range 129).map (fun i => t.N*i/128))
    (t.candidates.map (fun p => 4*t.N-6*p))

def cells (t : Target) : List (Rat × Rat × Rat) :=
  let grid := mesh t
  (grid.zip grid.tail).map fun (i,j) =>
    let h : Rat := ((j-i:Nat):Rat)/(6*t.N:Nat)
    let a := t.cap*(7/44)*(9/10)
    let k := a/h
    let m := h/(6*(1-h^2/(9*a)))
    (k-2*m,-k-m,atomMass t j)

def rows (t : Target) : Rows :=
  let es := cells t
  es.zipWith (fun (d,_,w) (nextD,nextC,_) => (d+nextD+w,nextC))
    (es.tail ++ [(0,0,0)])

def gridOK (t : Target) : Bool :=
  let g := mesh t
  (g.head? == some 0) && (g.getLast? == some t.N) &&
  ((g.zip g.tail).all fun (i,j) => decide (i<j ∧ 128*(j-i)≤t.N+128))

set_option maxRecDepth 200000
set_option maxHeartbeats 0

theorem small_densities : (∀ t, partialDensity t<t.densityCap) ∧
    (693147/1000000:Rat)<log2LowerSeries ∧
    (2^2*5507=22028 ∧ 2*3*5*7*11*13=30030 ∧ 2^15=32768 ∧ 2*16823=33646) ∧
    (Nat.Prime 5507 ∧ Nat.Prime 16823) := by
  refine ⟨?_,by decide +kernel,by decide +kernel,prime_of_trial (by decide +kernel),
          prime_of_trial (by decide +kernel)⟩
  intro t; cases t <;> decide +kernel

theorem grids_valid (t : Target) : gridOK t = true ∧
    ((t.N+128:Nat):Rat)^2 < (6*128*t.N:Nat)^2*(9*t.cap*(7/44)*(9/10)) := by
  cases t <;> decide +kernel

theorem pivots_positive (t : Target) : check (rows t) 0=true := by
  cases t <;> decide +kernel

theorem rational_pencil_psd (t : Target) (x : Nat→Rat) : 0≤form (rows t) x := by
  simpa using check_sound (rows t) 0 (pivots_positive t) x

theorem finite_contraction_ratios {z a : Rat} (t : Target) (top : z≤t.cap)
    (ground : 49/1000<a) :
    z < (match t with | .first => 1/4 | .composite => 1/15
                      | .dyadic => 1/29 | .doublePrime => 3/22)*a := by
  cases t <;> simp only [Target.cap] at top <;> simp <;> grind
end Aquila.Finite
