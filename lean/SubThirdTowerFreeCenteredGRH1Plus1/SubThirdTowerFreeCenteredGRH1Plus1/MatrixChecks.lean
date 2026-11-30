import SubThirdTowerFreeCenteredGRH1Plus1.Inertia

namespace SubThird.MatrixChecks
open Bench Inertia Pencil
inductive Test | groundHigh | upperLow | upperLowFull | lowerLow | tailLow | headCut | tailCut
def data : Target → Test → List (Nat × Nat)
  | .n22028, .groundHigh => Data.groundHigh22028
  | .n22028, .upperLow => Data.upperLow22028
  | .n22028, .upperLowFull => Data.upperLowFull22028
  | .n22028, .lowerLow => Data.lowerLow22028
  | .n22028, .tailLow => Data.tailLow22028
  | .n22028, .headCut => Data.headCut22028
  | .n22028, .tailCut => Data.tailCut22028
  | .n30030, .groundHigh => Data.groundHigh30030
  | .n30030, .upperLow => Data.upperLow30030
  | .n30030, .upperLowFull => Data.upperLowFull30030
  | .n30030, .lowerLow => Data.lowerLow30030
  | .n30030, .tailLow => Data.tailLow30030
  | .n30030, .headCut => Data.headCut30030
  | .n30030, .tailCut => Data.tailCut30030
  | .n32768, .groundHigh => Data.groundHigh32768
  | .n32768, .upperLow => Data.upperLow32768
  | .n32768, .upperLowFull => Data.upperLowFull32768
  | .n32768, .lowerLow => Data.lowerLow32768
  | .n32768, .tailLow => Data.tailLow32768
  | .n32768, .headCut => Data.headCut32768
  | .n32768, .tailCut => Data.tailCut32768
  | .n33646, .groundHigh => Data.groundHigh33646
  | .n33646, .upperLow => Data.upperLow33646
  | .n33646, .upperLowFull => Data.upperLowFull33646
  | .n33646, .lowerLow => Data.lowerLow33646
  | .n33646, .tailLow => Data.tailLow33646
  | .n33646, .headCut => Data.headCut33646
  | .n33646, .tailCut => Data.tailCut33646
  | .n65536, .groundHigh => Data.groundHigh65536
  | .n65536, .upperLow => Data.upperLow65536
  | .n65536, .upperLowFull => Data.upperLowFull65536
  | .n65536, .lowerLow => Data.lowerLow65536
  | .n65536, .tailLow => Data.tailLow65536
  | .n65536, .headCut => Data.headCut65536
  | .n65536, .tailCut => Data.tailCut65536
  | .n100000, .groundHigh => Data.groundHigh100000
  | .n100000, .upperLow => Data.upperLow100000
  | .n100000, .upperLowFull => Data.upperLowFull100000
  | .n100000, .lowerLow => Data.lowerLow100000
  | .n100000, .tailLow => Data.tailLow100000
  | .n100000, .headCut => Data.headCut100000
  | .n100000, .tailCut => Data.tailCut100000
  | .n131072, .groundHigh => Data.groundHigh131072
  | .n131072, .upperLow => Data.upperLow131072
  | .n131072, .upperLowFull => Data.upperLowFull131072
  | .n131072, .lowerLow => Data.lowerLow131072
  | .n131072, .tailLow => Data.tailLow131072
  | .n131072, .headCut => Data.headCut131072
  | .n131072, .tailCut => Data.tailCut131072
  | .n210000, .groundHigh => Data.groundHigh210000
  | .n210000, .upperLow => Data.upperLow210000
  | .n210000, .upperLowFull => Data.upperLowFull210000
  | .n210000, .lowerLow => Data.lowerLow210000
  | .n210000, .tailLow => Data.tailLow210000
  | .n210000, .headCut => Data.headCut210000
  | .n210000, .tailCut => Data.tailCut210000
  | .n262144, .groundHigh => Data.groundHigh262144
  | .n262144, .upperLow => Data.upperLow262144
  | .n262144, .upperLowFull => Data.upperLowFull262144
  | .n262144, .lowerLow => Data.lowerLow262144
  | .n262144, .tailLow => Data.tailLow262144
  | .n262144, .headCut => Data.headCut262144
  | .n262144, .tailCut => Data.tailCut262144

def chunk : Nat → Nat → IRows
  | 0, _ => []
  | n+1, w =>
    let b := 2^64
    ((w%b : Nat), -(((w/b)%b : Nat):Int)) :: chunk n (w/(b*b))

def ints (t : Target) (j : Test) := (data t j).flatMap fun (n,w) => chunk n w

def index (t : Target) : Test → Nat
  | .groundHigh => 0
  | .upperLow | .upperLowFull | .lowerLow => 1
  | .tailLow | .headCut | .tailCut => headRank t

set_option maxRecDepth 20000
set_option maxHeartbeats 0

private theorem verify22028 (j : Test) : count (ints .n22028 j) 0 1 0=some (index .n22028 j) ∧
    ((ints .n22028 j).getLast?.map Prod.snd)=some 0 := by cases j <;> decide +kernel
private theorem verify30030 (j : Test) : count (ints .n30030 j) 0 1 0=some (index .n30030 j) ∧
    ((ints .n30030 j).getLast?.map Prod.snd)=some 0 := by cases j <;> decide +kernel
private theorem verify32768 (j : Test) : count (ints .n32768 j) 0 1 0=some (index .n32768 j) ∧
    ((ints .n32768 j).getLast?.map Prod.snd)=some 0 := by cases j <;> decide +kernel
private theorem verify33646 (j : Test) : count (ints .n33646 j) 0 1 0=some (index .n33646 j) ∧
    ((ints .n33646 j).getLast?.map Prod.snd)=some 0 := by cases j <;> decide +kernel
private theorem verify65536 (j : Test) : count (ints .n65536 j) 0 1 0=some (index .n65536 j) ∧
    ((ints .n65536 j).getLast?.map Prod.snd)=some 0 := by cases j <;> decide +kernel
private theorem verify100000 (j : Test) : count (ints .n100000 j) 0 1 0=some (index .n100000 j) ∧
    ((ints .n100000 j).getLast?.map Prod.snd)=some 0 := by cases j <;> decide +kernel
private theorem verify131072 (j : Test) : count (ints .n131072 j) 0 1 0=some (index .n131072 j) ∧
    ((ints .n131072 j).getLast?.map Prod.snd)=some 0 := by cases j <;> decide +kernel
private theorem verify210000 (j : Test) : count (ints .n210000 j) 0 1 0=some (index .n210000 j) ∧
    ((ints .n210000 j).getLast?.map Prod.snd)=some 0 := by cases j <;> decide +kernel
private theorem verify262144 (j : Test) : count (ints .n262144 j) 0 1 0=some (index .n262144 j) ∧
    ((ints .n262144 j).getLast?.map Prod.snd)=some 0 := by cases j <;> decide +kernel

theorem verified (t : Target) (j : Test) : count (ints t j) 0 1 0=some (index t j) ∧
    ((ints t j).getLast?.map Prod.snd)=some 0 := by
  cases t
  · exact verify22028 j
  · exact verify30030 j
  · exact verify32768 j
  · exact verify33646 j
  · exact verify65536 j
  · exact verify100000 j
  · exact verify131072 j
  · exact verify210000 j
  · exact verify262144 j

theorem signed_diagonalization (t : Target) (j : Test) :
    ∃ ps, negCount ps=index t j ∧
      ∃ f g : (Nat→Rat) → (Nat→Rat), linear f ∧ linear g ∧ (∀ x, g (f x)=x) ∧ (∀ y, f (g y)=y) ∧
      ∀ x, form (asRows (ints t j)) x=diagonal ps (f x) := by
  obtain ⟨hc,ht⟩ := verified t j
  obtain ⟨ps,hp,hn⟩ := continuants (by decide) hc
  have zero : ((0:Int):Rat)^2*((0:Int):Rat)/((1:Int):Rat)=0 := by decide +kernel
  rw [zero] at hp
  have last : ∀ r ∈ (asRows (ints t j)).getLast?, r.2=0 := by
    simp only [asRows,List.getLast?_map]
    cases h : (ints t j).getLast? with
    | none => simp
    | some r =>
      rw [h] at ht
      have h0 : r.2=0 := by simpa using ht
      simp [h0]
  obtain ⟨f,g,lf,a,b,h⟩ := congruence hp (fun _ => rfl) last
  exact ⟨ps,hn,f,g,lf,inverse_linear lf a b,a,b,fun x => by have hh := h x; grind only⟩

end SubThird.MatrixChecks
