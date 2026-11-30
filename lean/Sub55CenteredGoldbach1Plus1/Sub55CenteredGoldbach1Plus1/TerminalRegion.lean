import Sub55CenteredGoldbach1Plus1.Obstruction
namespace Sub55CenteredGoldbach1Plus1.TerminalRegion

/-- At these triples every nonempty proper subset is either one factor or
its complement, so the far Type II window has no eligible mask. -/
theorem no_mask {a b c : Rat} (total : a+b+c=1)
    (ha : a<9/20) (hb : b<9/20) (hc : c<9/20) :
    ∀ m∈[a,b,c,a+b,a+c,b+c], ¬ (9/20<m ∧ m<11/20) := by
  intro m hm
  simp at hm
  rcases hm with h|h|h|h|h|h <;> grind

def price (a b : Nat) : Nat × Nat :=
  let ch := 1000-(a+b)
  let c := ch-2
  let low := if b+1≤a && b+1≤c && ch≤450 then
    1000000000000000/((a+1)*(b+1)*ch) else 0
  let high := if b<a+1 && b<ch && c<450 then
    (1000000000000000+a*b*c-1)/(a*b*c) else 0
  (low,high)

def add (x y : Nat × Nat) := (x.1+y.1,x.2+y.2)
def strip (a : Nat) := (List.range 350).foldl (fun s b => add s (price a (100+b))) (0,0)
def brackets := (List.range 350).foldl (fun s a => add s (strip (100+a))) (0,0)

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem terminal_brackets : brackets = (610079700444,628766315011) := by decide +kernel

end Sub55CenteredGoldbach1Plus1.TerminalRegion
