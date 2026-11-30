import Sub38PubSub370RoughChowla1Plus1.Lift

namespace Sub38PubSub370RoughChowla1Plus1.Grid

abbrev Cell := Nat × Nat

def window (publicInput : Bool) (t : Nat) : Nat :=
  if publicInput then min (2000-3*t) ((64000-78*t)/103)
  else min ((57000-64*t)/96) ((64000-78*t)/68)

structure BinSums where
  first : Nat
  midLo : Nat
  midHi : Nat
  last : Nat

def placements : List Cell → List BinSums
  | [] => [⟨0,0,0,0⟩]
  | (lo,hi)::xs => (placements xs).flatMap fun s =>
    [{s with first := s.first+hi}, {s with midLo := s.midLo+lo, midHi := s.midHi+hi},
     {s with last := s.last+hi}]

/-- Bit i is the full closed capacity interval [i,i+1] in thousandths. -/
def mask (l h : Nat) := ((1 <<< (min h 334-l))-1) <<< l

def reaches (t v u : Nat) (small : Bool) (s : BinSums) : Nat :=
  if s.midHi > u then 0 else
  if s.midLo < v && !(small && s.midHi ≤ v) then 0 else
  let b := if s.midLo < v then v else s.midHi
  if s.last+b > t then 0 else mask s.first (t-b-s.last)

def covers (t v u : Nat) (small : Bool) (ls : List BinSums) :=
  ls.foldl (fun acc x => acc ||| reaches t v u small x) 0 == (1 <<< 334)-1

/-- A single choice of middle entries often covers every peripheral capacity,
    by the two-bin prefix-square lemma applied to the other entries. -/
def quick (t v u : Nat) (small : Bool) : List Cell → Nat → Nat → Nat → Nat → Bool
  | [], bl, bh, _, need =>
    let b := if bl < v then v else bh
    decide (bh ≤ u ∧ (v ≤ bl ∨ (small = true ∧ bh ≤ v)) ∧
      need+b ≤ t ∧ 334+b ≤ t)
  | (l,h)::xs, bl, bh, total, need =>
    if bh > u || v+need > t then false else
    quick t v u small xs (bl+l) (bh+h) total need ||
      quick t v u small xs bl bh (total+h) (max need (total+2*h))

def covered (t v u : Nat) (small : Bool) (xs : List Cell) :=
  quick t v u small xs 0 0 0 0 || covers t v u small (placements xs)

/-- Large unfrozen primes are in closed bins four thousandths wide.
    Alternation starts at the first unfrozen index, after the prescribed pins. -/
def branch (t v u : Nat) (upper : Bool) : Nat → List Cell → Nat → Nat → Nat → Bool
  | fuel, xs, highest, spent, index =>
    if covered t v u false xs then true else
    if !(covered t v u true xs) then false else
    let k := if (index % 2 == 1) == upper then 3 else 2
    let lim := min highest ((t-spent+k-1)/k)
    let w := u-v
    if lim ≤ w then true else
    match fuel with
    | 0 => false
    | f+1 => (List.range ((lim-w+3)/4)).all fun i =>
      let lo := w+4*i
      let hi := min (lo+4) lim
      branch t v u upper f (xs++[(lo,hi)]) hi (spent+lo) (index+1)

def support (publicInput upper : Bool) (t q r d : Nat) :=
  let v := 2*t-1000
  let u := window publicInput t
  let pins := if upper then [(q,q+4),(r,r+4)] else [(q,q+4)]
  decide (v < u ∧ 334+v ≤ t) &&
    branch t v u upper (7-pins.length) pins d (if upper then q+r else q) 1

end Sub38PubSub370RoughChowla1Plus1.Grid
