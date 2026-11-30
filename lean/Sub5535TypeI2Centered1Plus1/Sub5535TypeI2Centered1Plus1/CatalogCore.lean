import Sub5535TypeI2Centered1Plus1.Parameters

namespace AN3Data

/-- Sorted fixed-width entries. Each large numeral stores 32 independent slots. -/
structure Table where
  size : Nat
  pages : Array Nat

def Table.entry (t : Table) (i : Nat) : Nat :=
  (t.pages[i/32]?.getD 0 >>> (64*(i%32))) % (2^64)

def Table.find (t : Table) (target divisor : Nat) : Nat → Nat → Nat → Option Nat
  | 0, _, _ => none
  | n+1, l, h =>
    if l≥h then none else
      let m := (l+h)/2
      let v := t.entry m
      let k := v/divisor
      if k<target then t.find target divisor n (m+1) h
      else if target<k then t.find target divisor n l m
      else some v

def key (xs : List Nat) := xs.foldl (fun k x => 1024*k+x) 1

def Table.exact (t : Table) (k : Nat) : Bool :=
  (t.find k 1 (t.size.log2+2) 0 t.size).isSome

def Table.threshold (t : Table) (xs : List Nat) : Bool :=
  if xs.isEmpty || !(xs.all (·<1024)) then false else
    let k := key xs.dropLast
    match t.find k 2048 (t.size.log2+2) 0 t.size with
    | some v => v%2048≤xs.getLast!
    | none => false

def knots3 (a b c : Nat) : List Nat :=
  let x := min a b
  let y := max a b
  [min x c, max x (min y c), max y c]

end AN3Data
