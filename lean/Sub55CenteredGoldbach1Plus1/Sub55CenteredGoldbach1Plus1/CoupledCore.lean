import Sub55CenteredGoldbach1Plus1.FastProfiles

namespace Sub55CenteredGoldbach1Plus1.Coupled
open Levels

structure Dual where
  multiplicity : Nat
  masks : List Nat

def incidence (i : Nat) (masks : List Nat) :=
  (masks.filter (fun m => m.testBit i)).length

def balancedCover (n : Nat) (d : Dual) : Bool :=
  0 < d.multiplicity &&
  (List.range n).all (fun i => incidence i d.masks == d.multiplicity)

def selectNat (xs : List Nat) (m : Nat) : Nat :=
  match xs with
  | [] => 0
  | x::ys => (if m.testBit 0 then x else 0) + selectNat ys (m/2)

def selectRat (xs : List Rat) (m : Nat) : Rat :=
  match xs with
  | [] => 0
  | x::ys => (if m.testBit 0 then x else 0) + selectRat ys (m/2)

def blobs (knots : List Nat) (d : Dual) : List Nat :=
  d.masks.map fun m => three (240*selectNat knots m)

def fare (vs : List Nat) (j : Nat) := (vs.map (fun v => digit v j)).sum

structure Run where
  stop : Nat
  dual : Dual

/-- A run ends just before stop. Adjacent runs cover every cardinality band. -/
def audit (knots : List Nat) : Nat → List Run → Bool
  | start, [] => start == bands
  | start, h::rest =>
    let vs := blobs knots h.dual
    start<h.stop && h.stop≤bands && balancedCover knots.length h.dual &&
    (List.range (h.stop-start)).all (fun i => h.dual.multiplicity*den < fare vs (start+i)) &&
    audit knots h.stop rest

structure Checked where
  knots : List Nat
  runs : List Run
  checked : audit knots 0 runs = true

/-- The key chooses a candidate. The caller also compares the full tuple. -/
def key (knots : List Nat) := knots.foldl (fun acc m => 257*acc+m) 1

end Sub55CenteredGoldbach1Plus1.Coupled
