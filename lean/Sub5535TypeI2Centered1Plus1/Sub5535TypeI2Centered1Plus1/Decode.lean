import Sub5535TypeI2Centered1Plus1.Grid

namespace AN3Sieve.Grid

structure Tile where
  path : Nat
  a : Nat
  b : Nat
  width : Nat
  charge : Nat
  count : Nat
  words : Array Nat

def Tile.raw (t : Tile) (i : Nat) : Nat :=
  (t.words[i/32]?.getD 0 >>> (20*(i%32))) % (2^20)

def Tile.token (t : Tile) (i : Nat) : Option Nat :=
  if i<t.count then some (t.raw i) else none

def Tile.steps (t : Tile) (atIndex : Nat) : Option (Steps × Nat) := do
  let len ← t.token atIndex
  guard (atIndex+1+len*2≤t.count)
  return ((List.range len).map (fun j =>
    (t.raw (atIndex+1+2*j), t.raw (atIndex+2+2*j))), atIndex+1+2*len)

def Tile.readPlan (t : Tile) : Nat → Nat → Option (Cover × Nat)
  | 0, _ => none
  | depth+1, i => do
    match ← t.token i with
    | 0 => return (.outside,i+1)
    | 1 => return (.plain,i+1)
    | 2 => return (.direct (← t.token (i+1)),i+2)
    | 3 =>
      let (ss,j) ← t.steps (i+1)
      return (.recover ss,j)
    | 4 =>
      let tag ← t.token (i+1)
      let (ss,j) ← t.steps (i+2)
      let (tail,k) ← t.steps j
      return (.expand tag ss tail [],k)
    | 5 =>
      let (sw,j) ← t.readPlan depth (i+1)
      let (nw,k) ← t.readPlan depth j
      let (se,m) ← t.readPlan depth k
      let (ne,v) ← t.readPlan depth m
      return (.fork sw nw se ne,v)
    | _ => none

def Tile.plan (t : Tile) : Option Cover := do
  guard (t.count≤32*t.words.size)
  let (v,stop) ← t.readPlan (t.width.log2+1) 0
  guard (stop==t.count)
  return v

def Tile.reprice (t : Tile) : Option Nat := do
  cost t.a t.b t.width (← t.plan)

def Tile.good (t : Tile) : Bool := t.reprice == some t.charge

theorem Tile.good_sound {t : Tile} (ok : t.good=true) :
    ∃ plan, t.plan=some plan ∧ cost t.a t.b t.width plan=some t.charge := by
  have h : t.reprice=some t.charge := by simpa [Tile.good] using ok
  unfold Tile.reprice at h
  cases hp : t.plan with
  | none => simp [hp] at h
  | some v => exact ⟨v,rfl,by simpa [hp] using h⟩

/-- Compute the Morton interval and both outer coordinates from a base-four path. -/
def location : Nat → Nat → Nat × Nat × Nat × Nat
  | 0, _ => (0,0,0,0)
  | fuel+1, path =>
    if path==1 then (z,z,rootWidth,0) else
      let (a,b,w,index) := location fuel (path/4)
      let h := w/2
      let r := path%4
      (a+(r/2)*h,b+(r%2)*h,h,index+r*h*h)

def Tile.footprint (t : Tile) (cursor : Nat) : Bool :=
  let (a,b,w,index) := location 16 t.path
  0<w && (a,b,w,index)==(t.a,t.b,t.width,cursor)

def Tile.checkedWords (t : Tile) : Bool :=
  0<t.count && t.words.size==(t.count+31)/32 &&
  (t.words[t.words.size-1]?.getD 0 >>> (20*((t.count-1)%32+1)))==0

def checkTiles : Nat → List Tile → Bool
  | _, [] => true
  | cursor,t::ts => t.footprint cursor && t.checkedWords &&
      checkTiles (cursor+t.width*t.width) ts

def span (xs : List Tile) := (xs.map fun t => t.width*t.width).sum
def charges (xs : List Tile) := (xs.map Tile.charge).sum

def totalTiles : List Tile → Option Nat
  | [] => some 0
  | t::ts => do return (← t.reprice)+(← totalTiles ts)

def totalBlocks : List (List Tile) → Option Nat
  | [] => some 0
  | b::bs => do return (← totalTiles b)+(← totalBlocks bs)

theorem totalTiles_checked {ts : List Tile} (ok : ts.all Tile.good=true) :
    totalTiles ts=some (charges ts) := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    have both := Bool.and_eq_true_iff.mp ok
    have one : t.reprice=some t.charge := by simpa [Tile.good] using both.1
    simp [totalTiles,one,ih both.2,charges]

theorem totalBlocks_checked {bs : List (List Tile)}
    (ok : bs.all (fun b => b.all Tile.good)=true) :
    totalBlocks bs=some (bs.map charges).sum := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    have both := Bool.and_eq_true_iff.mp ok
    simp [totalBlocks,totalTiles_checked both.1,ih both.2]

end AN3Sieve.Grid
