import ThreeBinSub372RoughChowla1Plus1.ThreeSlots

namespace ThreeBinSub372RoughChowla1Plus1.AP3

abbrev Cell := Nat × Nat
structure LoadsBox where
  a : Nat
  A : Nat
  b : Nat
  B : Nat
  c : Nat
  C : Nat

def placements : List Cell → List LoadsBox
  | [] => [⟨0,0,0,0,0,0⟩]
  | (l,h)::xs => (placements xs).flatMap fun s =>
    [{s with a:=s.a+l,A:=s.A+h}, {s with b:=s.b+l,B:=s.B+h}, {s with c:=s.c+l,C:=s.C+h}]

def unitMask (l r : Nat) := ((1 <<< (r-l))-1) <<< l

theorem unitMask_iff (l r i : Nat) :
    (unitMask l r).testBit i = true ↔ l ≤ i ∧ i < r := by
  rw [unitMask,Nat.testBit_shiftLeft,show (1:Nat) <<< (r-l) = 2^(r-l) by simp [Nat.shiftLeft_eq],Nat.testBit_two_pow_sub_one]
  simp only [Bool.and_eq_true,decide_eq_true_eq]
  omega

def uBound (t : Nat) := min (2000-3*t) ((57000-64*t)/96)

inductive Mode where | middle | growMiddle | last | growLast | first
  deriving DecidableEq

/-- Check the extreme loads and both endpoints before accepting an interval.
    This second test only needs linear inequalities, even in the deficit case. -/
def safe (t v u l h : Nat) (s : LoadsBox) : Mode → Bool
  | .middle => s.A≤l && h+s.B+s.C≤t && v≤s.b && s.B≤u
  | .growMiddle => s.A≤l && h+v+s.C≤t && s.B≤v
  | .last => s.A≤l && h+s.C+max s.B v≤t && t≤l+s.c+u
  | .growLast => s.A≤l && h+s.C+u≤t && s.B≤u
  | .first =>
    let d := h-s.a
    let B := max s.B (v+2*d)
    s.A≤l && s.A+B+s.C≤t && 96*B+64*t+32*d≤57000 && B+3*t+2*d≤2000

def mark (t v u : Nat) (s : LoadsBox) (mode : Mode) (l h : Nat) :=
  if l<h && safe t v u l h s mode then unitMask l h else 0

def firstTop (t v : Nat) (s : LoadsBox) : Nat :=
  let d := min ((57000-64*t-96*s.B)/32) (min ((2000-3*t-s.B)/2)
    (min ((153000-256*t)/224) (min ((3000-5*t)/4) ((t-s.A-s.C-v)/2))))
  s.a+d

def reaches (t v u : Nat) (small : Bool) (s : LoadsBox) : Nat :=
  mark t v u s .middle s.A (t-s.B-s.C) |||
  (if small then mark t v u s .growMiddle s.A (t-v-s.C) else 0) |||
  mark t v u s .last (max s.A (t-u-s.c)) (t-s.C-max s.B v) |||
  (if small then mark t v u s .growLast s.A (t-s.C-u) else 0) |||
  mark t v u s .first s.A (firstTop t v s)

/-- Assign the prefix by the ternary digits of the witness. -/
def placed : List Cell → Nat → LoadsBox
  | [], _ => ⟨0,0,0,0,0,0⟩
  | (l,h)::xs, code =>
    let s := placed xs (code/3)
    match code%3 with
    | 0 => {s with a:=s.a+l,A:=s.A+h}
    | 1 => {s with b:=s.b+l,B:=s.B+h}
    | _ => {s with c:=s.c+l,C:=s.C+h}

def chosenCover (t v u : Nat) (small : Bool) (xs : List Cell) (count codes : Nat) :=
  (List.range count).foldl (fun m j =>
    m ||| reaches t v u small (placed xs ((codes >>> (10*j))%1024))) 0

def cover (t v u : Nat) (small : Bool) (xs : List Cell) :=
  (placements xs).foldl (fun m s => m ||| reaches t v u small s) 0

def hits (m : Nat) := m &&& unitMask 0 334 == unitMask 0 334

theorem mask_covers_interval {bits i l r : Nat}
    (cover : bits &&& unitMask l r = unitMask l r) (hl : l ≤ i) (hr : i < r) :
    bits.testBit i = true := by
  have m := (unitMask_iff l r i).2 ⟨hl,hr⟩
  have h := congrArg (fun n : Nat => n.testBit i) cover
  simpa [Nat.testBit_and,m] using h

theorem fold_or_member {α : Type} {xs : List α} {f : α → Nat} {i acc : Nat}
    (hit : ((xs.foldl (fun a x => a ||| f x) acc).testBit i) = true) :
    acc.testBit i = true ∨ ∃ x ∈ xs, (f x).testBit i = true := by
  induction xs generalizing acc with
  | nil => exact Or.inl hit
  | cons x xs ih =>
    rcases ih hit with h|⟨y,hy,ok⟩
    · simp only [Nat.testBit_or,Bool.or_eq_true] at h
      rcases h with h|h
      · exact .inl h
      · exact .inr ⟨x,List.mem_cons_self,h⟩
    · exact .inr ⟨y,List.mem_cons_of_mem x hy,ok⟩

def branch (t v u : Nat) (upper : Bool) : Nat → List Cell → Nat → Nat → Nat → Bool
  | fuel, xs, largest, spent, j =>
    if hits (cover t v u false xs) then true else
    if !(hits (cover t v u true xs)) then false else
    let f := if (j%2==1)==upper then 3 else 2
    let top := min largest ((t-spent+f-1)/f)
    let w := u-v
    if top ≤ w then true else
    match fuel with
    | 0 => false
    | m+1 => (List.range ((top-w+3)/4)).all fun i =>
      let l := w+4*i
      let h := min top (l+4)
      branch t v u upper m (xs++[(l,h)]) h (spent+l) (j+1)

def support (t : Nat) (xs : List Cell) (d : Nat) (upper : Bool) :=
  let v := 2*t-1000
  let u := uBound t
  decide (560 ≤ t ∧ t ≤ 597 ∧ v ≤ u) &&
    branch t v u upper 4 xs d (xs.map Prod.fst).sum 1

/-- A preorder proof stream carries only the selected prefix assignments.
    The numbers and endpoints of all required children are computed afresh. -/
def replay (t v u : Nat) (upper : Bool) :
    Nat → List Cell → Nat → Nat → Nat → Nat → Option Nat
  | fuel,xs,largest,spent,j,stream => do
    let small := stream%2==1
    let count := (stream/2)%64
    let codes := stream >>> 7
    if !hits (chosenCover t v u small xs count codes) then none else
    let rest := codes >>> (10*count)
    if !small then some rest else
    let f := if (j%2==1)==upper then 3 else 2
    let top := min largest ((t-spent+f-1)/f)
    let w := u-v
    if top≤w then some rest else
    match fuel with
    | 0 => none
    | m+1 => (List.range ((top-w+3)/4)).foldlM (fun acc i =>
        let l := w+4*i
        let h := min top (l+4)
        replay t v u upper m (xs++[(l,h)]) h (spent+l) (j+1) acc) rest

def certified (t : Nat) (xs : List Cell) (d : Nat) (upper : Bool) (stream : Nat) :=
  let v := 2*t-1000
  let u := uBound t
  decide (560≤t ∧ t≤597 ∧ v≤u) &&
      (replay t v u upper 4 xs d (xs.map Prod.fst).sum 1 stream == some 1)

/-- Grid induction step. Endpoints are closed and the last cell can be shorter. -/
theorem large_child {w top p : Nat} (lo : w ≤ p) (hi : p < top) :
    let i := (p-w)/4
    i < (top-w+3)/4 ∧ w+4*i ≤ p ∧ p+1 ≤ min top (w+4*i+4) := by
  dsimp; omega

end ThreeBinSub372RoughChowla1Plus1.AP3
