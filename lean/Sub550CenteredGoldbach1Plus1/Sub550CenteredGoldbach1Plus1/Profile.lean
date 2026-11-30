import Std

namespace AO2.Profile

structure Params where
  time : Nat
  far : Bool
  cgl : Bool
  hStep : Nat
  rStep : Nat
deriving Inhabited

def Params.top (p : Params) := if p.far then 30010 else p.time

/-- Clears every denominator for powers 1..12 and moments 1..8. -/
def scale : Int := 2794176000

structure Rect where
  a : Nat
  b : Nat
  l : Nat
  r : Nat

inductive Proof where
  | vac
  | heights (left right : Proof)
  | levels (left right : Proof)
  | cell (den law : Nat)
deriving Inhabited

def subset : List Nat → Nat → Nat
  | [], _ => 0
  | m::ms, bits => (if bits%2==1 then m else 0)+subset ms (bits/2)

/-- Integer-scaled inverted disjunction. Negative endpoint values are retained. -/
def estimate (p : Params) (method k length h r top : Nat) : Int :=
  let x : Int := k*length
  let u : Int := h
  let v : Int := r
  let κ : Int := if p.far then (if top>30005 then 3265 else h-26740) else 0
  let f := fun (y : Int) (d : Nat) => y*(scale/(d*k:Nat))
  let cap := f v 2
  match method with
  | 0 => 0
  | 1 => min cap (f (v+x-u) 2)
  | 2 => min cap (f (v+2*x-u) 6)
  | 3 => min (f (v-κ) 2) (min (f (5*v+2*x-5*κ) 20) (f (5*v+8*x-5*u) 20))
  | 4 => min cap (min (f (2*v+2*x-u) 8) (f (5*v+8*x-5*u) 20))
  | j =>
    if j≥13 then
      let n := j-12
      let branch := min (f (3*x) 10) (min (f (v-κ) 2) (min (f (2*v+2*x-u-κ) 8)
        (min (f (((n+1:Nat):Int)*v+(n:Int)*(2*x-u)-κ) (6*n))
             (f (((4*n+3:Nat):Int)*v+((4*n:Nat):Int)*x-2*u-((4*n+1:Nat):Int)*κ) (24*n)))))
      if 5*top<6*k*length then branch else min branch (f (5*v+8*x-5*u) 20)
    else
      let n := j-4
      min cap (min (f (v+(2*n:Nat)*x-u) (8*n)) (f (v+(n:Int)*(2*x-u)) (4*n)))

/-- Only rules corresponding to the permitted estimate family can enter the sum. -/
def legal (p : Params) (method k m b : Nat) : Bool :=
  0<k && k≤(if p.far then 8 else 12) && method≤15 &&
    (method != 4 || (p.cgl && 2*b<3*k*m))

def unpack : Nat → Nat → List Nat
  | 0, _ => []
  | n+1, w => if w==0 then [] else (w%65536)::unpack n (w/65536)

def votes (xs : List Nat) (i : Nat) := xs.countP (fun code => ((code/256) >>> i)%2==1)

def corner (p : Params) (lengths tags : List Nat) (den h r top : Nat) : Bool :=
  let v := (tags.map fun tag =>
    estimate p (tag%16) (tag%256/16+1) (subset lengths (tag/256)) h r top).sum
  let surplus := v+(den:Int)*(((h:Int)-p.time)*(scale/2)-(r:Int)*scale)
  if r==0 then 0≤surplus else 0<surplus

def cellOK (p : Params) (lengths : List Nat) (q : Rect) (den law : Nat) : Bool :=
  let tags := unpack 8 law
  (den==1 || den==2) && 0<law && law<65536^8 &&
    tags.all (fun tag => 0<tag/256 && tag/256<2^lengths.length &&
      legal p (tag%16) (tag%256/16+1) (subset lengths (tag/256)) q.b) &&
    (List.range lengths.length).all (fun i => votes tags i==den) &&
    corner p lengths tags den q.a q.l q.b && corner p lengths tags den q.a q.r q.b &&
    corner p lengths tags den q.b q.l q.b && corner p lengths tags den q.b q.r q.b

def rect (p : Params) (a b l r : Nat) : Rect :=
  let hi := min p.top (p.time+b*p.hStep)
  ⟨min p.top (p.time+a*p.hStep),hi,l*p.rStep,min hi (r*p.rStep)⟩

def replay (p : Params) (lengths : List Nat) (a b l r : Nat) : Proof → Bool
  | .vac => let q := rect p a b l r; q.r<q.l
  | .cell d w => cellOK p lengths (rect p a b l r) d w
  | .heights x y =>
    let m := (a+b)/2
    a<m && m<b && replay p lengths a m l r x && replay p lengths m b l r y
  | .levels x y =>
    let m := (l+r)/2
    l<m && m<r && replay p lengths a b l m x && replay p lengths a b m r y

def check (p : Params) (lengths : List Nat) (proof : Proof) : Bool :=
  26740≤p.time && p.time≤p.top && 0<p.hStep && 0<p.rStep &&
  3≤lengths.countP (0<·) && lengths.length≤7 &&
  replay p lengths 0 ((p.top-p.time+p.hStep-1)/p.hStep) 0 ((p.top+p.rStep-1)/p.rStep) proof

structure Entry (p : Params) where
  lengths : List Nat
  proof : Proof
  checked : check p lengths proof=true

inductive Index (p : Params) where
  | miss
  | leaf (entry : Entry p)
  | split (axis pivot : Nat) (left right : Index p)

/-- Every successful lookup terminates at a proof-bearing lower tuple. -/
def accepts {p : Params} (xs : List Nat) : Index p → Bool
  | .miss => false
  | .leaf e => (xs.length==e.lengths.length) && (e.lengths.zip xs).all (fun (a,b) => a≤b)
  | .split i v l r => if xs[i]?.getD 0 < v then accepts xs l else accepts xs r

theorem accepts_sound {p : Params} {xs : List Nat} (t : Index p) (h : accepts xs t=true) :
    ∃ e : Entry p, xs.length=e.lengths.length ∧
      (e.lengths.zip xs).all (fun (a,b) => a≤b)=true ∧ check p e.lengths e.proof=true := by
  induction t with
  | miss => contradiction
  | leaf e =>
    simp only [accepts,Bool.and_eq_true,beq_iff_eq] at h
    exact ⟨e,h.1,h.2,e.checked⟩
  | split i v l r ih jh => simp only [accepts] at h; split at h <;> first | exact ih h | exact jh h

/-- A single active limb is affine. Interpolation needs both endpoints. -/
theorem affine_segment {a b u v l r x : Rat} (left : l≤x) (right : x≤r)
    (low : a*l+b≤u*l+v) (high : a*r+b≤u*r+v) : a*x+b≤u*x+v := by
  by_cases s : 0≤a-u
  · have := Rat.mul_le_mul_of_nonneg_left right s
    grind
  · have := Rat.mul_le_mul_of_nonneg_left left (show 0≤u-a by grind)
    grind

/-- A positive margin at positive cardinalities suffices even for a band starting at zero. -/
theorem strict_from_zero {a b r x : Rat} (pos : 0<x) (within : x≤r)
    (atZero : 0≤b) (atRight : 0<a*r+b) : 0<a*x+b := by
  by_cases neg : a≤0
  · have := Rat.mul_le_mul_of_nonneg_left within (show 0≤ -a by grind)
    grind
  · have := Rat.mul_pos (show 0<a by grind) pos
    grind

theorem denominators_exact : ∀ k : Fin 12, ∀ j : Fin 8,
    ([2,6,8,20,8*(j.val+1),4*(j.val+1)] : List Nat).all
      (fun d => 2794176000%(d*(k.val+1))==0)=true := by decide +kernel

end AO2.Profile
