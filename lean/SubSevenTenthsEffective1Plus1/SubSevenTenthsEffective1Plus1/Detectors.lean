import SubSevenTenthsEffective1Plus1.Intervals

namespace SubSevenTenthsEffective1Plus1.Detectors

/-- Fixed-point outward arithmetic. An endpoint is an integer in units of 10^-15. -/
abbrev unit : Int := 1000000000000000
structure I where
  lo : Int
  hi : Int
  ok : Bool := true
  deriving Repr

def ceilDiv (a b : Int) := -((-a)/b)
def rat (a b : Int) : I := ⟨a*unit/b,ceilDiv (a*unit) b,decide (0<b)⟩
def int (n : Int) : I := ⟨n*unit,n*unit,true⟩
def milli (n : Nat) := rat n 1000
def add (a b : I) : I := ⟨a.lo+b.lo,a.hi+b.hi,a.ok && b.ok⟩
def sub (a b : I) : I := ⟨a.lo-b.hi,a.hi-b.lo,a.ok && b.ok⟩
def mul (a b : I) : I :=
  let p := a.lo*b.lo
  let q := a.lo*b.hi
  let r := a.hi*b.lo
  let s := a.hi*b.hi
  ⟨min (min p q) (min r s)/unit,ceilDiv (max (max p q) (max r s)) unit,a.ok && b.ok⟩
def scale (a : I) (n : Nat) : I := ⟨a.lo*n,a.hi*n,a.ok⟩
def divideBy (a : I) (n : Nat) : I := ⟨a.lo/n,ceilDiv a.hi n,a.ok && decide (0<n)⟩
def inv (a : I) : I := ⟨unit*unit/a.hi,ceilDiv (unit*unit) a.lo,a.ok && decide (0<a.lo)⟩
def div (a b : I) := mul a (inv b)
def upperRoot (a : I) (root : Nat) : I :=
  let n : Int := root
  ⟨n,n,a.ok && decide (0≤a.lo ∧ a.hi*unit ≤ n*n)⟩

/-- Alternating degrees 13 and 14 on [0,1], followed by four squarings. -/
def decay (x : I) : I :=
  let y := divideBy (sub (int 0) x) 16
  let (term,s) := (List.range 13).foldl (fun (p : I × I) j =>
    let t := divideBy (mul p.1 y) (j+1)
    (t,add p.2 t)) (int 1,int 1)
  let b := add s (divideBy (mul term y) 14)
  let u : I := ⟨s.lo,b.hi,s.ok && b.ok && decide (0≤x.lo ∧ x.hi≤16*unit ∧ 0≤s.lo)⟩
  (List.range 4).foldl (fun v _ => mul v v) u

/-- Degree 24 integrated Taylor sum. The 25th absolute term is multiplied by 72. -/
def transform (z : I) : I :=
  let y := scale (sub (int 0) z) 2
  let (next,s) := (List.range 25).foldl (fun (p : I × I) j =>
    let m := rat 64 ((j+1)*(j+3)*(j+4)*(j+6) : Nat)
    (divideBy (mul p.1 y) (j+1),add p.2 (mul p.1 m))) (int 1,int 0)
  let r := 72*max (-next.lo) next.hi
  ⟨s.lo-r,s.hi+r,s.ok && next.ok && decide (-2*unit≤z.lo ∧ z.hi≤2*unit)⟩

abbrev M := rat 13 4
abbrev phi := rat 1 3
abbrev tau := rat 1 1000000

structure Params where
  x : Nat
  y : Nat
  z : Nat
  root : Nat

def coefficient (a l : I) (p : Params) (group : Bool) : I × I := Id.run do
  let x := milli p.x
  let y := milli p.y
  let z := milli p.z
  let k := scale (add (add (add (scale phi (if group then 1 else 2)) (scale x 3)) y) z) 2
  let weight (v : I) :=
    let d := add l a
    let u := decay (scale (mul d v) 2)
    let w := decay (mul l v)
    add (add (div (mul phi (sub (int 1) u)) (scale d 2))
      (div (sub (int 1) w) (mul l d))) (div (sub u w) (mul d (add d a)))
  let c := div (mul (add (int 1) tau) (add (rat 1 2) (div (add phi x) y))) (mul x z)
  let co := upperRoot (mul (mul (weight (add (add phi x) y)) (weight z)) (mul c c)) p.root
  return (k,{co with ok := co.ok && decide (0<x.lo ∧ 0<y.lo ∧ 0<z.lo ∧ 0<l.lo ∧ l.hi≤(milli 4400).hi ∧ k.hi≤M.lo)})

inductive Kind where
  | count (b x : Nat)
  | integer (b x : Nat)
  | exp (b : Nat) (p : Params)
  | slots (b n : Nat)
def Kind.cut : Kind → Nat
  | .count b _ | .integer b _ | .exp b _ | .slots b _ => b

structure Term where
  detector : Kind
  units : Nat

structure Spec where
  physical : Nat
  base : Nat
  first : Nat
  group : Bool
  threshold : Nat
  slots : Nat

/-- Prepared normalized prices. Count prices are affine in G before their right-hand jump. -/
inductive Price where
  | count (b x base : Nat) (slope offset : I)
  | flat (b : Nat) (v : I)
  | exp (b : Nat) (k coef : I)

def priceAt : Price → Nat → I
  | .flat b v,t => if t<b && t<4400 then v else {int 0 with ok := v.ok}
  | .exp b k coef,t => mul coef (decay (mul k (milli (max t b))))
  | .count b x a slope offset,t =>
    if t<b && t<4400 then add offset (mul slope (transform (rat ((t : Int)-a) x)))
    else {int 0 with ok := slope.ok && offset.ok}

def basePrice (s : Spec) (term : Kind) : Price := Id.run do
  match term with
  | .exp b p =>
    let (k,co) := coefficient (milli s.physical) (milli b) p s.group
    return .exp b k (inv co)
  | .slots b n =>
    let v := rat 1 n
    return .flat b {v with ok := v.ok && decide (0<n ∧ b=s.threshold ∧ n=s.slots)}
  | _ =>
    let (b,x,isInt) := match term with
      | .count b x => (b,x,false)
      | .integer b x => (b,x,true)
      | _ => (0,0,false)
    let X := milli x
    let norm := transform (rat (-(s.base : Int)) x)
    let p := div (transform (rat ((b : Int)-s.base) x)) norm
    let z := div (divideBy (scale X 16) 90) norm
    let D := sub p z
    let w := if s.group then int 0 else z
    let disc := sub (sub (mul D D) w) tau
    let margin := sub D tau
    let legal := (isInt || decide (7*4000≤9*13*x)) && decide (0<x ∧ 4*s.base≤5*x ∧ D.lo>tau.hi ∧
      w.hi<(mul margin margin).lo ∧ 0<disc.lo)
    let denom := sub (int 1) w
    if isInt then
      let n := div denom disc
      let v := rat 1 (n.hi/unit)
      return .flat b {v with ok := v.ok && n.ok && legal}
    let slope := div (scale D 2) (mul norm denom)
    let offset := div (sub disc (mul (scale D 2) p)) denom
    return .count b x s.base {slope with ok := slope.ok && legal} offset

def prepare (s : Spec) (term : Term) : Price := Id.run do
  let p := basePrice s term.detector
  let amount := rat (10001*term.units) 1000000000000
  let fee := match p with
    | .exp .. => int 1
    | _ => if s.first=0 then int 1 else sub (int 1) (priceAt p s.first)
  let gain := div amount {fee with lo := fee.hi, ok := fee.ok && decide (0<fee.lo)}
  match p with
  | .exp b k co => return .exp b k (mul co gain)
  | .flat b v => return .flat b (mul v gain)
  | .count b x a slope offset => return .count b x a (mul slope gain) (mul offset gain)

/-- A single-vector witness covers the mass. A paired witness covers the squared mass. -/
structure Profile where
  spec : Spec
  terms : List Term

def Profile.budget (p : Profile) : Rat :=
  (10001 * (p.terms.map Term.units).sum : Nat)/ (1000000000000 : Rat)

def prepareList (p : Profile) := p.terms.map (prepare p.spec)
def atKnot (ps : List Price) (t : Nat) := (ps.map (fun p => priceAt p t)).foldl add (int 0)

def verify (p : Profile) (second : Option Profile) : Bool :=
  let a := p.spec.physical
  let all := p.terms ++ (second.map Profile.terms).getD []
  let knots := ([a,4400] ++ (all.map (fun i => min 4400 i.detector.cut)).filter (fun b => a<b)).eraseDups
  let left := prepareList p
  let right := second.map prepareList
  all.all (fun i => decide (0<i.units ∧ i.detector.cut≤4500)) &&
    decide (a<4400 ∧ p.spec.base≤a) && knots.all (fun b =>
      let t := decay (mul M (milli b))
      let val := atKnot left b
      match right with
      | none => t.ok && val.ok && decide (0<t.lo ∧ t.hi≤val.lo)
      | some rs =>
        let other := atKnot rs b
        t.ok && val.ok && other.ok && decide (0<t.lo ∧ 0<val.lo ∧ 0<other.lo ∧ t.hi*t.hi≤val.lo*other.lo))

end SubSevenTenthsEffective1Plus1.Detectors
