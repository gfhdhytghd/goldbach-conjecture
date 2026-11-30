import Init

namespace Sub143PublishedShortGoldbach1Plus1.Cert

structure Vec where
  x : Nat
  y : Nat
  z : Nat := 0
  t : Nat := 0
deriving BEq, Repr

def Vec.dot (p q : Vec) := p.x*q.x + p.y*q.y + p.z*q.z + p.t*q.t
def Vec.sum (p : Vec) := p.x+p.y+p.z+p.t
def tri (x y : Nat) : Vec := ⟨x,y,4096-x-y,0⟩
def four (x y z : Nat) : Vec := ⟨x,y,z,4096-x-y-z⟩
def segment (x X : Nat) : List Vec := [⟨x,4096-x,0,0⟩,⟨X,4096-X,0,0⟩]
structure Box where
  x : Nat
  X : Nat
  y : Nat
  Y : Nat
  z : Nat
  Z : Nat
deriving Repr

def Box.corners (b : Box) := [four b.x b.y b.z, four b.x b.y b.Z,
  four b.x b.Y b.z, four b.x b.Y b.Z, four b.X b.y b.z, four b.X b.y b.Z,
  four b.X b.Y b.z, four b.X b.Y b.Z]

structure Term where
  weight : Nat
  method : Nat
  powers : Vec
structure Band where
  stop : Nat
  den : Nat
  terms : List Term

/-- Returns 314160*(H+tau). All nine scalar estimates can use natural arithmetic. -/
def height (m l r tau : Nat) : Nat :=
  let K := 314160
  let diag := K*(r+tau)
  match m with
  | 0 => K*tau
  | 1 => min diag (K*(r+l))
  | 2 => min diag (104720*(r+2*l+2*tau))
  | 3 => min diag (min (157080*r+62832*l+K*tau) (157080*(r+tau)+251328*l))
  | m =>
    let h := m-2
    min diag (min ((K/(3*h-1))*(h*r+2*h*l+(2*h-1)*tau))
                  ((K/(4*h))*(r+(4*h-1)*tau+2*h*l)))

def endpoint (b : Band) (p : Vec) (tick : Nat) : Bool :=
  let tau := 22*4096
  let r := 88*tick
  let val := b.terms.foldl (fun a t => a+t.weight*height t.method (23*t.powers.dot p) r tau) 0
  let target := 314160*(r*b.den + tau*(b.terms.map Term.weight).sum)
  if tick==0 then decide (target≤val) else decide (target<val)

def bandOK (dim : Nat) (ps : List Vec) (lo : Nat) (b : Band) : Bool :=
  let coord (f : Vec → Nat) := (b.terms.map fun t => t.weight*f t.powers).sum
  lo < b.stop && b.stop ≤ 1024 && b.den > 0 &&
    b.terms.all (fun t => t.weight>0 && t.method≤8 && (lo>0 || t.method≤2)) &&
    coord Vec.x == b.den && coord Vec.y == b.den &&
    coord Vec.z == (if dim≥3 then b.den else 0) &&
    coord Vec.t == (if dim==4 then b.den else 0) &&
    ps.all (fun p => endpoint b p lo && endpoint b p b.stop)

def bands (dim : Nat) (ps : List Vec) (lo : Nat) : List Band → Bool
  | [] => lo==1024
  | b::bs => bandOK dim ps lo b && bands dim ps b.stop bs

def chartOK (dim : Nat) (ps : List Vec) (bs : List Band) : Bool :=
  !ps.isEmpty && ps.all (fun p => p.sum==4096 && p.x>0 && p.y>0 &&
    (dim<3 || p.z>0) && (dim<4 || p.t>0)) && bands dim ps 0 bs

abbrev Point := Nat × Nat

def project (perm : Nat) (p : Vec) : Point :=
  match perm with
  | 0 => (p.x,p.y)
  | 1 => (p.x,p.z)
  | 2 => (p.y,p.x)
  | 3 => (p.y,p.z)
  | 4 => (p.z,p.x)
  | _ => (p.z,p.y)

def points (perm : Nat) (shape : List Vec) : List Point :=
  let ps := shape.map (project perm)
  if perm==1 || perm==2 || perm==5 then ps.reverse else ps

def edges (ps : List Point) := ps.zip (ps.drop 1 ++ ps.take 1)
def side (a b p : Point) : Int :=
  ((b.1:Int)-a.1)*((p.2:Int)-a.2)-((b.2:Int)-a.2)*((p.1:Int)-a.1)

def convex (ps : List Vec) : Bool :=
  let vs := points 0 ps
  vs.length≥3 && (edges vs).all fun (a,b) =>
    vs.all (fun p => decide (0≤side a b p)) && vs.any (fun p => decide (0<side a b p))

structure Obstruction where
  vertex : Nat
  tick : Nat
  den : Nat
  level : Vec

def ceilDiv (a b : Nat) := (a+b-1)/b

/-- The count exponent is (287497/300000)*tick/1024. A dual feasible
level with total r rules out every strict fractional-cover certificate. -/
def obstructs (ps : List Vec) (o : Obstruction) : Bool := Id.run do
  let some p := ps[o.vertex]? | return false
  if !(o.den>0 && o.tick>0 && o.tick≤1024 && o.level.t==0 && o.level.sum==o.den) then return false
  let tau := 287497*4096
  let r := 287497*4*o.tick
  for i in [:ceilDiv tau (300000*p.x)+1] do
    for j in [:ceilDiv tau (300000*p.y)+1] do
      for k in [:ceilDiv tau (300000*p.z)+1] do
        let v : Vec := ⟨i,j,k,0⟩
        let d := v.dot o.level
        if d<o.den && i+j+k>0 then
          let l := 300000*v.dot p
          for m in [:9] do
            if 314160*(r*d+tau*o.den) < o.den*height m l r tau then return false
  return true

end Sub143PublishedShortGoldbach1Plus1.Cert
