import Std
import Init.Grind.Ordered.Field

namespace Sub120AlmostAllShort1Plus1.Certificates
set_option maxRecDepth 16000
set_option maxHeartbeats 0

abbrev Point := Rat × Rat × Rat × Rat
abbrev Tick := Int × Int

def sigma : Rat := 1/5
def scale : Rat := 10000000000
def box (a b : Rat) (i n : Nat) : Rat × Rat :=
  (a+(b-a)*i/n,a+(b-a)*(i+1)/n)
def ends (b : Rat × Rat) := [b.1,b.2]
def mid (x : Rat × Rat) := (x.1+x.2)/2

def coords (p : Point) := [p.1,p.2.1,p.2.2.1,p.2.2.2]
def coord (p : Point) (i : Nat) := (coords p)[i]?.getD 1
def charge (pts : List Point) (v : Rat) : Tick :=
  let col := fun i => pts.map (fun p => coord p i)
  let lo := ((List.range 4).map fun i => ((col i).min?).getD 1).prod
  let hi := ((List.range 4).map fun i => ((col i).max?).getD 1).prod
  ((scale*v/hi).floor,(scale*v/lo).ceil)

def leafData (quad right : Bool) (i j k : Nat) : List Point × Rat :=
  let d : Rat := if quad then 3 else 2
  let cut := 1/(d+1)
  let ub := if right then box cut (min (1/2) (1-d*sigma)) i 6 else box sigma cut i 6
  let xb := box 0 1 j 6
  let yb := if quad then ends (box 0 1 k 6) else [0]
  let width := fun (u:Rat) => (if right then (1-u)/d else u)-sigma
  let pts := (ends ub).flatMap fun u => (ends xb).flatMap fun x => yb.map fun y =>
    let v := sigma+x*width u
    let t := v+y*((1-u-v)/2-v)
    if quad then (u,v,t,1-u-v-t) else (u,v,1-u-v,1)
  let jac := fun (u:Rat) =>
    if quad then width u*(1-u-3*(sigma+mid xb*width u))/2 else width u
  let vol := (ub.2-ub.1)/(if quad then 216 else 36)*
    (jac ub.1+4*jac (mid ub)+jac ub.2)
  (pts,vol)

def leaf (quad right : Bool) (i j k : Nat) : Tick :=
  let c := leafData quad right i j k
  charge c.1 c.2

def sumTicks (xs : List Tick) : Tick := ((xs.map Prod.fst).sum,(xs.map Prod.snd).sum)
def leaves (quad : Bool) : List Tick :=
  [false,true].flatMap fun side => (List.range 6).flatMap fun i =>
    (List.range 6).flatMap fun j => (List.range (if quad then 6 else 1)).map (leaf quad side i j)

def leafGeometry (quad : Bool) : Bool :=
  [false,true].all fun side => (List.range 6).all fun i => (List.range 6).all fun j =>
    (List.range (if quad then 6 else 1)).all fun k =>
      let (pts,vol) := leafData quad side i j k
      decide (0≤vol) && pts.all fun (u,v,t,w) =>
        decide (sigma≤v ∧ v≤u ∧ u≤1/2 ∧ v≤t ∧
          (if quad then t≤w ∧ u+v+t+w=1 else w=1 ∧ u+v+t=1))

theorem leaf_vertices : leafGeometry false=true ∧ leafGeometry true=true := by decide +kernel

theorem triple_charges : (leaves false).length=72 ∧ sumTicks (leaves false)=(6323492049,8317239977) := by decide +kernel
theorem quadruple_charges : (leaves true).length=432 ∧ sumTicks (leaves true)=(388985461,510278191) := by decide +kernel

def halves : List Rat := [1/18,3/56,1/20,1/21,1/22,1/24,1/25,1/26,1/30]
def margin (a : Rat) := min ((a-1/25)/10) (1/10000)
def recovery (a : Rat) (i j : Nat) : Tick × Bool :=
  let e := margin a
  let t := (1-a+e)/3
  let b := (1-a+e)/2
  let sb := box sigma (1-t-b) i 4
  let ys := ends (box 0 1 j 4)
  let pts := (ends sb).flatMap fun s => ys.map fun y =>
    let v := t+y*(1-s-b-t)
    ((s,v,1-s-v,1) : Point)
  let vol := (sb.2-sb.1)*(1-mid sb-b-t)/4
  (charge pts vol,pts.all fun p => decide (0≤vol ∧ sigma≤p.1 ∧ p.1<p.2.1 ∧
    p.2.1<p.2.2.1 ∧ p.2.2.1<1/2 ∧ 1-a+e≤5*p.1 ∧ 1-a+e≤3*p.2.1 ∧ 1-a+e≤2*p.2.2.1))
def recovered (a : Rat) :=
  if a≤1/25 then [] else (List.range 4).flatMap fun i => (List.range 4).map (recovery a i)

def recoveryTotals : List Tick := [(26199425,27138249),(19980000,20603266),
  (10864845,11113363),(6296299,6405527),(3206565,3246136),(276551,277563),(0,0),(0,0),(0,0)]

theorem recovery_charges :
    (halves.map fun a => sumTicks ((recovered a).map Prod.fst)) = recoveryTotals ∧
    (halves.all fun a => (recovered a).all Prod.snd)=true := by decide +kernel

theorem raw_density_positive : 1-(8317239977+510278191)/scale = (146560229/1250000000:Rat) ∧
    (0:Rat)<146560229/1250000000 := by decide +kernel

def profiles (a : Rat) := (List.range' 2 4).flatMap fun i => (List.range' i (6-i)).flatMap fun j =>
  ((List.range' j (6-j)).filter fun (k:Nat) =>
    let f := fun (d:Nat) => max sigma ((1-a)/d)
    decide (1/(i:Rat)+1/(j:Rat)+1/(k:Rat)>1 ∧ f i+f j+f k<1 ∧ f i<1/2)).map fun k => (i,j,k)

theorem profile_search : (halves.all fun a => profiles a == (if 1/25<a then [(2,3,5)] else []))=true := by decide +kernel

theorem profile_threshold (a : Rat) : 1/5+(1-a)/3+(1-a)/2<1 ↔ 1/25<a := by grind

def wattVertices (a : Rat) := [0,a].all fun r => ([(19/100:Rat),21/100]).all fun m =>
  decide (0<a ∧ (1-a)/2+2*m+r/2-1<0 ∧ (3/5)*r<1-a-r)
theorem watt_slacks : (halves.all wattVertices)=true := by decide +kernel

def parityCost : Rat := ((49-47:Rat)/100)*((14-8:Rat)/100)*((18-16:Rat)/100) /
  ((49/100)*(14/100)*(18/100)*(29/100))
def oddCap : Rat :=
  let t : Rat := (1-1/18)/3
  let b : Rat := (1-1/18)/2
  (1-sigma-t-b)^2/(sigma*t*b)

theorem parity_vertices : (([(47/100:Rat),49/100]).all fun p =>
  ([(8/100:Rat),14/100]).all fun s => ([(16/100:Rat),18/100]).all fun t =>
    let v := 1-p-s-t
    decide ((1+(1/18:Rat))/2-p<s ∧ s<t ∧ t<v ∧ v<p ∧ p<1/2 ∧ s<sigma ∧ 19/100≤v ∧ v≤29/100))=true := by decide +kernel

theorem parity_ceiling : oddCap-2*parityCost = -668597/86240490 ∧ oddCap-2*parityCost < -1/200 := by decide +kernel

theorem interpolation {lo hi u v x : Rat} (a : lo≤u ∧ u≤hi) (b : lo≤v ∧ v≤hi)
    (t : 0≤x ∧ x≤1) : lo≤(1-x)*u+x*v ∧ (1-x)*u+x*v≤hi := by
  have hn : 0≤1-x := by grind
  have h₁ := Rat.mul_le_mul_of_nonneg_left a.1 hn
  have h₂ := Rat.mul_le_mul_of_nonneg_left b.1 t.1
  have h₃ := Rat.mul_le_mul_of_nonneg_left a.2 hn
  have h₄ := Rat.mul_le_mul_of_nonneg_left b.2 t.1
  grind only

theorem simpson_quadratic (a b c l h : Rat) :
    (h-l)/6*((a+b*l+c*l^2)+4*(a+b*((l+h)/2)+c*((l+h)/2)^2)+(a+b*h+c*h^2))
      = a*(h-l)+b*(h^2-l^2)/2+c*(h^3-l^3)/3 := by grind

private theorem reciprocal_bound {x y z : Rat} (hx : 0 ≤ x) (hz : 0 < z) (h : z ≤ y) :
    x/y ≤ x/z := by
  have hy : 0 < y := by grind
  have n : 0 ≤ x/y := Rat.mul_nonneg hx (Rat.le_of_lt (Rat.inv_pos.mpr hy))
  have hmul := Rat.mul_le_mul_of_nonneg_left h n
  apply Rat.le_of_mul_le_mul_right _ hz
  rw [Rat.div_mul_cancel (Rat.ne_of_gt hy)] at hmul
  simpa [Rat.div_mul_cancel (Rat.ne_of_gt hz)] using hmul

theorem rounded_tag {w lo t hi : Rat} (nn : 0≤w) (positive : 0<lo) (inside : lo≤t ∧ t≤hi) :
    (((w/hi).floor:Int):Rat) ≤ w/t ∧ w/t ≤ (((w/lo).ceil:Int):Rat) := by
  exact ⟨Rat.le_trans (Rat.floor_le _) (reciprocal_bound nn (show 0<t by grind) inside.2),
    Rat.le_trans (reciprocal_bound nn positive inside.1) (Rat.le_ceil (x:=_))⟩

end Sub120AlmostAllShort1Plus1.Certificates
