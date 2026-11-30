import Sub550CenteredGoldbach1Plus1.Fractional

namespace AO2.Profile

/-- Coefficients of a numerator in the order height, cardinality, length and conductor. -/
structure Limb where
  height : Int
  count : Int
  length : Int
  conductor : Int
  denominator : Nat
deriving DecidableEq

def activeLimbs (method k m upper : Nat) : List Limb :=
  let cap : Limb := ⟨0,1,0,0,2⟩
  let fixed : Limb := ⟨0,1,0,-1,2⟩
  let last : Limb := ⟨-5,5,8,0,20⟩
  match method with
  | 0 => [⟨0,0,0,0,1⟩]
  | 1 => [cap,⟨-1,1,1,0,2⟩]
  | 2 => [cap,⟨-1,1,2,0,6⟩]
  | 3 => [fixed,⟨0,5,2,-5,20⟩,last]
  | 4 => [cap,⟨-1,2,2,0,8⟩,last]
  | j =>
    if 13≤j then
      let n := j-12
      let long := [⟨0,0,3,0,10⟩,fixed,⟨-1,2,2,-1,8⟩,
        ⟨-(n:Int),n+1,2*n,-1,6*n⟩,⟨-2,4*n+3,4*n,-((4*n+1:Nat):Int),24*n⟩]
      if 5*upper<6*k*m then long else long++[last]
    else
      let n := j-4
      [cap,⟨-1,1,2*n,0,8*n⟩,⟨-(n:Int),1,2*n,0,4*n⟩]

def Limb.atCorner (l : Limb) (p : Params) (k m h r upper : Nat) : Int :=
  let κ : Int := if p.far then (if upper>30005 then 3265 else h-26740) else 0
  (l.height*h+l.count*r+l.length*((k:Int)*m)+l.conductor*κ)*(scale/(l.denominator*k:Nat))

/-- Every eligible powered-product limb uses an exact integer multiplier. -/
theorem all_denominators : ∀ k : Fin 12, ∀ j : Fin 8,
    ([1,2,6,8,10,20,8*(j.val+1),4*(j.val+1),6*(j.val+1),24*(j.val+1)] : List Nat).all
      (fun d => 2794176000%(d*(k.val+1))==0)=true := by decide +kernel

/-- The integer evaluated in each generated shard is below every limb of its rule. -/
theorem estimate_le_limb {p : Params} {method k m h r u : Nat} {l : Limb}
    (inside : l∈activeLimbs method k m u) :
    estimate p method k m h r u≤l.atCorner p k m h r u := by
  rcases method with _|_|_|_|_|j
  · simp [activeLimbs] at inside
    subst l
    simp [estimate,Limb.atCorner]
  · simp [activeLimbs] at inside
    rcases inside with rfl|rfl <;> simp [estimate,Limb.atCorner] <;> grind
  · simp [activeLimbs] at inside
    rcases inside with rfl|rfl <;> simp [estimate,Limb.atCorner] <;> grind
  · simp [activeLimbs] at inside
    rcases inside with rfl|rfl|rfl <;> simp [estimate,Limb.atCorner] <;> grind
  · simp [activeLimbs] at inside
    rcases inside with rfl|rfl|rfl <;> simp [estimate,Limb.atCorner] <;> grind
  · by_cases long : 13≤j+5
    · by_cases guard : 5*u<6*k*m
      · simp [activeLimbs,long,guard] at inside
        rcases inside with rfl|rfl|rfl|rfl|rfl <;> simp [estimate,Limb.atCorner,long,guard] <;> grind
      · simp [activeLimbs,long,guard] at inside
        rcases inside with rfl|rfl|rfl|rfl|rfl|rfl <;> simp [estimate,Limb.atCorner,long,guard] <;> grind
    · simp [activeLimbs,long] at inside
      rcases inside with rfl|rfl|rfl <;> simp [estimate,Limb.atCorner,long] <;> grind

structure Linear where
  a : Rat
  b : Rat
  c : Rat

def Linear.eval (f : Linear) (h r : Rat) := f.a*h+f.b*r+f.c

def Linear.plus (f g : Linear) : Linear := ⟨f.a+g.a,f.b+g.b,f.c+g.c⟩

def Linear.total : List Linear → Linear
  | [] => ⟨0,0,0⟩
  | f::fs => f.plus (total fs)

theorem Linear.total_eval (fs : List Linear) (h r : Rat) :
    (Linear.total fs).eval h r=(fs.map fun f => f.eval h r).sum := by
  induction fs with
  | nil => simp [Linear.total,Linear.eval,Rat.zero_add]
  | cons f fs ih =>
    simp only [Linear.total,List.map_cons,List.sum_cons]
    unfold Linear.eval at ih ⊢
    simp only [Linear.plus]
    grind

/-- Extend a selected inverse limb over the full height/cardinality rectangle. -/
def Limb.line (l : Limb) (p : Params) (k m upper : Nat) : Linear :=
  let mul : Rat := ((scale/(l.denominator*k:Nat):Int):Rat)
  let ka : Rat := if p.far then (if upper>30005 then 0 else 1) else 0
  let kc : Rat := if p.far then (if upper>30005 then 3265 else -26740) else 0
  ⟨((l.height:Rat)+l.conductor*ka)*mul,l.count*mul,
    ((l.length:Rat)*((k:Rat)*m)+l.conductor*kc)*mul⟩

theorem Limb.line_atCorner (l : Limb) (p : Params) (k m h r u : Nat) :
    (l.atCorner p k m h r u:Rat)=(l.line p k m u).eval h r := by
  by_cases far : p.far <;> by_cases high : 30005<u <;>
    simp [Limb.atCorner,Limb.line,Linear.eval,far,high,Rat.intCast_natCast] <;> grind

def tagLimbs (xs : List Nat) (tag upper : Nat) :=
  activeLimbs (tag%16) (tag%256/16+1) (subset xs (tag/256)) upper

def tagLine (l : Limb) (p : Params) (xs : List Nat) (tag upper : Nat) :=
  l.line p (tag%256/16+1) (subset xs (tag/256)) upper

private theorem sum_mono (tags : List Nat) (f g : Nat→Rat) (le : ∀ i∈tags, f i≤g i) :
    (tags.map f).sum≤(tags.map g).sum := by
  induction tags with
  | nil => exact Rat.le_refl
  | cons t tags ih =>
    have a := le t (by simp)
    have b := ih (fun i m => le i (by simp [m]))
    simp only [List.map_cons,List.sum_cons]
    grind

private theorem int_sum_cast (tags : List Nat) (f : Nat→Int) :
    (((tags.map f).sum:Int):Rat)=(tags.map fun i => (f i:Rat)).sum := by
  induction tags with
  | nil => rfl
  | cons t tags ih => simp only [List.map_cons,List.sum_cons,Rat.intCast_add,ih]

private theorem sum_scaled (tags : List Nat) (f : Nat→Rat) (v : Rat) :
    (tags.map fun i => v*f i).sum=v*(tags.map f).sum := by
  induction tags with
  | nil => simp
  | cons t tags ih =>
    simp only [List.map_cons,List.sum_cons,ih]
    grind

/-- A large-value hypothesis must supply one eligible disjunction limb per selected
powered product. Its corner bounds and every fractional group multiplicity then
follow from the certificate. The conclusion is the stationary-phase saving. -/
theorem cell_stationary {p : Params} {xs : List Nat} {q : Rect} {d w : Nat} {h r : Rat}
    (cell : cellOK p xs q d w=true) (inside : Contains q h r) (pos : 0<r)
    (ds : List Rat) (size : ds.length=xs.length)
    (input : ∀ i∈unpack 8 w, ∃ l∈tagLimbs xs i q.b,
      (tagLine l p xs i q.b).eval h r≤(scale:Rat)*groupMass i 0 ds) :
    r<ds.sum+(h-(p.time:Rat))/2 := by
  classical
  let tags := unpack 8 w
  let select := fun i => if m : i∈tags then Classical.choose (input i m) else (⟨0,0,0,0,1⟩ : Limb)
  let tline := fun i => tagLine (select i) p xs i q.b
  have selected (i : Nat) (m : i∈tags) :
      select i∈tagLimbs xs i q.b ∧ (tline i).eval h r≤(scale:Rat)*groupMass i 0 ds := by
    simpa [tline,select,m] using Classical.choose_spec (input i m)
  let add := Linear.total (tags.map tline)
  let factor := (d:Rat)*(scale:Rat)
  let affine : Linear := ⟨add.a+factor/2,add.b-factor,add.c-factor*(p.time:Rat)/2⟩
  have identity (x y : Rat) : affine.eval x y=(tags.map fun i => (tline i).eval x y).sum+
      factor*((x-(p.time:Rat))/2-y) := by
    have sum := Linear.total_eval (tags.map tline) x y
    simp only [List.map_map,Function.comp_def] at sum
    change add.eval x y=_ at sum
    unfold Linear.eval at sum ⊢
    simp only [affine]
    grind
  have margin : 0<affine.eval h r := by
    apply cell_affine_surplus cell inside pos
    intro x _ y _
    change (cornerSurplus p xs tags d x y q.b:Rat)≤affine.eval x y
    rw [identity]
    let f := fun i => estimate p (i%16) (i%256/16+1) (subset xs (i/256)) x y q.b
    have bounds := sum_mono tags (fun i => (f i:Rat)) (fun i => (tline i).eval x y) (by
      intro i m
      have part := estimate_le_limb (p:=p) (h:=x) (r:=y) (selected i m).1
      exact (Limb.line_atCorner _ _ _ _ _ _ _ ▸ Rat.intCast_le_intCast.mpr part))
    have clear : ((scale/2:Int):Rat)=(scale:Rat)/2 := by unfold scale; decide +kernel
    unfold cornerSurplus
    rw [Rat.intCast_add,Rat.intCast_mul,Rat.intCast_sub,Rat.intCast_mul,Rat.intCast_mul,
      Rat.intCast_sub,clear]
    rw [←int_sum_cast] at bounds
    dsimp only [f] at bounds
    simp only [Rat.intCast_natCast]
    dsimp only [factor]
    grind
  have feasible := sum_mono tags (fun i => (tline i).eval h r) (fun i => (scale:Rat)*groupMass i 0 ds)
    (fun i m => (selected i m).2)
  rw [sum_scaled] at feasible
  change _≤(scale:Rat)*coveredMass tags 0 ds at feasible
  rw [cell_cover_mass cell ds size] at feasible
  rw [identity] at margin
  have dd : 0<d := by
    simp only [cellOK,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq] at cell
    rcases cell.1.1.1.1.1.1.1.1 with h|h <;> omega
  have sf : 0<(scale:Rat) := by unfold scale; decide +kernel
  have den := Rat.mul_pos (Rat.natCast_lt_natCast.mpr dd) sf
  apply Rat.lt_of_mul_lt_mul_left (c:=factor) _ (Rat.le_of_lt den)
  dsimp only [factor] at *
  grind

/-- A successful lookup supplies its lower length tuple, a covering law, and the
stationary-phase inequality for deficits satisfying the permitted disjunctions. -/
def StationarySound (p : Params) (lookup : List Nat→Bool) : Prop :=
  CatalogueSound p lookup ∧ ∀ xs, lookup xs=true → ∃ e : Entry p, matchesEntry xs e=true ∧
    ∀ h r : Rat, (p.time:Rat)≤h → h≤(p.top:Rat) → 0<r → r≤h →
      ∃ q d w, Contains q h r ∧ cellOK p e.lengths q d w=true ∧
        ∀ ds : List Rat, ds.length=e.lengths.length →
          (∀ i∈unpack 8 w, ∃ l∈tagLimbs e.lengths i q.b,
            (tagLine l p e.lengths i q.b).eval h r≤(scale:Rat)*groupMass i 0 ds) →
          r<ds.sum+(h-(p.time:Rat))/2

theorem stationary_sound {p : Params} {lookup : List Nat→Bool}
    (checked : ∀ xs, lookup xs=true → ∃ e : Entry p,
      matchesEntry xs e=true ∧ check p e.lengths e.proof=true) : StationarySound p lookup := by
  have sound := catalogue_sound checked
  refine ⟨sound,?_⟩
  intro xs accept
  obtain ⟨e,matched,valid⟩ := sound xs accept
  refine ⟨e,matched,?_⟩
  intro h r lo hi pos diag
  obtain ⟨q,d,w,inside,cell,_⟩ := valid h r lo hi pos diag
  exact ⟨q,d,w,inside,cell,cell_stationary cell inside pos⟩

end AO2.Profile
