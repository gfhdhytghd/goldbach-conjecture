import SubThirdTowerFreeCenteredGRH1Plus1.Pencil
import SubThirdTowerFreeCenteredGRH1Plus1.Benchmarks

namespace SubThird.Inertia
open Std Lean.Grind SubThird.Pencil
abbrev IRows := List (Int × Int)
def asRows (rs : IRows) : Rows := rs.map fun (d,c) => ((d:Rat),(c:Rat))

/-- a and b are the previous two leading minors. When appending a row,
the incoming off-diagonal is old. The determinant recurrence uses no division. -/
def count : IRows → Int → Int → Int → Option Nat
  | [], _, _, _ => some 0
  | (d,c)::rs, a, b, old =>
    let e := d*b-old*old*a
    if e=0 then none else (count rs b e c).map (· + (if (e<0) != (b<0) then 1 else 0))

/-- Exact rational diagonal pivots, with the preceding Schur correction subtracted. -/
inductive Pivots : Rows → Rat → List Rat → Prop where
  | nil (corr) : Pivots [] corr []
  | cons {d c corr p : Rat} {rs ps} : p=d-corr → p≠0 →
      Pivots rs (c^2/p) ps → Pivots ((d,c)::rs) corr (p::ps)

def negCount (ps : List Rat) : Nat := (ps.filter (· < 0)).length

private theorem step_id {e b d v a : Rat} (bb : b≠0) (h : e=d*b-v*v*a) :
    e/b=d-v^2*a/b := by grind
private theorem div_nonzero {e b : Rat} (eb : e≠0) (bb : b≠0) : e/b≠0 := by grind
private theorem div_correction {c e b : Rat} (eb : e≠0) (bb : b≠0) :
    c^2/(e/b)=c^2*b/e := by grind
private theorem quotient_sign {e b : Int} (he : e≠0) (hb : b≠0) :
    (e:Rat)/(b:Rat)<0 ↔ ((e<0) != (b<0)) = true := by
  rw [Rat.div_def]
  by_cases v : b<0
  · rw [Field.IsOrdered.mul_inv_lt_iff_mul_lt_of_neg _ _ (Rat.intCast_neg_iff.mpr v)]
    simp [v,Rat.intCast_pos]; omega
  · have hpos := Rat.intCast_pos.mpr (show 0<b by omega)
    rw [Rat.mul_neg_iff_of_pos_right (Rat.inv_pos.mpr hpos), Rat.intCast_neg_iff]
    simp [v]


theorem continuants {rs : IRows} {a b old : Int} {k : Nat} (hb : b≠0)
    (hc : count rs a b old=some k) :
    ∃ ps, Pivots (asRows rs) ((old:Rat)^2*(a:Rat)/(b:Rat)) ps ∧ negCount ps=k := by
  induction rs generalizing a b old k with
  | nil =>
    refine ⟨[],.nil _,?_⟩
    simpa [count, negCount] using hc
  | cons pair rs ih =>
    obtain ⟨d,c⟩ := pair
    let e := d*b-old*old*a
    have he : e≠0 := by intro z; simp [count, ← show e=d*b-old*old*a from rfl, z] at hc
    have hc' : (count rs b e c).map (· + (if (e<0) != (b<0) then 1 else 0))=some k := by
      simpa [count,e,he] using hc
    cases hrec : count rs b e c with
    | none => simp [hrec] at hc'
    | some n =>
      obtain ⟨ps,hp,hn⟩ := ih he hrec
      let p := (e:Rat)/(b:Rat)
      have eb : (e:Rat) ≠ 0 := mt Rat.intCast_eq_zero_iff.mp he
      have bb : (b:Rat) ≠ 0 := mt Rat.intCast_eq_zero_iff.mp hb
      have castE : (e:Rat)=(d:Rat)*(b:Rat)-(old:Rat)*(old:Rat)*(a:Rat) := by
        simp [e]
      have peq : p=(d:Rat)-(old:Rat)^2*(a:Rat)/(b:Rat) := step_id bb castE
      have pn : p≠0 := div_nonzero eb bb
      have corr : (c:Rat)^2/p=(c:Rat)^2*(b:Rat)/(e:Rat) := div_correction eb bb
      refine ⟨p::ps, .cons peq pn (corr ▸ hp),?_⟩
      have eqk : n+(if (e<0) != (b<0) then 1 else 0)=k := by simpa [hrec] using hc'
      have hsign : p<0 ↔ ((e<0) != (b<0)) = true := quotient_sign he hb
      by_cases u : p<0
      · have := hsign.mp u
        simpa [negCount, u, this] using (show (ps.filter (· < 0)).length + 1=k by simpa [negCount,← hn,this] using eqk)
      · have hfalse : ((e<0) != (b<0)) = false := by simpa using mt hsign.mpr u
        simp [negCount,u]
        simpa [negCount,← hn,hfalse] using eqk

/-- The elementary change of coordinates has an explicit inverse. -/
theorem shear_inverse (p c x y : Rat) : (x+c*y/p)-c*y/p=x ∧ (x-c*y/p)+c*y/p=x := by grind

theorem square_step (d c corr p : Rat) (hp : p=d-corr) (nz : p≠0)
    (rs : Rows) (x : Nat→Rat) :
    form ((d,c)::rs) x - corr*(x 0)^2 =
    p*(x 0+c*x 1/p)^2 + (form rs (fun i => x (i+1)) - c^2/p*(x 1)^2) := by
  simp only [form]; grind

/-- All pivots act on independent coordinates, including the negative ones. -/
def diagonal : List Rat → (Nat→Rat) → Rat
  | [], _ => 0
  | p::ps, x => p*(x 0)^2 + diagonal ps (fun i => x (i+1))

def restore (r : Rat) (tail : Nat→Rat) : Nat→Rat
  | 0 => r
  | i+1 => tail i

abbrev Vector := Nat→Rat
def linear (f : Vector→Vector) := ∀ a b x y i,
  f (fun j => a*x j+b*y j) i=a*f x i+b*f y i

theorem inverse_linear {f g : Vector→Vector} (lf : linear f)
    (gf : ∀ x, g (f x)=x) (fg : ∀ x, f (g x)=x) : linear g := by
  intro a b x y i
  have eq : f (fun j => a*g x j+b*g y j)=(fun j => a*x j+b*y j) := by
    funext j
    simpa [fg] using lf a b (g x) (g y) j
  have eq' := congrArg g eq
  rw [gf] at eq'
  exact congrFun eq'.symm i

theorem congruence {rs corr ps} (piv : Pivots rs corr ps)
    (lastZero : rs=[] → corr=0) (terminal : ∀ r ∈ rs.getLast?, r.2=0) :
    ∃ f g : (Nat→Rat) → (Nat→Rat),
      linear f ∧ (∀ x, g (f x)=x) ∧ (∀ y, f (g y)=y) ∧
      ∀ x, form rs x-corr*(x 0)^2=diagonal ps (f x) := by
  induction piv with
  | nil corr =>
    refine ⟨id,id,fun _ _ _ _ _ => rfl,fun _ => rfl,fun _ => rfl,?_⟩
    intro x; simp [form, diagonal, lastZero rfl] <;> grind only
  | @cons d c corr p rs ps eq nz _ ih =>
    have end' : rs=[] → c^2/p=0 := by
      rintro rfl
      have hc := terminal (d,c) (by simp)
      simp_all <;> grind only
    have tailLast : ∀ r ∈ rs.getLast?, r.2=0 := by
      cases rs with
      | nil => simp
      | cons a as => simpa using terminal
    obtain ⟨f,g,lf,gf,fg,hd⟩ := ih end' tailLast
    let F (x : Nat→Rat) := restore (x 0+c*x 1/p) (f (fun i => x (i+1)))
    let G (y : Nat→Rat) := let t := g (fun i => y (i+1)); restore (y 0-c*t 0/p) t
    refine ⟨F,G,?_,?_,?_,?_⟩
    · intro a b x y i
      cases i with
      | zero => dsimp [F,restore]; grind only
      | succ i => exact lf a b (fun j => x (j+1)) (fun j => y (j+1)) i
    · intro x
      funext i; cases i with
      | zero => simp [G,F,restore,gf] <;> grind only
      | succ i => simp [G,F,restore,gf]
    · intro y
      funext i; cases i with
      | zero => simp [G,F,restore] <;> grind only
      | succ i => simp [G,F,restore,fg]
    · intro x
      rw [square_step d c corr p eq nz rs x]
      have h := hd (fun i => x (i+1))
      simpa [F, diagonal, restore] using congrArg (p*(x 0+c*x 1/p)^2 + ·) h

end SubThird.Inertia
