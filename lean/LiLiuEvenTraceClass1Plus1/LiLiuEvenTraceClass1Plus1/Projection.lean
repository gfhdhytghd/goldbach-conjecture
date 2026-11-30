import LiLiuEvenTraceClass1Plus1.EvenForm

namespace Window.Even

/-- Energy and rank-one elimination on an arbitrary rational inner product space. -/
structure Geometry (V : Type) where
  E : V→V→Rat
  remove : V→Rat→V→V
  symmetric : ∀ x y, E x y=E y x
  linear : ∀ x t y z, E (remove x t y) z=E x z-t*E y z
  null : ∀ x, E x x=0 → ∀ y, E x y=0
  definite : ∀ x y, E x x-E x y-E y x+E y y=0 → x=y

namespace Geometry
variable {V : Type} (G : Geometry V)

def orthogonal (cs : List V) (x : V) := ∀ c∈cs, G.E x c=0

/-- Eliminate the residual of each constraint, including redundant reflections. -/
def projector : List V→V→V
  | [], f => f
  | c::cs, f =>
    let u := projector cs c
    let v := projector cs f
    let d := G.E u u
    if d=0 then v else G.remove v (G.E v c/d) u

theorem projection_spec (cs : List V) (f : V) :
    G.orthogonal cs (G.projector cs f) ∧
    ∀ z, G.orthogonal cs z → G.E (G.projector cs f) z=G.E f z := by
  induction cs generalizing f with
  | nil => exact ⟨by simp [orthogonal], by intros; rfl⟩
  | cons c cs ih =>
    let u := G.projector cs c
    let v := G.projector cs f
    have hu := (ih c).1
    have hv := (ih f).1
    have uu : G.E u u=G.E c u := (ih c).2 u hu
    have uc : G.E u c=G.E u u := (G.symmetric u c).trans uu.symm
    have vu : G.E v c=G.E u v := (G.symmetric v c).trans ((ih c).2 v hv).symm
    change (G.orthogonal (c::cs) (if G.E u u=0 then v else G.remove v (G.E v c/G.E u u) u)) ∧ _
    by_cases zero : G.E u u=0
    · have vc : G.E v c=0 := vu.trans (G.null u zero v)
      have eq : G.projector (c::cs) f=v := by simpa [projector,u,v] using (ite_eq_left zero : (if G.E u u=0 then v else G.remove v (G.E v c/G.E u u) u)=v)
      refine ⟨?_,?_⟩
      · simp only [zero,ite_true]
        intro k mem
        rcases List.mem_cons.mp mem with rfl | prev
        · exact vc
        · exact hv _ prev
      · intro z hz
        rw [eq]
        exact (ih f).2 z (fun k hk => hz k (List.mem_cons_of_mem _ hk))
    · let s := G.E v c/G.E u u
      have eq : G.projector (c::cs) f=G.remove v s u := by
        change (if G.E u u=0 then v else G.remove v s u)=_
        rw [ite_eq_right zero]
      have cancel : s*G.E u c=G.E v c := by rw [uc]; exact Rat.div_mul_cancel zero
      refine ⟨?_,?_⟩
      · rw [ite_eq_right zero]
        intro k mem
        rw [G.linear]
        rcases List.mem_cons.mp mem with rfl | prev
        · change G.E v k-s*G.E u k=0
          rw [cancel]; grind only
        · have x := hv k prev
          have y := hu k prev
          grind only
      · intro z hz
        have old : G.orthogonal cs z := fun k hk => hz k (List.mem_cons_of_mem _ hk)
        have uz : G.E u z=0 := ((ih c).2 z old).trans ((G.symmetric c z).trans (hz c (by simp)))
        rw [eq,G.linear,uz]
        have := (ih f).2 z old
        change G.E v z-s*0=G.E f z
        dsimp [v]; grind only

/-- Exact even projection for a finite set of evaluation differences. It uses no
chosen inverse and makes no independence assumption on the constraint rows. -/
def finiteEvenSpace {I : Type} (nodes : List I) (allNodes : ∀ i, i∈nodes)
    (F : V→I→Rat) (ref : I→I) (c : I→V) (rep : ∀ x i, G.E x (c i)=F x i-F x (ref i)) :
    EnergySpace V I Rat where
  tail := F
  reflection := ref
  energy := G.E
  symmetric := G.symmetric
  definite := G.definite
  solve f := by
    let cs := nodes.map c
    have spec := G.projection_spec cs f
    refine ⟨G.projector cs f,?_,?_⟩
    · intro i
      have := spec.1 (c i) (List.mem_map.mpr ⟨i,allNodes i,rfl⟩)
      rw [rep] at this
      grind only
    · intro z hz
      apply spec.2 z
      intro k hk
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp hk
      rw [rep,hz i]; grind only
end Geometry
end Window.Even
