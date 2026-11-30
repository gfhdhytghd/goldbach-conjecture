import Sub55CenteredGoldbach1Plus1.OmegaData
import Sub55CenteredGoldbach1Plus1.Levels

namespace Sub55CenteredGoldbach1Plus1.Buchstab
set_option maxHeartbeats 0
set_option maxRecDepth 20000

def low (j : Nat) : Rat := (row j).lo
def high (j : Nat) : Rat := (row j).hi
def left (j : Nat) : Rat := if j<288 then (row j).left else (j:Rat)*low 288
def right (j : Nat) : Rat := if j<288 then (row j).right else (j:Rat)*high 288
def lagL (j : Nat) : Rat := if j<128 then 0 else low (j-64)
def lagH (j : Nat) : Rat := if j<128 then 0 else high (j-64)

def StartRule (j : Nat) : Prop :=
  if j<128 then left j ≤ ((N*Q:Nat):Rat) ∧ ((N*Q:Nat):Rat) ≤ right j
  else if j≤192 then
    0≤shift j ∧ shift j≤1/3 ∧ left j≤((N*Q:Nat):Rat)*(1+part (shift j) 10) ∧
      ((N*Q:Nat):Rat)*(1+(part (shift j) 10+rem10 (shift j) 10))≤right j
  else left j ≤ left (j-1)+lagL (j-1) ∧ right (j-1)+lagH (j-1)≤right j
instance (j : Nat) : Decidable (StartRule j) := by
  unfold StartRule; repeat' split; all_goals infer_instance

def CellRule (j : Nat) : Prop :=
  (j:Rat)*low j≤left j ∧ ((j:Rat)+1)*low j≤left j+lagL j ∧
    right j≤(j:Rat)*high j ∧ right j+lagH j≤((j:Rat)+1)*high j
instance (j : Nat) : Decidable (CellRule j) := by unfold CellRule; infer_instance

theorem finite_rules : ∀ i : Fin 225, StartRule (64+i.val) ∧ CellRule (64+i.val) := by decide +kernel
theorem last_unit : ∀ i : Fin 65, low 288≤low (224+i.val) ∧ high (224+i.val)≤high 288 := by decide +kernel

private theorem tailRow {j : Nat} (h : 288≤j) : row j=row 288 := by
  simp only [row,Nat.min_eq_left h,Nat.min_self]

private theorem tailLag {j : Nat} (h : 224≤j) : low 288≤low j ∧ high j≤high 288 := by
  by_cases cap : j≤288
  · have f := last_unit ⟨j-224,by omega⟩
    simpa only [show 224+(j-224)=j by omega] using f
  · simp only [low,high,tailRow (by omega : 288≤j),Rat.le_refl,and_self]

theorem rules {j : Nat} (lo : 64≤j) : StartRule j ∧ CellRule j := by
  by_cases cap : j≤288
  · have f := finite_rules ⟨j-64,by omega⟩
    simpa only [show 64+(j-64)=j by omega] using f
  · have h0 : ¬j<128 := by omega
    have h1 : ¬j≤192 := by omega
    have h2 : ¬j-1<128 := by omega
    have h3 : ¬j<288 := by omega
    have h4 : ¬j-1<288 := by omega
    have a := tailLag (j:=j-64) (by omega)
    have b := tailLag (j:=j-1-64) (by omega)
    have j1 := Rat.natCast_add (j-1) 1
    rw [show j-1+1=j by omega] at j1
    have hh : high j=high 288 := congrArg (fun r : Row => (r.hi:Rat)) (tailRow (by omega : 288≤j))
    have ll : low j=low 288 := congrArg (fun r : Row => (r.lo:Rat)) (tailRow (by omega : 288≤j))
    have jl := congrArg (· * low 288) j1
    have jh := congrArg (· * high 288) j1
    simp only [StartRule,CellRule,left,right,lagL,lagH,h0,h1,h2,h3,h4,↓reduceIte,ll,hh]
    grind

/-- At every rational offset of every cell, including the infinite tail,
the actual lower-sum construction satisfies the stored bounds. -/
theorem mass_and_value (j : Nat) (valid : 64≤j) (t : Rat) (pos : 0≤t) (endp : t≤1) :
    Within (mass j t) (left j+t*lagL j) (right j+t*lagH j) ∧ Within (value j t) (low j) (high j) := by
  induction j using Nat.strongRecOn generalizing t with
  | ind j ih =>
    obtain ⟨start,cell⟩ := rules valid
    have mm : Within (mass j t) (left j+t*lagL j) (right j+t*lagH j) := by
      rw [mass]
      by_cases first : j<128
      · have h : j<2*N := first
        simp only [h,↓reduceIte]
        simp only [StartRule,first,↓reduceIte] at start
        simp only [lagL,lagH,first,↓reduceIte,Rat.mul_zero,Rat.add_zero]
        exact weaken (known _) start.1 start.2
      · have h : ¬j<2*N := first
        simp only [h,↓reduceIte]
        have leftBound : Within (if j≤3*N then anchor j else mass (j-1) 1) (left j) (right j) := by
          by_cases explicit : j≤192
          · have h' : j≤3*N := explicit
            simp only [h',↓reduceIte]
            simp only [StartRule,first,explicit,↓reduceIte] at start
            exact weaken (multiply_bounds (added (known 1) (log_enclosure start.1 start.2.1))
              (by decide : 0<((N*Q:Nat):Rat))) start.2.2.1 start.2.2.2
          · have h' : ¬j≤3*N := explicit
            simp only [h',↓reduceIte]
            simp only [StartRule,first,explicit,↓reduceIte] at start
            have prev := (ih (j-1) (by omega) (by omega) 1 (by decide) (by decide)).1
            simp only [Rat.one_mul] at prev
            exact weaken prev start.1 start.2
        apply added leftBound
        apply integral_bounds pos
        intro v vp ve
        have lag := (ih (j-64) (by omega) (by omega) v vp (by grind)).2
        simpa only [lagL,lagH,first,↓reduceIte,value,N] using lag
    refine ⟨mm,?_⟩
    have cp : (0:Rat)<(j:Rat)+t := by have := Rat.natCast_pos.mpr (show 0<j by omega); grind
    apply divide_bounds mm cp
    · have a := Levels.affine (a:=low j-lagL j) (b:=left j-(j:Rat)*low j) pos endp
          (by have := cell.1; grind) (by have := cell.2.1; grind)
      grind
    · have a := Levels.affine (a:=lagH j-high j) (b:=(j:Rat)*high j-right j) pos endp
          (by have := cell.2.2.1; grind) (by have := cell.2.2.2; grind)
      grind

theorem fine_envelope (j : Nat) (hj : 64≤j) (t : Rat) (ht : 0≤t) (hu : t≤1) :
    Within (value j t) (low j) (high j) := (mass_and_value j hj t ht hu).2

/-- Lower limit along rational offsets. In particular it gives the same closed
enclosure at every real offset approximated from inside this cell. -/
def limitValue (j : Nat) (a : Nat → Rat) : Cut := fun q =>
  ∃ z, q<z ∧ ∃ k, ∀ n, k≤n → value j (a n) z

theorem closed_envelope (j : Nat) (hj : 64≤j) (a : Nat → Rat)
    (inside : ∀ n, 0≤a n ∧ a n≤1) :
    Within (limitValue j a) (low j) (high j) := by
  constructor
  · intro q h
    refine ⟨(q+low j)/2,by grind,0,?_⟩
    intro n _
    exact (fine_envelope j hj (a n) (inside n).1 (inside n).2).1 _ (by grind)
  · rintro q ⟨z,qz,k,H⟩
    have h := (fine_envelope j hj (a k) (inside k).1 (inside k).2).2 z (H k (Nat.le_refl _))
    exact Rat.le_trans (Rat.le_of_lt qz) h

end Sub55CenteredGoldbach1Plus1.Buchstab
