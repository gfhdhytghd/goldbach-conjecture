import Sub7120ShortGoldbach1Plus1.Wheel.Progressions

namespace Sub7120ShortGoldbach1Plus1.Wheel
open Std Lean.Grind
attribute [local instance] Semiring.natCast
variable {K : Type} [Field K]

def localCount (p t : Nat) := if t%p=0 then p-1 else p-2
def goodCount (ps : List Nat) (t : Nat) := (ps.map (fun p => localCount p t)).prod
private def goodInd (ps : List Nat) (t r : Nat) : K :=
  if unitAt ps r && survives ps t r then 1 else 0

private theorem ind_sum (ps : List Nat) (t : Nat) :
    sumOn (List.range ps.prod) (goodInd (K:=K) ps t) = ((good ps t).length:K) := by
  unfold goodInd good
  rw [← sfilter,sconst]; grind

private theorem local_sum (p d r t : Nat) (hp : 2≤p) (cop : p.Coprime d) :
    sumOn (List.range p) (fun j => goodInd (K:=K) [p] t (r+d*j))=(localCount p t:K) := by
  let q := t%p
  let f (x : Nat) : K := if x≠0 ∧ x≠q then 1 else 0
  have h : sumOn (List.range p) (fun j => goodInd (K:=K) [p] t (r+d*j)) =
      sumOn (List.range p) f := by
    rw [← sperm (affine_permutation p d r (by omega) cop) f,smap]
    apply scongr; intro i _; simp [f,q,goodInd,unitAt,survives]; grind
  rw [h]
  have point (v : Nat) (hv : v<p) : sumOn (List.range p) (fun x => if v=x then (-1:K) else 0) = -1 := by
    rw [spoint _ List.nodup_range v (fun _ => (-1:K))]; simp [hv]
  have qlt : q<p := Nat.mod_lt _ (by omega)
  have pp : ((p-1:Nat):K)+1=(p:K) := by
    rw [← Semiring.natCast_succ,show p-1+1=p by omega]
  have pq : ((p-2:Nat):K)+1=((p-1:Nat):K) := by
    rw [← Semiring.natCast_succ,show p-2+1=p-1 by omega]
  by_cases z : q=0
  · have rep : ∀ x, f x=1+(if 0=x then -1 else 0) := by intro x; simp [f,z]; grind
    rw [scongr (fun x _ => rep x)]
    simp only [sadd,sconst,List.length_range,point 0 (by omega)]
    simp [localCount,show t%p=0 from z]; grind
  · have rep : ∀ x, f x=(1+(if 0=x then -1 else 0))+(if q=x then -1 else 0) := by
      intro x; unfold f; split <;> split <;> split <;> grind
    rw [scongr (fun x _ => rep x)]
    simp only [sadd,sconst,List.length_range,point 0 (by omega),point q qlt]
    simp [localCount,show t%p≠0 from z]; grind

theorem good_count {ps : List Nat} (t : Nat) (big : ∀ p∈ps, 2≤p) (cp : ps.Pairwise Nat.Coprime) :
    ((good ps t).length:K) = (goodCount ps t:K) := by
  induction ps with
  | nil => simp [good,unitAt,survives,goodCount]
  | cons p ps ih =>
    obtain ⟨pc,cts⟩ := List.pairwise_cons.mp cp
    have hp := big p (by simp)
    have cop (xs : List Nat) (h : ∀ q∈xs, p.Coprime q) : p.Coprime xs.prod := by
      induction xs with
      | nil => exact Nat.coprime_one_right _
      | cons x xs ih => exact (h x (by simp)).mul_right (ih fun q hq => h q (by simp [hq]))
    have stable (r j : Nat) : goodInd (K:=K) ps t (r+ps.prod*j)=goodInd ps t r := by
      have eq (q : Nat) (hq : q∈ps) := stable_mod (divides_product ps q hq) r j
      have same (f : Nat → Nat → Bool) :
          ps.all (fun q => f q ((r+ps.prod*j)%q)) = ps.all (fun q => f q (r%q)) := by
        apply Bool.eq_iff_iff.mpr
        simp only [List.all_eq_true]
        constructor <;> intro h q hq
        · simpa [eq q hq] using h q hq
        · simpa [eq q hq] using h q hq
      unfold goodInd unitAt survives
      rw [same (fun _ v => v != 0),same (fun q v => t%q != v)]
    have splitI (u : Nat) : goodInd (K:=K) (p::ps) t u=goodInd [p] t u*goodInd ps t u := by
      simp only [goodInd,unitAt,survives,List.all_cons,List.all_nil,Bool.and_true]
      grind
    rw [← ind_sum,List.prod_cons,rect_period]
    have inside (r : Nat) : sumOn (List.range p) (fun j => goodInd (K:=K) (p::ps) t (r+ps.prod*j)) =
        (localCount p t:K)*goodInd ps t r := by
      simp only [splitI,stable]
      rw [← local_sum p ps.prod r t hp (cop ps pc)]
      calc
        _ = sumOn (List.range p) (fun j => goodInd ps t r * goodInd [p] t (r+ps.prod*j)) := by
          apply scongr; intros; grind
        _ = _ := by rw [smul]; grind
    simp only [inside,smul,ind_sum,goodCount,List.map_cons,List.prod_cons,Semiring.natCast_mul]
    rw [ih (fun q hq => big q (by simp [hq])) cts]; rfl

/-- Extending an increasing list of small primes. The final multiplier at two
cancels the lower bound for the product of the odd local factors. -/
private theorem telescope_odd (ps : List Nat) (t b : Nat) (hb : 2≤b)
    (order : ps.Pairwise (·<·)) (above : ∀ p∈ps, b<p) :
    phi ps * phi ps * (b-1) ≤ ps.prod * goodCount ps t * b := by
  induction ps generalizing b with
  | nil => simp [phi,goodCount]
  | cons p ps ih =>
    obtain ⟨tail,sorted⟩ := List.pairwise_cons.mp order
    have bp := above p (by simp)
    have prev := ih p (by omega) sorted tail
    let F := phi ps * phi ps
    let G := ps.prod * goodCount ps t
    change F*(p-1)≤G*p at prev
    have ge : p-2≤localCount p t := by unfold localCount; split <;> omega
    have cross : (p-1)*(b-1)≤(p-2)*b := by
      cases b <;> cases p <;> simp_all
      rename_i b p
      have eb : Nat.succ b-1=b := by omega
      have ep : Nat.succ p-2=p-1 := by omega
      have ep' : p=p-1+1 := by omega
      rw [ep'] at *; simp_all [Nat.mul_succ,Nat.succ_mul] <;> omega
    have h₁ := Nat.mul_le_mul_right ((p-1)*(b-1)) prev
    have h₂ := Nat.mul_le_mul_left (G*p) (Nat.le_trans cross (Nat.mul_le_mul_right b ge))
    simp only [phi,goodCount,List.map_cons,List.prod_cons]
    change (p-1)*phi ps*((p-1)*phi ps)*(b-1) ≤ p*ps.prod*(localCount p t*goodCount ps t)*b
    calc
      _ = (F*(p-1))*((p-1)*(b-1)) := by dsimp [F]; ac_rfl
      _ ≤ (G*p)*(localCount p t*b) := Nat.le_trans h₁ h₂
      _ = _ := by dsimp [G]; ac_rfl

theorem even_density_nat {odds : List Nat} {t : Nat} (even : t%2=0)
    (order : odds.Pairwise (·<·)) (above : ∀ p∈odds, 2<p) :
    phi (2::odds)*phi (2::odds) ≤ (2::odds).prod*goodCount (2::odds) t := by
  have h := telescope_odd odds t 2 (by decide) order above
  simp [phi,goodCount,localCount,even] at *; grind

variable [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]

theorem phi_positive {ps : List Nat} (big : ∀ p∈ps, 2≤p) : 0<phi ps := by
  induction ps with
  | nil => decide
  | cons p ps ih =>
    have hp := big p (by simp)
    exact Nat.mul_pos (by omega : 0<p-1) (ih fun q hq => big q (by simp [hq]))

theorem normalizer_phi {ps : List Nat} (big : ∀ p∈ps, 2≤p) :
    normalizer (K:=K) ps*(phi ps:K)=(ps.prod:K) := by
  induction ps with
  | nil => simp [normalizer,phi,Semiring.natCast_one,Semiring.mul_one]
  | cons p ps ih =>
    have hp := big p (by simp)
    have plus : ((p-1:Nat):K)+1=(p:K) := by
      rw [← Semiring.natCast_succ,show p-1+1=p by omega]
    have lt := OrderedRing.natCast_lt_natCast_of_lt (R:=K) 1 p (by omega)
    simp only [Semiring.natCast_one] at lt
    have inv := Field.mul_inv_cancel (show (p:K)-1≠0 by grind)
    have localEq : (1+((p:K)-1)⁻¹)*((p-1:Nat):K)=(p:K) := by grind
    have rest := ih (fun q hq => big q (by simp [hq]))
    change ((1+((p:K)-1)⁻¹)*normalizer ps)*(((p-1)*phi ps:Nat):K)=((p*ps.prod:Nat):K)
    simp only [Semiring.natCast_mul]
    calc
      _ = ((1+((p:K)-1)⁻¹)*((p-1:Nat):K))*(normalizer ps*(phi ps:K)) := by grind
      _ = _ := by rw [localEq,rest]

theorem even_normalization {odds : List Nat} {t : Nat} (even : t%2=0)
    (order : odds.Pairwise (·<·)) (above : ∀ p∈odds, 2<p)
    (cp : (2::odds).Pairwise Nat.Coprime) {norm : K} (nonneg : 0≤norm)
    (normEq : norm*((good (2::odds) t).length:K)=(phi (2::odds):K)) :
    0<((good (2::odds) t).length:K) ∧
      ∃ D : K, D*norm=normalizer (2::odds) ∧ 1≤D := by
  let ps := 2::odds
  let G : K := ((good ps t).length:K)
  let F : K := (phi ps:K)
  let W : K := (ps.prod:K)
  let R : K := normalizer ps
  have big : ∀ p∈ps, 2≤p := by
    intro p hp; rcases List.mem_cons.mp hp with rfl|h
    · decide
    · exact Nat.le_of_lt (above p h)
  change norm*G=F at normEq
  have natPos := OrderedRing.natCast_lt_natCast_of_lt (R:=K) 0 _ (phi_positive big)
  have fp : 0<F := by simpa only [Semiring.natCast_zero] using natPos
  have gNonneg : 0≤G := OrderedRing.natCast_nonneg
  have gp : 0<G := by grind
  have np : 0<norm := by grind
  have rf : R*F=W := normalizer_phi big
  have ng := good_count (K:=K) t big cp
  have hh := OrderedRing.natCast_le_natCast_of_le (R:=K) _ _ (even_density_nat even order above)
  simp only [Semiring.natCast_mul] at hh
  change F*F ≤ W*(goodCount ps t:K) at hh
  change G=(goodCount ps t:K) at ng
  rw [← ng] at hh
  let D := R/norm
  have sc : D*norm=R := Field.div_mul_cancel (by grind)
  refine ⟨gp,D,sc,?_⟩
  apply Classical.byContradiction
  intro no
  have dx : D<1 := by grind
  have rn := OrderedRing.mul_lt_mul_of_pos_right dx np
  rw [sc,Semiring.one_mul] at rn
  have rg := OrderedRing.mul_lt_mul_of_pos_right rn gp
  rw [normEq] at rg
  have cf := OrderedRing.mul_lt_mul_of_pos_right rg fp
  have wEq : R*G*F=W*G := by rw [← rf]; grind
  rw [wEq] at cf
  grind

end Sub7120ShortGoldbach1Plus1.Wheel
