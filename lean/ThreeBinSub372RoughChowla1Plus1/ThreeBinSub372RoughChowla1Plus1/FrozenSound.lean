import ThreeBinSub372RoughChowla1Plus1.PackingSound
import ThreeBinSub372RoughChowla1Plus1.QuadratureCheck

namespace ThreeBinSub372RoughChowla1Plus1.AP3
set_option maxHeartbeats 2000000

def splitPins : List Rat → Nat → List Rat × List Rat
  | [],_ => ([],[])
  | p::xs,m =>
    let (middle,rest) := splitPins xs (m/2)
    if m%2==1 then (p::middle,rest) else (middle,p::rest)

theorem split_sums (xs : List Rat) (m : Nat) :
    (splitPins xs m).1.sum+(splitPins xs m).2.sum=xs.sum := by
  induction xs generalizing m with
  | nil => simp [splitPins,Rat.add_zero]
  | cons p xs ih =>
    have h := ih (m/2)
    simp only [splitPins,List.sum_cons]
    split <;> simp only [List.sum_cons] <;> grind

private theorem free_square_append {xs ys : List Rat} {room : Rat} (sq : SquareTail room xs)
    (rest : SquareTail (room-xs.sum) ys) : SquareTail room (xs++ys) := by
  induction xs generalizing room with
  | nil => simp only [List.sum_nil] at rest; change SquareTail room ys; grind
  | cons p ps ih =>
    refine ⟨sq.1,ih sq.2 ?_⟩
    simp only [List.sum_cons] at rest
    grind

private theorem distribute {xs ys : List Rat} {m : Nat} {a c : Rat}
    (h : Packs ((splitPins xs m).2++ys) a c) :
    Packs3 (xs++ys) a (splitPins xs m).1.sum c := by
  induction xs generalizing m a c with
  | nil =>
    simp only [splitPins,List.nil_append,List.sum_nil] at *
    induction h with
    | nil a c => exact .nil a (by decide) c
    | left _ ih => exact .first ih
    | right _ ih => exact .last ih
  | cons p xs ih =>
    by_cases b : m%2==1
    · simp only [splitPins,b,ite_true,List.sum_cons,List.cons_append] at *
      apply Packs3.middle
      have z := ih (m:=m/2) h
      grind
    · simp only [splitPins,b,ite_false,List.cons_append] at *
      cases h with
      | left h => exact .first (ih h)
      | right h => exact .last (ih h)

private theorem need_grows (cells : List Cell) (m : Nat) (st : Frozen) :
    st.need≤(gather cells m st).need := by
  induction cells generalizing m st with
  | nil => exact Nat.le_refl _
  | cons cell cs ih =>
    obtain ⟨l,h⟩ := cell
    simp only [gather]; split
    · exact ih (m/2) {st with l:=st.l+l,h:=st.h+h}
    · exact Nat.le_trans (Nat.le_max_left ..) (ih (m/2) {st with spent:=st.spent+h, need:=max st.need (st.spent+2*h)})

private theorem gather_bounds {xs cells} (incl : InBoxes xs cells) (m : Nat) (st : Frozen) {room spent : Rat}
    (atStart : spent≤(st.spent:Rat)) (limit : ((gather cells m st).need:Rat)≤room) :
    ((gather cells m st).l:Rat)≤(st.l:Rat)+(splitPins xs m).1.sum ∧
    (st.h:Rat)+(splitPins xs m).1.sum≤((gather cells m st).h:Rat) ∧
    SquareTail (room-spent) (splitPins xs m).2 := by
  induction incl generalizing m st spent with
  | nil => simp [gather,splitPins,SquareTail,Rat.add_zero]
  | @cons p cell xs cs inCell _ ih =>
    obtain ⟨l,h⟩ := cell
    dsimp only at inCell
    by_cases b : m%2==1
    · simp only [gather,splitPins,b,ite_true,List.sum_cons] at limit ⊢
      have details := ih (m/2) {st with l:=st.l+l,h:=st.h+h} atStart limit
      dsimp only at details
      simp only [Rat.natCast_add] at details
      grind
    · simp only [gather,splitPins,b,ite_false,SquareTail] at limit ⊢
      let next : Frozen := { st with spent:=st.spent+h, need:=max st.need (st.spent+2*h) }
      have nextSpent : spent+p≤(next.spent:Rat) := by dsimp [next]; simp only [Rat.natCast_add]; grind
      have details := ih (m/2) next nextSpent limit
      have hle := Nat.le_trans (Nat.le_max_right st.need (st.spent+2*h)) (need_grows cs (m/2) next)
      have cut := Rat.natCast_le_natCast.mpr hle
      simp only [Rat.natCast_add,Rat.natCast_mul,Rat.natCast_ofNat] at cut
      change ((gather cs (m/2) next).need:Rat)≤room at limit
      have both := Rat.le_trans cut limit
      change (st.spent:Rat)+2*(h:Rat)≤room at both
      have square : 2*p≤room-spent := by grind
      have e : room-spent-p=room-(spent+p) := by grind
      exact ⟨details.1,details.2.1,square,e ▸ details.2.2⟩

private theorem theta_tests {x t : Nat} (pos : 0<t) (bound : t≤theta x) :
    2*t≤224000+x ∧ 2*t+3*x≤399000 := by
  simp only [theta,unit] at bound
  omega

/-- The checker may freeze any subset of two, three or four pins, in any order.
    Capacities in this statement have the integer quadrature scale 224000. -/
theorem frozen_packing {xs ys : List Rat} {cells : List Cell} {m t : Nat} {n : Rat}
    (incl : InBoxes xs cells) (pos : 0<t) (level : frozen m cells=t)
    (hn : 0≤n ∧ n≤74816) (sq : SquareTail ((t:Rat)-xs.sum) ys) :
    ∃ B, (2*(t:Rat)-224000≤B ∧ 6*B+4*t≤798000 ∧ B+3*t≤448000) ∧
      0≤B ∧ 0≤(t:Rat)-n-B ∧ Packs3 (xs++ys) n B (t-n-B) := by
  let box := gather cells m {}
  let B := (splitPins xs m).1.sum
  unfold frozen at level
  change (if box.l>0 && box.h+max box.need (tick 334)≤min (theta box.l) (theta box.h)
    then min (theta box.l) (theta box.h) else 0)=t at level
  split at level
  · rename_i yes
    simp only [Bool.and_eq_true,decide_eq_true_eq] at yes
    have endcap : box.h+max box.need (tick 334)≤t := level ▸ yes.2
    have e1 := theta_tests pos (show t≤theta box.l by omega)
    have e2 := theta_tests pos (show t≤theta box.h by omega)
    have l1 := Rat.natCast_le_natCast.mpr e1.1
    have l2 := Rat.natCast_le_natCast.mpr e2.2
    have cap1 := Rat.natCast_le_natCast.mpr (show box.h+box.need≤t by omega)
    have cap2 := Rat.natCast_le_natCast.mpr (show box.h+74816≤t by change box.h+max box.need 74816≤t at endcap; omega)
    simp only [Rat.natCast_add,Rat.natCast_mul,Rat.natCast_ofNat] at l1 l2 cap1 cap2
    have bds := gather_bounds incl m ({}:Frozen) (room:=t-box.h) (spent:=0) (by decide)
        (by change (box.need:Rat)≤_; grind)
    change (box.l:Rat)≤(0:Rat)+B ∧ 0+B≤(box.h:Rat) ∧ _ at bds
    have bpos := (Rat.natCast_nonneg : 0≤(box.l:Rat))
    have Cpos : 0≤(t:Rat)-n-B := by grind
    have free : SquareTail ((t:Rat)-B) (splitPins xs m).2 := by
      have mono {r r' : Rat} {l : List Rat} (s : SquareTail r l) (le : r≤r') : SquareTail r' l := by
        induction l generalizing r r' with
        | nil => trivial
        | cons x xs ih => exact ⟨Rat.le_trans s.1 le, ih s.2 (by grind)⟩
      exact mono bds.2.2 (by grind)
    have total := split_sums xs m
    change B+_=xs.sum at total
    have rest := free_square_append free (ys:=ys) (by grind)
    have packed := distribute (xs:=xs) (ys:=ys) (m:=m) (pack_tail hn.1 Cpos (by grind))
    exact ⟨B,by grind,by grind,Cpos,packed⟩
  · omega

theorem published_uniform {ps : List Rat} {n : Rat} (hn : 0≤n ∧ n≤334/1000)
    (ord : ps.Pairwise (fun a b => b≤a)) (pos : ∀ p∈ps, 0≤p)
    (cut : ∀ p∈ps, p≤1/5) (sq : SquareTail (249/448) ps) :
    ∃ B, Refined n n B (249/448-n-B) ∧ Disperses n n B (249/448-n-B) ∧
        Packs3 ps n B (249/448-n-B) := by
  obtain ⟨B,lo,hi,h⟩ := base_packing (A:=n) (V:=25/224) (U:=25/112)
    (by decide +kernel) (by decide +kernel) hn.1 (by grind) (by decide +kernel) (by grind) ord cut sq
  have nonneg := nonnegative_rooms h pos
  have both := common_window (n:=n) (a:=n) (b:=B) (t:=249/448) hn.1 Rat.le_refl (by grind)
    (by grind) (by decide +kernel) (by grind) (by unfold kappa; grind) (by grind) (by decide +kernel)
  exact ⟨B,both.1,both.2,h⟩

theorem refined_spectral_exponents {n a b c : Rat} (h : Refined n a b c) :
    let norm := n+a+4*c+6*b-2*(1-n)
    let target := 4*n+4*c+6*b
    norm+kappa+2*n+2*c+5*b≤target ∧ norm+3*n+3*c+4*b≤target := by
  unfold Refined kappa at *
  grind

theorem frozen_normalized {n t b : Rat} (hn : 0≤n) (hb : 0≤b) (hc : 0≤t-n-b)
    (diag : 2*t-224000≤b) (spectral : 6*b+4*t≤798000) (other : b+3*t≤448000) :
    Refined (n/224000) (n/224000) (b/224000) ((t-n-b)/224000) ∧
    Disperses (n/224000) (n/224000) (b/224000) ((t-n-b)/224000) := by
  have eqn (x : Rat) : 224000*(x/224000)=x := by
    rw [Rat.mul_comm,Rat.div_mul_cancel (by decide : (224000:Rat)≠0)]
  have n' := eqn n
  have b' := eqn b
  have c' := eqn (t-n-b)
  unfold Refined Disperses kappa
  repeat' constructor <;> grind

/-- The extra high-pin rectangle uses the original input and freezes both pins in the first slot. -/
theorem direct_strip_packing {n q r : Rat} {ys : List Rat}
    (hn : 3/8≤n ∧ n≤47/125) (hq : 788/4000≤q ∧ q≤789/4000)
    (hr : 710/4000≤r ∧ r≤711/4000) (sq : SquareTail (477/800-q-r) ys) :
    ∃ B, Refined n (q+r) B (477/800-(q+r)-B) ∧
      Disperses n (q+r) B (477/800-(q+r)-B) ∧
      Packs3 (q::r::ys) (q+r) B (477/800-(q+r)-B) := by
  have raw := Loads.left (p:=q) (Loads.left (p:=r) Loads.nil)
  have load : Loads [q,r] (q+r) 0 0 := by grind
  exact frozen_first load (by grind) (by grind) (by decide) (by decide +kernel) (by grind)
    (by grind) (by decide) (by unfold kappa; grind) (by grind)

theorem raw_direct_envelope {n : Rat} (hn : 1/3≤n ∧ n≤1/2) :
    let t := min (167/284) (1-n)
    PublishedSplit n n (2*t-1) (1-t-n) := by
  unfold PublishedSplit kappa
  grind

theorem common_direct_envelope {n : Rat} (hn : 1/3≤n ∧ n≤1/2) :
    let t := min (153/256) (1-n)
    Refined n n (2*t-1) (1-t-n) ∧ Disperses n n (2*t-1) (1-t-n) := by
  unfold Refined Disperses kappa
  repeat' constructor <;> grind

end ThreeBinSub372RoughChowla1Plus1.AP3
