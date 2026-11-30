import ThreeBinSub372RoughChowla1Plus1.Prefix

namespace ThreeBinSub372RoughChowla1Plus1.AP3

set_option maxHeartbeats 2000000

/-- Capacities and prime exponents are measured in thousandths. -/
def Region (n t A B : Rat) :=
  0≤A ∧ 0≤B ∧ A+B≤t ∧ A≤n ∧ 2*t-1000+2*(n-A)≤B ∧
    96*B+64*t+32*(n-A)≤57000 ∧ B+3*t+2*(n-A)≤2000

theorem normalize_region {n t A B : Rat} (h : Region n t A B) :
    Refined (n/1000) (A/1000) (B/1000) ((t-A-B)/1000) ∧
    Disperses (n/1000) (A/1000) (B/1000) ((t-A-B)/1000) := by
  have eqn (x : Rat) : 1000*(x/1000)=x := by
    rw [Rat.mul_comm, Rat.div_mul_cancel (by decide : (1000:Rat)≠0)]
  have h1 := eqn n
  have h2 := eqn t
  have h3 := eqn A
  have h4 := eqn B
  have h5 := eqn (t-A-B)
  unfold Region at h
  unfold Refined Disperses kappa
  repeat' constructor <;> grind

def Accepts (xs : List Rat) (n t : Rat) :=
  ∃ A B, Region n t A B ∧ Packs3 xs A B (t-A-B)

inductive InBoxes : List Rat → List Cell → Prop where
  | nil : InBoxes [] []
  | cons {p : Rat} {cell : Cell} {ps cs} : (cell.1:Rat)≤p ∧ p≤(cell.2:Rat) →
      InBoxes ps cs → InBoxes (p::ps) (cell::cs)

def Bounds (s : LoadsBox) (a b c : Rat) :=
  (s.a:Rat)≤a ∧ a≤(s.A:Rat) ∧ (s.b:Rat)≤b ∧ b≤(s.B:Rat) ∧
    (s.c:Rat)≤c ∧ c≤(s.C:Rat)

theorem placed_loads {xs cells} (incl : InBoxes xs cells) (code : Nat) :
    ∃ a b c, Loads xs a b c ∧ Bounds (placed cells code) a b c := by
  induction incl generalizing code with
  | nil => exact ⟨0,0,0,.nil,by simp [placed,Bounds]⟩
  | @cons p cell ps cs inCell _ ih =>
    rcases cell with ⟨l,h⟩
    obtain ⟨a,b,c,load,bd⟩ := ih (code/3)
    dsimp only at inCell
    unfold Bounds at bd ⊢
    simp only [placed]
    split
    · exact ⟨_,_,_,.left load,by simp only [Rat.natCast_add]; grind⟩
    · exact ⟨_,_,_,.mid load,by simp only [Rat.natCast_add]; grind⟩
    · exact ⟨_,_,_,.right load,by simp only [Rat.natCast_add]; grind⟩

private theorem empty_first {xs : List Rat} {b c : Rat} (h : Packs xs b c) : Packs3 xs 0 b c := by
  induction h with
  | nil hb hc => exact .nil (by decide) hb hc
  | left _ ih => exact .middle ih
  | right _ ih => exact .last ih

theorem nonnegative_rooms {xs : List Rat} {a b c : Rat} (h : Packs3 xs a b c)
    (pos : ∀ p ∈ xs, 0≤p) : 0≤a ∧ 0≤b ∧ 0≤c := by
  induction h with
  | nil a b c => exact ⟨a,b,c⟩
  | first _ ih | middle _ ih | last _ ih =>
    have x := pos _ List.mem_cons_self
    have y := ih (fun p hp => pos p (List.mem_cons_of_mem _ hp))
    grind

def Edges (t v u : Nat) :=
  2*(t:Rat)-1000=(v:Rat) ∧ v≤u ∧ 96*(u:Rat)+64*(t:Rat)≤57000 ∧ (u:Rat)+3*(t:Rat)≤2000

private theorem step_at_full {xs : List Rat} {n : Rat} {t v u : Nat} (edges : Edges t v u)
    (pos : ∀ p ∈ xs, 0≤p)
    (h : ∃ B : Rat, (v:Rat)≤B ∧ B≤(u:Rat) ∧ Packs3 xs n B (t-n-B)) :
    Accepts xs n t := by
  obtain ⟨B,lo,hi,p⟩ := h
  have := nonnegative_rooms p pos
  exact ⟨n,B,by unfold Edges at edges; unfold Region; grind,p⟩

private theorem liftLe {a b : Nat} (h : a≤b) : (a:Rat)≤(b:Rat) := Rat.natCast_le_natCast.mpr h
private theorem maxCast (x y : Nat) : ((max x y : Nat):Rat)=max (x:Rat) (y:Rat) := by
  cases Nat.le_total x y with
  | inl h => rw [Nat.max_eq_right h]; have := liftLe h; grind
  | inr h => rw [Nat.max_eq_left h]; have := liftLe h; grind

theorem safe_mode {t v u l h : Nat} {mode : Mode} {s : LoadsBox} {a b c n : Rat}
    {xs ys : List Rat} (test : safe t v u l h s mode = true) (edges : Edges t v u)
    (load : Loads xs a b c) (bd : Bounds s a b c) (sq : SquareTail (t-a-b-c) ys)
    (lo : (l:Rat)≤n) (hi : n≤(h:Rat)) (pos : ∀ p ∈ xs++ys, 0≤p)
    (small : mode=.growMiddle ∨ mode=.growLast → ∀ p ∈ ys, p≤(u:Rat)-(v:Rat)) :
    Accepts (xs++ys) n t := by
  have order := liftLe edges.2.1
  have ha : 0≤a := Rat.le_trans Rat.natCast_nonneg bd.1
  have hb : 0≤b := Rat.le_trans Rat.natCast_nonneg bd.2.2.1
  have hc : 0≤c := Rat.le_trans Rat.natCast_nonneg bd.2.2.2.2.1
  unfold Bounds at bd
  cases mode with
  | middle =>
    simp only [safe,Bool.and_eq_true,decide_eq_true_eq] at test
    obtain ⟨⟨⟨a1,a2⟩,a3⟩,a4⟩ := test
    have x := liftLe a1; have y := liftLe a2; have z := liftLe a3; have w := liftLe a4
    simp only [Rat.natCast_add] at y
    exact step_at_full edges pos (frozen_prefix load (by grind) (by grind) (by grind) sq)
  | growMiddle =>
    simp only [safe,Bool.and_eq_true,decide_eq_true_eq] at test
    obtain ⟨⟨a1,a2⟩,a3⟩ := test
    have x := liftLe a1; have y := liftLe a2; have z := liftLe a3
    simp only [Rat.natCast_add] at y
    exact step_at_full edges pos (small_prefix load (by grind) order (by grind) (by grind) sq (small (.inl rfl)))
  | last =>
    simp only [safe,Bool.and_eq_true,decide_eq_true_eq] at test
    obtain ⟨⟨a1,a2⟩,a3⟩ := test
    have x := liftLe a1; have y := liftLe a2; have z := liftLe a3
    simp only [Rat.natCast_add,maxCast] at y z
    exact step_at_full edges pos (frozen_last load (by grind) (by grind) (by grind) sq)
  | growLast =>
    simp only [safe,Bool.and_eq_true,decide_eq_true_eq] at test
    obtain ⟨⟨a1,a2⟩,a3⟩ := test
    have x := liftLe a1; have y := liftLe a2; have z := liftLe a3
    simp only [Rat.natCast_add] at y
    exact step_at_full edges pos (growing_last load (by grind) (by grind) (by grind) order sq (small (.inr rfl)))
  | first =>
    simp only [safe,Bool.and_eq_true,decide_eq_true_eq] at test
    obtain ⟨⟨⟨a1,a2⟩,a3⟩,a4⟩ := test
    have x := liftLe a1; have y := liftLe a2; have z := liftLe a3; have w := liftLe a4
    let d := h-s.a
    have dd : h≤s.a+d := by dsimp [d]; omega
    have dd' := liftLe dd
    simp only [Rat.natCast_add] at dd'
    let B := max s.B (v+2*d)
    change ((s.A+B+s.C:Nat):Rat)≤_ at y
    change ((96*B+64*t+32*d:Nat):Rat)≤_ at z
    change ((B+3*t+2*d:Nat):Rat)≤_ at w
    have bl := liftLe (Nat.le_max_left s.B (v+2*d))
    have br := liftLe (Nat.le_max_right s.B (v+2*d))
    change (s.B:Rat)≤(B:Rat) at bl
    change ((v+2*d:Nat):Rat)≤(B:Rat) at br
    simp only [Rat.natCast_add,Rat.natCast_mul,Rat.natCast_ofNat] at y z w br
    have reg : Region n t a B := by unfold Region; obtain ⟨_,_,_,_⟩ := edges; grind
    have room : SquareTail (((B:Rat)-b)+((t:Rat)-a-B-c)) ys := by grind
    have tail := empty_first (pack_tail (by grind : 0≤(B:Rat)-b)
       (by grind : 0≤(t:Rat)-a-B-c) room)
    exact ⟨a,B,reg,prepend_loads load (by grind)⟩

theorem loads_sum {xs : List Rat} {a b c : Rat} (load : Loads xs a b c) :
    xs.sum=a+b+c := by
  induction load with
  | nil => simp only [List.sum_nil,Rat.add_zero]
  | left _ ih | mid _ ih | right _ ih => simp only [List.sum_cons]; grind

theorem marked {t v u l h i : Nat} {s : LoadsBox} {mode : Mode}
    (hit : (mark t v u s mode l h).testBit i=true) :
    safe t v u l h s mode=true ∧ l≤i ∧ i+1≤h := by
  unfold mark at hit
  split at hit
  case isTrue h =>
    simp only [Bool.and_eq_true,decide_eq_true_eq] at h
    have h' := (unitMask_iff _ _ _).1 hit
    exact ⟨h.2,h'.1,by omega⟩
  case isFalse => simp at hit

theorem chosen_sound {t v u i count codes : Nat} {soft : Bool} {cells : List Cell}
    {xs ys : List Rat} {n : Rat} (edge : Edges t v u) (coverOK : hits (chosenCover t v u soft cells count codes))
    (incl : InBoxes xs cells) (sq : SquareTail ((t:Rat)-xs.sum) ys)
    (il : (i:Rat)≤n) (ih : n≤((i+1:Nat):Rat)) (upper : i<334)
    (pos : ∀ p ∈ xs++ys, 0≤p)
    (limit : soft=true → ∀ p ∈ ys, p≤(u:Rat)-(v:Rat)) : Accepts (xs++ys) n t := by
  have eq : chosenCover t v u soft cells count codes &&& unitMask 0 334 = unitMask 0 334 :=
    beq_iff_eq.mp coverOK
  have hit := mask_covers_interval eq (Nat.zero_le i) upper
  unfold chosenCover at hit
  rcases fold_or_member hit with no | ⟨k,_,ok⟩
  · simp at no
  let s := placed cells ((codes >>> (10*k))%1024)
  obtain ⟨a,b,c,load,bd⟩ := placed_loads incl ((codes >>> (10*k))%1024)
  change (reaches t v u soft s).testBit i=true at ok
  have leaf {mode l h} (hit : (mark t v u s mode l h).testBit i=true)
      (small : mode=.growMiddle ∨ mode=.growLast → ∀ p ∈ ys, p≤(u:Rat)-(v:Rat)) :
      Accepts (xs++ys) n t := by
    obtain ⟨sf,hl,hh⟩ := marked hit
    have lo := liftLe hl
    have hi := liftLe hh
    have eq := loads_sum load
    exact safe_mode sf edge load bd (by grind) (by grind) (by grind) pos small
  cases soft <;> simp only [reaches,Bool.false_eq_true,ite_false,ite_true,Nat.testBit_or,
      Bool.or_eq_true] at ok
  · rcases ok with (((hm|no)|hl)|no)|hf
    · exact leaf hm (by simp)
    · simp at no
    · exact leaf hl (by simp)
    · simp at no
    · exact leaf hf (by simp)
  · rcases ok with (((hm|gm)|hl)|gl)|hf
    · exact leaf hm (by simp)
    · exact leaf gm (fun _ => limit rfl)
    · exact leaf hl (by simp)
    · exact leaf gl (fun _ => limit rfl)
    · exact leaf hf (by simp)

def power (upper : Bool) (j : Nat) : Nat := if (j%2==1)==upper then 3 else 2

def SieveTail (upper : Bool) : Nat → Rat → Rat → List Rat → Prop
  | _,_,_,[] => True
  | j,room,cap,p::ys => 0≤p ∧ p≤cap ∧ (power upper j:Rat)*p≤room ∧
      SieveTail upper (j+1) (room-p) p ys

theorem tail_square {up j room cap ys} (h : SieveTail up j room cap ys) : SquareTail room ys := by
  induction ys generalizing j room cap with
  | nil => trivial
  | cons p ps ih =>
    obtain ⟨hp,_,bound,rest⟩ := h
    exact ⟨by unfold power at bound; split at bound <;> simp only [Rat.natCast_ofNat] at bound <;> grind,ih rest⟩

theorem tail_cap {up j room cap ys} (h : SieveTail up j room cap ys) : ∀ p∈ys, p≤cap := by
  induction ys generalizing j room cap with
  | nil => simp
  | cons p ps ih =>
    obtain ⟨_,first,_,rest⟩ := h
    intro q hq
    rcases List.mem_cons.mp hq with rfl|inTail
    · exact first
    · exact Rat.le_trans (ih rest _ inTail) first

theorem tail_weaken {up j room cap cap' ys} (h : SieveTail up j room cap ys) (b : cap≤cap') :
    SieveTail up j room cap' ys := by
  cases ys with
  | nil => trivial
  | cons p ps => exact ⟨h.1,Rat.le_trans h.2.1 b,h.2.2⟩

private theorem grid_steps {w k : Nat} {p : Rat} (lo : (w:Rat)<p) (hi : p≤((w+4*k:Nat):Rat)) :
    ∃ i<k, ((w+4*i:Nat):Rat)≤p ∧ p≤((w+4*i+4:Nat):Rat) := by
  induction k with
  | zero => simp at hi; grind
  | succ k ih =>
    by_cases mid : p≤((w+4*k:Nat):Rat)
    · obtain ⟨i,small,h⟩ := ih mid
      exact ⟨i,by omega,h⟩
    · refine ⟨k,by omega,by grind,?_⟩
      simpa only [Nat.mul_succ,Nat.add_assoc] using hi

private theorem grid_child {w top : Nat} {p : Rat} (lo : (w:Rat)<p) (hi : p≤(top:Rat)) :
    ∃ i<(top-w+3)/4, ((w+4*i:Nat):Rat)≤p ∧ p≤((min top (w+4*i+4):Nat):Rat) := by
  have reach := liftLe (show top≤w+4*((top-w+3)/4) by omega)
  obtain ⟨i,b,l,h⟩ := grid_steps lo (Rat.le_trans hi reach)
  refine ⟨i,b,l,?_⟩
  rcases Nat.le_total top (w+4*i+4) with a|a
  · rwa [Nat.min_eq_left a]
  · rwa [Nat.min_eq_right a]

private theorem fold_child {f : Nat → Nat → Option Nat} {idx : List Nat} {start finish : Nat}
    (ok : idx.foldlM f start=some finish) : ∀ i∈idx, ∃ a b, f a i=some b := by
  induction idx generalizing start with
  | nil => simp
  | cons k ks ih =>
    simp only [List.foldlM_cons] at ok
    cases h : f start k with
    | none => simp [h] at ok
    | some next =>
      simp [h] at ok
      intro i mem
      rcases List.mem_cons.mp mem with rfl|mem
      · exact ⟨start,next,h⟩
      · exact ih ok i mem

private theorem head_top {t spent j largest : Nat} {up : Bool} {p sum : Rat}
    (limit : p≤(largest:Rat)) (spentLo : (spent:Rat)≤sum)
    (budget : (power up j:Rat)*p ≤ (t:Rat)-sum) :
    p≤((min largest ((t-spent+power up j-1)/power up j):Nat):Rat) := by
  let f := power up j
  have fCases : f=2 ∨ f=3 := by unfold f power; split <;> simp
  have ceil : t≤spent+f*((t-spent+f-1)/f) := by rcases fCases with h|h <;> rw [h] <;> omega
  have cast := liftLe ceil
  simp only [Rat.natCast_add,Rat.natCast_mul] at cast
  change (f:Rat)*p ≤ _ at budget
  change p≤((min largest ((t-spent+f-1)/f):Nat):Rat)
  cases Nat.le_total largest ((t-spent+f-1)/f) with
  | inl h => rw [Nat.min_eq_left h]; exact limit
  | inr h =>
    rw [Nat.min_eq_right h]
    have done' {q : Nat} (hf : f=q) : p≤(((t-spent+q-1)/q:Nat):Rat) := by
      rw [hf] at cast budget
      rcases fCases with h2|h3 <;> have eq : q=2 ∨ q=3 := by omega
      all_goals rcases eq with rfl|rfl <;> simp only [Rat.natCast_ofNat] at * <;> grind
    rcases fCases with q|q
    · simpa only [q] using done' q
    · simpa only [q] using done' q

private theorem append_cell {xs : List Rat} {cells : List Cell} {p : Rat} {l h : Nat}
    (b : InBoxes xs cells) (hl : (l:Rat)≤p) (hh : p≤(h:Rat)) :
    InBoxes (xs++[p]) (cells++[(l,h)]) := by
  induction b with
  | nil => exact .cons ⟨hl,hh⟩ .nil
  | cons e _ ih => exact .cons e ih

private theorem replay_sound {t v u : Nat} {up : Bool} (edges : Edges t v u)
    {i : Nat} {n : Rat} (il : (i:Rat)≤n) (ih : n≤((i+1:Nat):Rat)) (grid : i<334) :
    ∀ {fuel cells largest spent j stream out xs ys},
    replay t v u up fuel cells largest spent j stream=some out →
    InBoxes xs cells → (spent:Rat)≤xs.sum →
    SieveTail up j ((t:Rat)-xs.sum) (largest:Rat) ys →
    (∀ p∈xs++ys, 0≤p) → Accepts (xs++ys) n t := by
  intro fuel
  induction fuel with
  | zero | succ fuel rec =>
    all_goals
      intro cells largest spent j stream out xs ys ok incl spentLo rules pos
      let soft := stream%2==1
      let count := stream/2%64
      let codes := stream >>> 7
      let rest := codes >>> (10*count)
      let w := u-v
      let top := min largest ((t-spent+power up j-1)/power up j)
      have word : ((w:Nat):Rat)=(u:Rat)-(v:Rat) := by
        have eq := liftLe edges.2.1
        have e : w+v=u := Nat.sub_add_cancel edges.2.1
        have c := congrArg (fun k : Nat => (k:Rat)) e
        simp only [Rat.natCast_add] at c
        grind
      rw [replay] at ok
      change (if !hits (chosenCover t v u soft cells count codes) then none else _) = some out at ok
      split at ok
      · contradiction
      rename_i coverage
      have hit : hits (chosenCover t v u soft cells count codes) := by simpa using coverage
      have done_ := chosen_sound edges hit incl (tail_square rules) il ih grid pos
      by_cases sm : soft=false
      · exact done_ (by simp [sm])
      have softTrue : soft=true := Bool.eq_true_of_ne_false sm
      by_cases small : ∀ p∈ys, p≤(w:Rat)
      · exact done_ (fun _ p hp => word ▸ small p hp)
      cases ys with
      | nil => simp at small
      | cons p ps =>
        obtain ⟨hp,limit,rule,tail⟩ := rules
        have high : (w:Rat)<p := by
          have all := tail_cap tail
          apply Classical.byContradiction
          intro no
          apply small
          intro z m
          rcases List.mem_cons.mp m with rfl|m
          · grind
          · have zle := all z m; grind
        have upper := head_top limit spentLo rule
        change p≤(top:Rat) at upper
        have gap : ¬top≤w := fun b => (Rat.not_lt.mpr (Rat.le_trans upper (liftLe b))) high
        simp only [Bool.not_eq_true',show (stream % 2 == 1)=true from softTrue,
          Bool.true_eq_false,ite_false] at ok
        change (if top≤w then _ else _) = some out at ok
        rw [if_neg gap] at ok
        first
        | contradiction
        | obtain ⟨k,ks,low,high'⟩ := grid_child high upper
          let l := w+4*k
          let h := min top (l+4)
          have mem : k∈List.range ((top-w+3)/4) := List.mem_range.mpr ks
          obtain ⟨st,en,child⟩ := fold_child ok k mem
          have inChild := append_cell incl low high'
          have newSpent : ((spent+l:Nat):Rat)≤(xs++[p]).sum := by
            simp only [Rat.natCast_add,List.sum_append,List.sum_cons,List.sum_nil,Rat.add_zero]
            change (l:Rat)≤p at low
            grind
          have next : SieveTail up (j+1) ((t:Rat)-(xs++[p]).sum) (h:Rat) ps := by
            have eq : (t:Rat)-(xs++[p]).sum=(t:Rat)-xs.sum-p := by
              simp only [List.sum_append,List.sum_cons,List.sum_nil,Rat.add_zero]; grind
            rw [eq]
            exact tail_weaken tail high'
          have rem := rec child inChild newSpent next (by simpa only [List.append_assoc,List.singleton_append] using pos)
          simpa only [List.append_assoc,List.singleton_append] using rem

private theorem box_lower {xs cells} (h : InBoxes xs cells) :
    (((cells.map Prod.fst).sum:Nat):Rat)≤xs.sum ∧ ∀ p∈xs, 0≤p := by
  induction h with
  | nil => exact ⟨by decide,by simp⟩
  | @cons p cell ps cs inCell _ ih =>
    have lo := inCell.1
    have nonneg : 0≤p := Rat.le_trans Rat.natCast_nonneg lo
    constructor
    · simp only [List.map_cons,List.sum_cons,Rat.natCast_add]; grind
    · intro q mem
      rcases List.mem_cons.mp mem with rfl|m
      · exact nonneg
      · exact ih.2 _ m

theorem certified_packing {t d j stream : Nat} {xs ys : List Rat} {cells : List Cell}
    {up : Bool} {n : Rat} (cert : certified t cells d up stream)
    (incl : InBoxes xs cells) (rules : SieveTail up 1 ((t:Rat)-xs.sum) (d:Rat) ys)
    (lo : (j:Rat)≤n) (hi : n≤((j+1:Nat):Rat)) (grid : j<334) :
    ∃ A B, Region n t A B ∧ Packs3 (xs++ys) A B (t-A-B) := by
  simp only [certified,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at cert
  obtain ⟨⟨low,high,order⟩,checked⟩ := cert
  let v := 2*t-1000
  let u := uBound t
  have e1 : v+1000=2*t := by dsimp [v]; omega
  have e2 : 96*u+64*t≤57000 ∧ u+3*t≤2000 := by dsimp [u,uBound]; omega
  have cast1 := congrArg (fun k : Nat => (k:Rat)) e1
  have cast2 := liftLe e2.1
  have cast3 := liftLe e2.2
  simp only [Rat.natCast_add,Rat.natCast_mul,Rat.natCast_ofNat] at cast1 cast2 cast3
  have edge : Edges t v u := ⟨by grind,order,cast2,cast3⟩
  have b := box_lower incl
  apply replay_sound edge lo hi grid checked incl b.1 rules
  intro p hp
  rcases List.mem_append.mp hp with hp|hp
  · exact b.2 _ hp
  · clear checked
    have positive {j room cap ps} (h : SieveTail up j room cap ps) : ∀ q∈ps, 0≤q := by
      induction ps generalizing j room cap with
      | nil => simp
      | cons a as ih =>
        intro q hq
        rcases List.mem_cons.mp hq with rfl|hq
        · exact h.1
        · exact ih h.2.2.2 _ hq
    exact positive rules p hp

end ThreeBinSub372RoughChowla1Plus1.AP3
