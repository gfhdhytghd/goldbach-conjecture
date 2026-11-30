import UnconditionalSub916Centered1Plus1.Moments

namespace Sub916
open Std Lean.Grind
attribute [local instance] Semiring.natCast
noncomputable section
local instance eulerDecidable (p : Prop) : Decidable p := Classical.propDecidable p

def bits (p : Nat) (ss : List Factors) := ss.map (fun s => decide (p∈s))
abbrev Column := Nat × List Bool
def code (pr : Factors) (ss : List Factors) : List Column := pr.map (fun p => (p,bits p ss))
def masks (k : Nat) := (tuples [false,true] k).filter (fun bs => bs.count true != 1)
def configs (k : Nat) : Factors → List (List Column)
  | [] => [[]]
  | p::ps => (masks k).flatMap fun bs => (configs k ps).map ((p,bs)::·)

theorem tuples_nodup {α : Type} (rows : List α) (nd : rows.Nodup) (k : Nat) :
    (tuples rows k).Nodup := by
  induction k with
  | zero => simp [tuples]
  | succ k ih =>
    apply List.pairwise_flatMap.mpr
    constructor
    · intro x _; exact ih.map _ (fun _ _ h eq => h (List.cons.inj eq).2)
    · apply nd.imp; intro i j ne x hx y hy
      obtain ⟨t,_,rfl⟩ := List.mem_map.mp hx
      obtain ⟨u,_,rfl⟩ := List.mem_map.mp hy
      exact fun eq => ne (List.cons.inj eq).1

private theorem all_bits (bs : List Bool) : bs∈tuples [false,true] bs.length := by
  induction bs with
  | nil => simp [tuples]
  | cons b bs ih =>
    apply List.mem_flatMap.mpr
    exact ⟨b,by cases b <;> simp,List.mem_map.mpr ⟨_,ih,rfl⟩⟩

private theorem split_one (ss : List Factors) (p : Nat) (h : (bits p ss).count true=1) :
    ∃ as bs s, ss=as++s::bs ∧ p∈s ∧ ∀ q∈as++bs, p∉q := by
  induction ss with
  | nil => simp [bits] at h
  | cons s ss ih =>
    by_cases hp : p∈s
    · have none : true∉bits p ss := by
        apply List.count_eq_zero.mp
        simpa [bits,hp] using h
      refine ⟨[],ss,s,rfl,hp,?_⟩
      intro q hq inc
      exact none (List.mem_map.mpr ⟨q,by simpa using hq,decide_eq_true inc⟩)
    · have tail : (bits p ss).count true=1 := by simpa [bits,hp] using h
      obtain ⟨as,bs,q,rfl,hq,rest⟩ := ih tail
      refine ⟨s::as,bs,q,rfl,hq,?_⟩
      intro j hj; rcases List.mem_cons.mp hj with rfl | hj
      · exact hp
      · exact rest j hj

theorem code_allowed (pr : Factors) (ss : List Factors) (nd : ∀ s∈ss, s.Nodup)
    (hs : ¬Single ss) : code pr ss ∈ configs ss.length pr := by
  induction pr with
  | nil => simp [code,configs]
  | cons p pr ih =>
    have ok : (bits p ss).count true≠1 := by
      intro one
      obtain ⟨as,bs,s,eq,inc,rest⟩ := split_one ss p one
      obtain ⟨pre,post,eq'⟩ := List.append_of_mem inc
      have hnd := nd s (by rw [eq]; simp)
      rw [eq'] at hnd
      have nn := (List.pairwise_middle (R:=(· ≠ ·)) (by grind)).mp hnd
      exact hs ⟨as,bs,s,pre,post,p,eq,eq',(List.nodup_cons.mp nn).1,rest⟩
    have mem := all_bits (bits p ss)
    simp only [bits,List.length_map] at mem
    apply List.mem_flatMap.mpr
    exact ⟨bits p ss,List.mem_filter.mpr ⟨mem,by simpa using ok⟩, List.mem_map.mpr ⟨_,ih,rfl⟩⟩

private theorem restore (pr s : Factors) (nd : pr.Nodup) (sub : s.Sublist pr) :
    pr.filter (fun p => decide (p∈s))=s := by
  induction sub with
  | slnil => rfl
  | @cons s pr p sub ih =>
    obtain ⟨hp,tail⟩ := List.nodup_cons.mp nd
    have no : p∉s := fun h => hp (sub.subset h)
    simp [no,ih tail]
  | @cons_cons s pr p sub ih =>
    obtain ⟨hp,tail⟩ := List.nodup_cons.mp nd
    have same : pr.filter (fun q => decide (q∈p::s))=pr.filter (fun q => decide (q∈s)) := by
      apply List.filter_congr
      intro q hq
      have ne : q≠p := fun e => hp (e ▸ hq)
      simp [ne]
    simp only [List.filter_cons, List.mem_cons_self, decide_true,↓reduceIte,same,ih tail]

theorem code_injective (pr : Factors) (nd : pr.Nodup) (ss ts : List Factors)
    (hss : ∀ s∈ss, s.Sublist pr) (hts : ∀ s∈ts, s.Sublist pr)
    (len : ss.length=ts.length) (matchCode : code pr ss=code pr ts) : ss=ts := by
  induction ss generalizing ts with
  | nil => cases ts <;> simp_all
  | cons a as ih =>
    cases ts with
    | nil => simp at len
    | cons b bs =>
      have same (p : Nat) (hp : p∈pr) : bits p (a::as)=bits p (b::bs) :=
        congrArg Prod.snd (List.map_inj_left.mp matchCode p hp)
      have ab : a=b := by
        rw [← restore pr a nd (hss a (by simp)), ← restore pr b nd (hts b (by simp))]
        apply List.filter_congr
        intro p hp
        exact (List.cons.inj (same p hp)).1
      have tails : code pr as=code pr bs := by
        apply List.map_congr_left; intro p hp
        exact congrArg (Prod.mk p) (List.cons.inj (same p hp)).2
      have tail := ih bs (fun s hs => hss s (by simp [hs]))
        (fun s hs => hts s (by simp [hs])) (by simpa using len) tails
      rw [ab,tail]

variable {K : Type} [Field K]

def productOn {α : Type} (xs : List α) (f : α → K) := (xs.map f).prod
def colMass (a : Nat → K) (v : Column) := (a v.1)^v.2.count true

private theorem product_mul {α : Type} (xs : List α) (a b : α → K) :
    productOn xs (fun s => a s*b s)=productOn xs a*productOn xs b := by
  induction xs with
  | nil => simp [productOn,Semiring.one_mul]
  | cons s ss ih =>
    change a s*b s*productOn ss _ = (a s*productOn ss _)*(b s*productOn ss _)
    rw [ih]; grind

private theorem product_one {α : Type} (xs : List α) : productOn xs (fun _ => (1:K))=1 := by
  induction xs with
  | nil => rfl
  | cons x xs ih => change 1*productOn xs _=1; rw [ih,Semiring.one_mul]

private theorem product_filter (a : Nat → K) (pr s : Factors) :
    productOn pr (fun p => if p∈s then a p else 1)=productOn (pr.filter (fun p => decide (p∈s))) a := by
  induction pr with
  | nil => rfl
  | cons p pr ih =>
    by_cases h : p∈s <;> simp [h,productOn,Semiring.one_mul] at ih ⊢ <;> rw [ih]

theorem code_mass (pr : Factors) (nd : pr.Nodup) (ss : List Factors)
    (sub : ∀ s∈ss, s.Sublist pr) (a : Nat → K) :
    productOn (code pr ss) (colMass a) = productOn ss (fun s => productOn s a) := by
  unfold productOn code colMass
  rw [List.map_map]
  change productOn pr (fun p => (a p)^(bits p ss).count true) = productOn ss (fun s => productOn s a) 
  induction ss with
  | nil => change productOn pr (fun p => (a p)^0)=1; simpa only [Semiring.pow_zero] using product_one (K:=K) pr
  | cons s ss ih =>
    have sep : (fun p => (a p)^(bits p (s::ss)).count true) =
        fun p => (if p∈s then a p else 1)*(a p)^(bits p ss).count true := by
      funext p
      by_cases h : p∈s <;> simp [bits,h,Semiring.pow_succ,Semiring.one_mul] <;> grind
    rw [sep,product_mul,product_filter,restore _ _ nd (sub s (by simp)),
      ih (fun v hv => sub v (by simp [hv]))]
    rfl

theorem factor_configs (pr : Factors) (k : Nat) (a : Nat → K) :
    sumOn (configs k pr) (fun c => productOn c (colMass a)) =
      productOn pr (fun p => sumOn (masks k) (fun bits => (a p)^bits.count true)) := by
  induction pr with
  | nil => simp [configs,productOn,Semiring.add_zero]
  | cons p ps ih =>
    rw [configs,sflat]
    change _ = sumOn (masks k) _ * productOn ps _
    rw [CommSemiring.mul_comm,← smul]
    apply scongr; intro bs _
    rw [smap]
    change sumOn _ (fun c => colMass a (p,bs)*productOn c (colMass a))=_
    rw [smul,ih]; unfold colMass; grind

variable [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]

theorem product_nonneg {α : Type} (xs : List α) (a : α → K) (h : ∀ x∈xs, 0≤a x) :
    0≤productOn xs a := by
  induction xs with
  | nil => change (0:K)≤1; grind
  | cons x xs ih => exact OrderedRing.mul_nonneg (h x (by simp)) (ih (fun j hj => h j (by simp [hj])))

theorem product_mono {α : Type} (xs : List α) (a b : α → K) (h : ∀ x∈xs, 0≤a x ∧ a x≤b x) :
    productOn xs a ≤ productOn xs b := by
  induction xs with
  | nil => exact Std.le_refl _
  | cons x xs ih =>
    have sub := fun j (hj:j∈xs) => h j (List.mem_cons_of_mem x hj)
    have xh := h x (by simp)
    exact Std.le_trans (OrderedRing.mul_le_mul_of_nonneg_left (ih sub) xh.1)
      (OrderedRing.mul_le_mul_of_nonneg_right xh.2 (product_nonneg xs b (fun j hj => Std.le_trans (sub j hj).1 (sub j hj).2)))

theorem subsum {α : Type} [DecidableEq α] (xs ys : List α) (f : α → K)
    (nd : xs.Nodup) (sub : xs⊆ys) (pos : ∀ y∈ys, 0≤f y) :
    sumOn xs f ≤ sumOn ys f := by
  induction xs generalizing ys with
  | nil => simpa using snonneg pos
  | cons x xs ih =>
    obtain ⟨as,bs,rfl⟩ := List.append_of_mem (sub (by simp : x∈x::xs))
    have hn := List.nodup_cons.mp nd
    have rest : xs⊆as++bs := by
      intro i hi
      have mem := sub (List.mem_cons_of_mem x hi)
      have ne : i≠x := fun eq => hn.1 (eq ▸ hi)
      simp_all
    have cap := ih (as++bs) hn.2 rest (fun y hy => pos y (by simp_all; grind))
    simp only [scons,sappend] at *; grind

private theorem tilt_row (z : K) (hz : 1≤z) (s : Factors) (hn : s≠[]) (a : Nat → K)
    (ha : ∀ p, 0≤a p) :
    z*productOn s a ≤ productOn s (fun p => z*a p) := by
  rw [product_mul]
  apply OrderedRing.mul_le_mul_of_nonneg_right _ (product_nonneg s a (fun p _ => ha p))
  cases s with
  | nil => contradiction
  | cons p s =>
    have oned : 1 ≤ productOn s (fun _ => z) := by
      rw [← product_one (K:=K) s]
      exact product_mono s _ _ (fun _ _ => ⟨by grind,hz⟩)
    have := OrderedRing.mul_le_mul_of_nonneg_left oned (show 0≤z by grind)
    change z≤z*productOn s _; grind

/-- Full column Euler majorization. Canonical squarefree rows make the
incidence encoding injective. Repeated moment rows are allowed. -/
theorem euler_tilt (pr : Factors) (rows : List Factors) (k : Nat) (a : Nat → K) (z : K)
    (nd : pr.Nodup) (rowNd : rows.Nodup) (sub : ∀ s∈rows, s.Sublist pr ∧ s≠[])
    (ha : ∀ p, 0≤a p) (hz : 1≤z) :
    z^k * sumOn ((tuples rows k).filter (fun t => decide (¬Single t)))
      (fun t => productOn t (fun s => productOn s a)) ≤
      productOn pr (fun p => sumOn (masks k) (fun bs => (z*a p)^bs.count true)) := by
  let live := (tuples rows k).filter (fun t => decide (¬Single t))
  let w := fun p => z*a p
  have shape (t : List Factors) (ht : t∈live) := tuple_members (List.mem_filter.mp ht).1
  have ok (t : List Factors) (ht : t∈live) : ¬Single t := _root_.of_decide_eq_true (List.mem_filter.mp ht).2
  have canon (t : List Factors) (ht : t∈live) (s : Factors) (hs : s∈t) :=
    (sub s ((shape t ht).2 hs)).1
  have encoded : (live.map (code pr)).Nodup := by
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp_of_mem _ (List.Pairwise.filter _ (tuples_nodup rows rowNd k))
    intro t u ht hu ne eq
    exact ne (code_injective pr nd _ _ (canon t ht) (canon u hu) ((shape t ht).1.trans (shape u hu).1.symm) eq)
  have contained : live.map (code pr) ⊆ configs k pr := by
    intro c hc
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hc
    rw [← (shape t ht).1]
    exact code_allowed pr t (fun s hs => (canon t ht s hs).nodup nd) (ok t ht)
  have cost (t : List Factors) (ht : t∈live) :
      z^k * productOn t (fun s => productOn s a) ≤ productOn (code pr t) (colMass w) := by
    rw [code_mass pr nd t (canon t ht)]
    have cn (ts : List Factors) : productOn ts (fun _ => z)=z^ts.length := by
      induction ts with
      | nil => simp [productOn,Semiring.pow_zero]
      | cons v vs ih =>
        change z*productOn vs _ = z^(vs.length+1)
        rw [ih,Semiring.pow_succ]; grind
    rw [← (shape t ht).1, ← cn, ← product_mul]
    apply product_mono
    intro s hs
    refine ⟨OrderedRing.mul_nonneg (by grind) (product_nonneg s a (fun p _ => ha p)),?_⟩
    exact tilt_row z hz s (sub s ((shape t ht).2 hs)).2 a ha
  rw [← factor_configs pr k w,← smul]
  have rhs := subsum (live.map (code pr)) (configs k pr) (fun c => productOn c (colMass w))
    encoded contained (fun c _ => product_nonneg c _ (fun v _ =>
      pow_pos_or_zero (OrderedRing.mul_nonneg (show 0≤z by grind) (ha v.1)) _))
  rw [smap] at rhs
  exact Std.le_trans (sle cost) rhs

omit [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K] in
theorem products_constant {α : Type} (xs : List α) (v : K) :
    productOn xs (fun _ => v)=v^xs.length := by
  induction xs with
  | nil => simp [productOn,Semiring.pow_zero]
  | cons x xs ih =>
    change v*productOn xs _=v^(xs.length+1)
    rw [ih,Semiring.pow_succ]; grind

theorem tuple_count {α : Type} (xs : List α) (k : Nat) : (tuples xs k).length=xs.length^k := by
  induction k with
  | zero => simp [tuples]
  | succ k ih =>
    simp only [tuples,List.length_flatMap,List.length_map,ih]
    have add (ys : List α) (d : Nat) : (ys.map (fun _ => d)).sum=ys.length*d := by
      induction ys <;> simp [*,Nat.succ_mul,Nat.add_comm]
    simp [add,Nat.pow_succ,Nat.mul_comm]

theorem tuple_period_le (ts : List Factors) (Q : Nat) (h : ∀ s∈ts, s.prod≤Q) :
    rowPeriod ts ≤ Q^ts.length := by
  induction ts with
  | nil => simp [rowPeriod]
  | cons s ts ih =>
    simp only [rowPeriod,List.flatten_cons,List.prod_append_nat,List.length_cons,Nat.pow_succ]
    rw [Nat.mul_comm (Q^ts.length)]
    exact Nat.mul_le_mul (h s (by simp)) (ih (fun r hr => h r (by simp [hr])))

/-- Finite tilted high-moment budget including short, incomplete periods. The
exact power of Q is charged just once per denominator tuple. -/
theorem budget_euler (pr : Factors) (rows : List Factors) (k count Q : Nat) (a : Nat → K) (z C : K)
    (nd : pr.Nodup) (rowNd : rows.Nodup)
    (primePositive : ∀ p∈pr, 0<p) (shape : ∀ s∈rows, s.Sublist pr ∧ s≠[] ∧ s.prod≤Q)
    (ha : ∀ p, 0≤a p) (small : ∀ s∈rows, productOn s a≤1) (hz : 1≤z) (hc : 0≤C) :
    z^k*momentBudget rows (fun s => C*productOn s a) count k ≤
      z^k*((rows.length^k:Nat):K)*((Q^k:Nat):K)*C^k +
      (count:K)*C^k*productOn pr (fun p => sumOn (masks k) (fun bs => (z*a p)^bs.count true)) := by
  let ts := tuples rows k
  let term := fun t : List Factors => productOn t (fun s => productOn s a)
  let live := ts.filter (fun t => decide (¬Single t))
  let remCost : K := ((Q^k:Nat):K)*C^k
  have remPos : 0≤remCost := OrderedRing.mul_nonneg OrderedRing.natCast_nonneg (pow_pos_or_zero hc k)
  have Apos : 0≤(count:K)*C^k := OrderedRing.mul_nonneg OrderedRing.natCast_nonneg (pow_pos_or_zero hc k)
  have termPos (t : List Factors) : 0≤term t :=
    product_nonneg t _ (fun s _ => product_nonneg s a (fun p _ => ha p))
  have one (t : List Factors) (ht : t∈ts) :
      envelope (fun s => C*productOn s a) count t ≤ remCost +
        ((count:K)*C^k)*(if ¬Single t then term t else 0) := by
    obtain ⟨len,sub⟩ := tuple_members ht
    have R : productOn t (fun s => C*productOn s a)=C^k*term t := by
      rw [product_mul,products_constant,len]
    unfold envelope
    change _ * productOn t _ ≤ _
    rw [R]
    by_cases sing : Single t
    · simp only [sing,not_true_eq_false,↓reduceIte,Semiring.mul_zero,Semiring.add_zero]
      have period := tuple_period_le t Q (fun s hs => (shape s (sub hs)).2.2)
      rw [len] at period
      have nz (rs : List Nat) (h : ∀ p∈rs, 0<p) : 0<rs.prod := by
        induction rs with
        | nil => decide
        | cons p ps ih => exact Nat.mul_pos (h p (by simp)) (ih (fun j hj => h j (by simp [hj])))
      -- If a modulus is zero, count % 0 is count. Actual prime lists are positive.
      have perPos : 0 < rowPeriod t := by
        apply nz; intro p hp
        exact primePositive p ((List.mem_flatten.mp hp).elim (fun s h =>
          (shape s (sub h.1)).1.subset h.2))
      have rem₁ := OrderedRing.natCast_le_natCast_of_le (R:=K) _ _
        (Nat.le_trans (Nat.le_of_lt (Nat.mod_lt count perPos)) period)
      have lim : term t≤1 := by
        rw [← product_one (K:=K) t]
        exact product_mono t _ _ (fun s hs => ⟨product_nonneg s a (fun p _ => ha p),small s (sub hs)⟩)
      have cmp := OrderedRing.mul_le_mul_of_nonneg_left lim (pow_pos_or_zero hc k)
      apply Std.le_trans (OrderedRing.mul_le_mul_of_nonneg_left cmp OrderedRing.natCast_nonneg)
      unfold remCost
      have := OrderedRing.mul_le_mul_of_nonneg_right rem₁ (pow_pos_or_zero hc k)
      grind
    · simp only [sing,not_false_eq_true,↓reduceIte]; grind
  have raw := sle one
  rw [sadd,sconst,smul,← sfilter] at raw
  change momentBudget _ _ count k ≤ (ts.length:K)*remCost+(count:K)*C^k*sumOn live term at raw
  have scaled := OrderedRing.mul_le_mul_of_nonneg_left raw (pow_pos_or_zero (show 0≤z by grind) k)
  have euler := euler_tilt pr rows k a z nd rowNd (fun s hs => ⟨(shape s hs).1,(shape s hs).2.1⟩) ha hz
  change z^k*sumOn live term≤_ at euler
  have tilted := OrderedRing.mul_le_mul_of_nonneg_left euler Apos
  have len : ts.length=rows.length^k := tuple_count rows k
  rw [len] at scaled
  dsimp [remCost] at scaled
  grind

end
end Sub916
