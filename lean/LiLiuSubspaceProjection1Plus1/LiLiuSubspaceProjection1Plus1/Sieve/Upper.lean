import LiLiuSubspaceProjection1Plus1.Sieve.Periods

namespace Window.Sieve
open Mask

def AllLocal (N : Nat) (s : List Site) := ∀ p∈s,
  p.g=((if p.prime ∣ N then 1 else 2 : Nat):Rat)/p.prime

theorem local_product (N : Nat) (d : Mask s) (h : AllLocal N s) :
    d.g*(d.value:Rat)=(multiplicity N d:Rat) := by
  induction d with
  | nil => simp [g,value,multiplicity]
  | @bit p s b d ih =>
    have tail := ih (fun x hx => h x (by simp [hx]))
    have atP := h p (by simp)
    have pos := p.isPrime.1
    have pPos : (0:Rat)<p.prime := by exact_mod_cast (show 0<p.prime by omega)
    have cancel := Rat.div_mul_cancel (a:=((if p.prime ∣ N then 1 else 2:Nat):Rat))
      (b:=(p.prime:Rat)) (Rat.ne_of_gt pPos)
    cases b <;> simp [g,value,multiplicity,Rat.natCast_mul,atP] <;> grind

def flags (N : Nat) : (s : List Site) → Nat→Mask s
  | [],_ => .nil
  | p::s,n => .bit (hit N p.prime n) (flags N s n)

private theorem incidence (N n : Nat) (d : Mask s) :
    inc d (flags N s n)=(if matchMask N d n then 1 else 0) := by
  induction d with
  | nil => rfl
  | @bit p s b d ih => cases b <;> cases h : hit N p.prime n <;>
      simp [flags,inc,matchMask,h,ih]

private theorem commonInc (k d e : Mask s) : inc d k * inc e k=inc (join d e) k := by
  induction d with
  | nil => cases e; cases k; decide +kernel
  | bit a d ih =>
    cases e with | bit b e =>
      cases k with | bit c k =>
        cases a <;> cases b <;> cases c <;> simp [inc,join,ih]

private theorem count_ind {X : Type} (xs : List X) (test : X→Bool) :
    totalOn xs (fun x => if test x then (1:Rat) else 0)=(xs.countP test:Rat) := by
  induction xs with
  | nil => rfl
  | cons a l ih =>
    change (if test a then 1 else 0)+totalOn l _=_
    cases h : test a <;> simp [h,ih,Lean.Grind.Semiring.natCast_succ] <;> grind

private theorem interchange {X : Type} (xs : List X) (s : List Site) (f : X→Mask s→Rat) :
    totalOn xs (fun x => total s (f x)) = total s (fun d => totalOn xs (fun x => f x d)) := by
  induction xs with
  | nil => simp [totalOn,total_zero]
  | cons a xs ih =>
    change total s (f a)+totalOn xs (fun x => total s (f x)) =
      total s (fun d => f a d+totalOn xs (fun x => f x d))
    rw [ih,total_add]

private def active (D : Nat) (d : Mask s) : Rat := if d.value≤D then d.value else 0

def masks : (s : List Site) → List (Mask s)
  | [] => [.nil]
  | _::s => (masks s).map (bit false) ++ (masks s).map (bit true)

private theorem mask_sum (s : List Site) (f : Mask s→Rat) : total s f=totalOn (masks s) f := by
  induction s with
  | nil => simp [totalOn,masks,total,List.sum_cons,List.sum_nil]; grind
  | cons p s ih =>
    simp only [total,masks,List.map_append,List.sum_append,List.map_map,Function.comp_def,totalOn] at *
    rw [ih,ih]

private theorem masks_distinct (s : List Site) : (masks s).Nodup := by
  induction s with
  | nil => simp [masks]
  | cons p s ih =>
    apply List.pairwise_append.mpr
    refine ⟨ih.map _ (by intro a b ab contra; exact ab (by simpa using contra)),
            ih.map _ (by intro a b ab contra; exact ab (by simpa using contra)),?_⟩
    intro x hx y hy
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hx
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hy
    simp

private theorem sum_filter {X : Type} (xs : List X) (f : X→Rat) (b : X→Bool) :
    totalOn xs (fun x => if b x then f x else 0)=totalOn (xs.filter b) f := by
  induction xs with
  | nil => simp [totalOn]
  | cons x xs ih => cases h : b x <;> simp [totalOn,h,List.sum_cons] at * <;> grind

theorem total_active (D : Nat) (s : List Site) (hs : DistinctPrimes s) :
    total s (active D)≤(D:Rat)^2 := by
  let xs := (masks s).filter (fun d => decide (d.value≤D))
  have nd : xs.Nodup := List.filter_sublist.nodup (masks_distinct s)
  have vd : (xs.map value).Nodup := nd.map _ (by
    intro a b neq eq
    have ha := flags_of_value a hs
    have hb := flags_of_value b hs
    exact neq (ha.symm.trans ((congrArg (divisorFlags s) eq).trans hb)))
  have subset : xs.map value ⊆ List.range' 1 D := by
    intro v hv
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hv
    have al : a.value≤D := by simpa [xs] using (List.mem_filter.mp ha).2
    have ap := value_pos a
    exact List.mem_range'_1.mpr ⟨by omega,by omega⟩
  have card := vd.length_le_of_subset subset
  simp only [List.length_map,List.length_range'] at card
  have bd (l : List (Mask s)) (bounds : ∀ a∈l, a.value≤D) :
      totalOn l (fun d => (d.value:Rat))≤(l.length:Rat)*D := by
    induction l with
    | nil => simp [totalOn]
    | cons a l ih =>
      have hv : (a.value:Rat)≤D := by exact_mod_cast bounds a (by simp)
      have tail := ih (fun x hx => bounds x (by simp [hx]))
      change (a.value:Rat)+totalOn l _≤_
      simp [Lean.Grind.Semiring.natCast_succ]; grind
  rw [mask_sum]
  change totalOn (masks s) (fun d => if d.value≤D then (d.value:Rat) else 0)≤_
  have fil := sum_filter (masks s) (fun d => (d.value:Rat)) (fun d => decide (d.value≤D))
  simp only [decide_eq_true_eq] at fil
  rw [fil]
  have hi := bd xs (fun a ha => by simpa [xs] using (List.mem_filter.mp ha).2)
  have bound : (xs.length:Rat)≤D := by exact_mod_cast card
  have := Rat.mul_le_mul_of_nonneg_right bound (show 0≤(D:Rat) by exact_mod_cast Nat.zero_le D)
  change totalOn xs _≤_; grind

private theorem abs_product (x y : Rat) : (x*y).abs=x.abs*y.abs := by
  rcases Rat.le_total (a:=0) (b:=x) with hx | hx <;> rcases Rat.le_total (a:=0) (b:=y) with hy | hy
  · rw [Rat.abs_of_nonneg hx,Rat.abs_of_nonneg hy,Rat.abs_of_nonneg (Rat.mul_nonneg hx hy)]
  · have := Rat.mul_nonneg hx (show 0≤ -y by grind)
    rw [Rat.abs_of_nonneg hx,Rat.abs_of_nonpos hy,Rat.abs_of_nonpos (by grind)]; grind
  · have := Rat.mul_nonneg (show 0≤ -x by grind) hy
    rw [Rat.abs_of_nonpos hx,Rat.abs_of_nonneg hy,Rat.abs_of_nonpos (by grind)]; grind
  · have := Rat.mul_nonneg (show 0≤ -x by grind) (show 0≤ -y by grind)
    rw [Rat.abs_of_nonpos hx,Rat.abs_of_nonpos hy,Rat.abs_of_nonneg (by grind)]; grind

private theorem one_error (M N D : Nat) (d e : Mask s) (hd : 1≤D)
    (hs : DistinctPrimes s) (loc : AllLocal N s) :
    let w := optimal (s:=s) D
    let j := join d e
    let a : Rat := countBelow M (matchMask N j)
    w d*w e*a ≤ (M:Rat)*(w d*w e*j.g) + active D d*active D e := by
  let j := join d e
  let w := optimal (s:=s) D
  let a : Rat := countBelow M (matchMask N j)
  have err := period_error M N j hs
  have localEq := local_product N j loc
  have pos : 0<(j.value:Rat) := by exact_mod_cast value_pos j
  have ratg : (multiplicity N j:Rat)/j.value=j.g := by
    rw [←localEq,Rat.div_def,Rat.mul_assoc,Rat.mul_inv_cancel _ (Rat.ne_of_gt pos),Rat.mul_one]
  have eq : (M:Rat)*(multiplicity N j:Rat)/j.value=(M:Rat)*j.g := by
    rw [←ratg]; grind [Rat.div_def]
  change (a-(M:Rat)*multiplicity N j/j.value).abs≤j.value at err
  rw [eq] at err
  by_cases dl : d.value≤D
  · by_cases el : e.value≤D
    · have wd := selberg_weights_le_one hd d
      have we := selberg_weights_le_one hd e
      have ww : (w d*w e).abs≤1 := by
        rw [abs_product]
        have t := Rat.mul_le_mul_of_nonneg_right wd (Rat.abs_nonneg (x:=w e))
        dsimp [w] at *; grind
      have bounded := Rat.mul_le_mul_of_nonneg_right ww (Rat.abs_nonneg (x:=a-(M:Rat)*j.g))
      rw [← abs_product] at bounded
      have sg := (abs_le_iff ((w d*w e)*(a-(M:Rat)*j.g)) _).mp bounded
      have jl : j.value≤d.value*e.value := by
        rw [show j.value=Nat.lcm d.value e.value from value_join d e hs]
        apply Nat.le_of_dvd (Nat.mul_pos (value_pos d) (value_pos e))
        exact Nat.lcm_dvd (Nat.dvd_mul_right ..) (Nat.dvd_mul_left ..)
      have jl' : (j.value:Rat)≤(d.value:Rat)*e.value := by exact_mod_cast jl
      change w d*w e*a≤(M:Rat)*(w d*w e*j.g)+_
      simp only [active,dl,el,ite_true]; grind
    · have z := optimal_supported s D e (by omega : D<e.value)
      simp [z,active,el]; grind
  · have z := optimal_supported s D d (by omega : D<d.value)
    simp [z,active,dl]; grind

def siftCount (M N : Nat) (s : List Site) :=
  countBelow M (fun n => decide (flags N s n = empty s))

theorem selberg_finite_upper (M N D : Nat) (s : List Site) (hd : 1≤D)
    (distinct : DistinctPrimes s) (loc : AllLocal N s) :
    (siftCount M N s:Rat) ≤ (M:Rat)/normalizer s D + (D:Rat)^4 := by
  let w := optimal (s:=s) D
  let xs := List.range M
  let f := fun n => flags N s n
  let term := fun n (d e : Mask s) => w d*w e*inc (join d e) (f n)
  have row n : flagSieve w (f n)=total s (fun d => total s (fun e => term n d e)) := by
    have pair (d e : Mask s) : term n d e=(inc d (f n)*w d)*(inc e (f n)*w e) := by
      dsimp [term]; rw [← commonInc]; grind
    simp only [flagSieve,subSum_inc,pair,total_scale,total_mul_right]
    grind
  have lo := sum_le xs (f:=fun n => if f n=empty s then (1:Rat) else 0)
    (g:=fun n => flagSieve w (f n)) (by
    intro n _
    by_cases eq : f n=empty s
    · simp [eq,flagSieve,subSum_empty,w,optimal_normalized s hd]; decide
    · simpa [eq,flagSieve] using square_nonneg (subSum (f n) w))
  have ct := count_ind xs (fun n => decide (f n=empty s))
  simp only [decide_eq_true_eq] at ct
  rw [ct] at lo
  simp only [row] at lo
  rw [interchange] at lo
  have col d : totalOn xs (fun n => total s (fun e => term n d e))=
      total s (fun e => w d*w e*(countBelow M (matchMask N (join d e)):Rat)) := by
    rw [interchange]; apply total_congr; intro e
    change totalOn xs (fun n => (w d*w e)*inc (join d e) (flags N s n))=_
    rw [sum_scale]; simp only [incidence,count_ind,xs,countBelow]
  simp only [col] at lo
  have bound := total_mono s (fun d => total_mono s (fun e => one_error M N D d e hd distinct loc))
  change total s (fun d => total s (fun e => w d*w e*(countBelow M (matchMask N (join d e)):Rat)))≤_ at bound
  simp only [total_add,total_scale,total_mul_right] at bound
  have opt := (selberg_constrained_minimum hd w (optimal_supported s D) (optimal_normalized s hd)).2.2.2
  change total s (fun d => total s (fun e => w d*w e*(join d e).g))=1/normalizer s D at opt
  have reduce (d) : total s (fun e => w d*w e*(join d e).g) =
      w d*total s (fun e => w e*(join d e).g) := by
    simp only [Rat.mul_assoc,total_scale]
  simp only [reduce] at opt
  have pos := total_nonneg s (fun d => (show 0≤active D d by
    unfold active; split <;> grind))
  have cap := total_active D s distinct
  have cap2 := Rat.mul_le_mul_of_nonneg_right cap pos
  have cap3 := Rat.mul_le_mul_of_nonneg_left cap (square_nonneg (D:Rat))
  change ((xs.countP (fun n => decide (f n=empty s))):Rat)≤_
  grind [Rat.div_def]

end Window.Sieve
