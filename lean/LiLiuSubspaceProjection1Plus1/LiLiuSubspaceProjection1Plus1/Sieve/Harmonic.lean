import LiLiuSubspaceProjection1Plus1.Sieve.Upper

namespace Window.Sieve
open Mask

/-- Exponent vectors supply covers of the integers. Uniqueness is unnecessary
for this upper bound because all reciprocal weights are nonnegative. -/
inductive Powers : List Site→Type
  | nil : Powers []
  | bit {p : Site} {s} (e : Nat) (v : Powers s) : Powers (p::s)

namespace Powers

def value : Powers s→Nat
  | .nil => 1
  | @bit p _ e v => p.prime^e*v.value

def zero : (s : List Site)→Powers s
  | [] => .nil
  | _::s => .bit 0 (zero s)

theorem unit_value (s) : (zero s).value=1 := by induction s <;> simp [zero,value, *]

theorem positive (v : Powers s) : 0<v.value := by
  induction v with
  | nil => decide
  | @bit p _ e v ih => exact Nat.mul_pos (Nat.pow_pos (by have := p.isPrime.1; omega)) ih

def plus : Powers s→Powers s→Powers s
  | .nil,.nil => .nil
  | .bit i x,.bit j y => .bit (i+j) (plus x y)

theorem val_plus (v u : Powers s) : (plus v u).value=v.value*u.value := by
  induction v with
  | nil => cases u; rfl
  | @bit p s i v ih =>
    cases u with | bit j u => simp [plus,value,Nat.pow_add,ih]; grind

theorem single (p : Nat) (hp : p∈s.map Site.prime) : ∃ v : Powers s, v.value=p := by
  induction s with
  | nil => simp at hp
  | cons x s ih =>
    rcases List.mem_cons.mp hp with eq | tail
    · exact ⟨.bit 1 (zero s),by simp [value,unit_value,eq]⟩
    · obtain ⟨v,h⟩ := ih tail
      exact ⟨.bit 0 v,by simpa [value] using h⟩

theorem represent (s : List Site) {R : Nat} (complete : ∀ p≤R, Prime p → p∈s.map Site.prime)
    (n : Nat) (hn : 0<n) (nr : n≤R) : ∃ v : Powers s, v.value=n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases one : n=1
    · exact ⟨zero s,by rw [one,unit_value]⟩
    by_cases prime : Prime n
    · exact single n (complete n nr prime)
    · have h2 : 2≤n := by omega
      have bad : ∃ d : Fin n, d.val ∣ n ∧ d.val≠1 := by
        apply Classical.byContradiction; intro none
        exact prime ⟨h2,fun d dv => by
          by_cases eq : d.val=1
          · exact eq
          · exact (none ⟨d,dv,eq⟩).elim⟩
      obtain ⟨d,⟨k,eq⟩,ne⟩ := bad
      have dp : 0<d.val := by by_cases z : d.val=0 <;> simp_all <;> omega
      have kp : 0<k := by by_cases z : k=0 <;> simp_all <;> omega
      have kl : k<n := by
        have := Nat.mul_lt_mul_of_pos_right (show 1<d.val by omega) kp
        simpa [eq] using this
      obtain ⟨v,hv⟩ := ih d.val d.isLt dp (by omega)
      obtain ⟨u,hu⟩ := ih k kl kp (by omega)
      exact ⟨plus v u,by rw [val_plus,hv,hu,←eq]⟩

end Powers

def ways (E : Nat) : List Site→List Nat
  | [] => [1]
  | p::s => (List.range (E+1)).flatMap fun e => (ways E s).map (p.prime^e*·)

theorem represented_mem {E : Nat} (v : Powers s) (bound : v.value≤E) : v.value∈ways E s := by
  induction v with
  | nil => simp [Powers.value,ways]
  | @bit p s e v ih =>
    have pp := p.isPrime.1
    have vp := v.positive
    have ep : 0<p.prime^e := Nat.pow_pos (by omega)
    have lo := Nat.le_mul_of_pos_right (p.prime^e) vp
    have lo2 := Nat.le_mul_of_pos_left v.value ep
    have step := Nat.lt_two_pow_self (n:=e)
    have mono := Nat.pow_le_pow_left pp e
    change p.prime^e*v.value≤E at bound
    exact List.mem_flatMap.mpr ⟨e,List.mem_range.mpr (by omega),
      List.mem_map.mpr ⟨v.value,ih (by omega),rfl⟩⟩

theorem sum_subset {X : Type} [DecidableEq X] (l t : List X)
    (dis : l.Nodup) (sub : l⊆t) (f : X→Rat) (pos : ∀ x, 0≤f x) :
    totalOn l f≤totalOn t f := by
  induction l generalizing t with
  | nil => exact sum_nonnegative t (fun x _ => pos x)
  | cons x l ih =>
    have mem := sub (by simp : x∈x::l)
    have eq := (List.perm_cons_erase mem).map f
    have sameSum {a b : List Rat} (perm : a.Perm b) : a.sum=b.sum := by
      induction perm <;> simp_all [List.sum_cons] <;> grind
    have sum := sameSum eq
    have tail := ih (t.erase x) dis.tail (by
      intro a ha
      have ne : a≠x := fun z => (List.nodup_cons.mp dis).1 (z ▸ ha)
      exact (List.mem_erase_of_ne ne).mpr (sub (by simp [ha])))
    change f x+totalOn l f≤_
    change (t.map f).sum=f x+((t.erase x).map f).sum at sum
    dsimp [totalOn] at *; grind

def first (R : Nat) := List.range' 1 R
def harmonic (R : Nat) := totalOn (first R) (fun n => 1/(n:Rat))
private def weight (D a b : Nat) : Rat := if a*b≤D then 1/((a:Rat)*b) else 0
private def mass (E D : Nat) (s : List Site) :=
  totalOn (ways E s) (fun a => totalOn (ways E s) (fun b => weight D a b))

private theorem weight_pos (D a b : Nat) : 0≤weight D a b := by
  unfold weight; split
  · have nonneg : (0:Rat)≤(a:Rat)*b := by exact_mod_cast Nat.zero_le (a*b)
    by_cases z : (a:Rat)*b=0
    · rw [z]; decide +kernel
    · have := Rat.inv_pos.mpr (show 0<(a:Rat)*b by grind); grind [Rat.div_def]
  · decide

theorem harmonic_covered (R D : Nat) (s : List Site) (bound : R*R≤D)
    (complete : ∀ p≤R, Prime p → p∈s.map Site.prime) : (harmonic R)^2≤mass R D s := by
  let l := first R
  let t := ways R s
  have dis : l.Nodup := List.nodup_range' 1
  have small {n} (hn : n∈l) : 0<n ∧ n≤R := by
    have := List.mem_range'_1.mp hn; omega
  have sub : l⊆t := by
    intro n hn
    obtain ⟨v,hv⟩ := Powers.represent s complete n (small hn).1 (small hn).2
    exact hv ▸ represented_mem v (hv ▸ (small hn).2)
  have lo := sum_subset l t dis sub (fun a => totalOn l (fun b => weight D a b))
      (fun a => sum_nonnegative l (fun b _ => weight_pos ..))
  have hi := sum_le t (f:=fun a => totalOn l (fun b => weight D a b))
    (g:=fun a => totalOn t (fun b => weight D a b))
    (fun a _ => sum_subset l t dis sub (weight D a) (fun b => weight_pos ..))
  have fact (a b : Nat) (ha : a∈l) (hb : b∈l) : weight D a b=(1/(a:Rat))*(1/(b:Rat)) := by
    have cap := Nat.le_trans (Nat.mul_le_mul (small ha).2 (small hb).2) bound
    simp only [weight,cap,ite_true,Rat.div_def,Rat.one_mul,Rat.inv_mul_rev]; grind
  have row a (ha : a∈l) : totalOn l (weight D a)=(1/(a:Rat))*harmonic R := by
    change totalOn l _=(1/(a:Rat))*totalOn l (fun n => 1/(n:Rat))
    rw [←sum_scale]; apply congrArg List.sum
    apply List.map_congr_left; exact fun b hb => fact a b ha hb
  have eqn : totalOn l (fun a => totalOn l (weight D a))=(harmonic R)^2 := by
    have eq : totalOn l (fun a => totalOn l (weight D a)) =
        totalOn l (fun a => harmonic R*(1/(a:Rat))) := by
      apply congrArg List.sum; apply List.map_congr_left; intro a ha; rw [row a ha]; grind
    rw [eq,sum_scale]; change harmonic R*harmonic R=(harmonic R)^2; grind
  change totalOn l (fun a => totalOn l (weight D a))≤_ at lo
  rw [eqn] at lo
  exact Rat.le_trans lo hi


private theorem mono_mass (E : Nat) (s : List Site) {a b : Nat} (le : a≤b) :
    mass E a s≤mass E b s := by
  apply sum_le; intro x _
  apply sum_le; intro y _
  by_cases h : x*y≤a
  · simp only [weight,h,Nat.le_trans h le,ite_true]; grind
  · simpa only [weight,h,ite_false] using weight_pos b x y

private theorem mass_pos (E D : Nat) (s : List Site) : 0≤mass E D s :=
  sum_nonnegative _ (fun _ _ => sum_nonnegative _ (fun _ _ => weight_pos ..))

private theorem sum_flat {X Y : Type} (xs : List X) (f : X→List Y) (w : Y→Rat) :
    totalOn (xs.flatMap f) w=totalOn xs (fun x => totalOn (f x) w) := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp [totalOn,List.sum_append,List.sum_cons] at *; rw [ih]

private theorem site_sum (p : Site) (s : List Site) (E : Nat) (f : Nat→Rat) :
    totalOn (ways E (p::s)) f=totalOn (List.range (E+1))
      (fun i => totalOn (ways E s) (fun a => f (p.prime^i*a))) := by
  rw [ways,sum_flat]; simp only [totalOn,List.map_map,Function.comp_def]

private def reciprocal (p i : Nat) : Rat := 1/((p^i:Nat):Rat)

private theorem reciprocal_pos (p i : Nat) (hp : 0<p) : 0<reciprocal p i := by
  have pos : 0<((p^i:Nat):Rat) := by exact_mod_cast Nat.pow_pos hp
  simpa [reciprocal,Rat.div_def] using Rat.inv_pos.mpr pos

private theorem layer (E D : Nat) (p : Site) (s : List Site) (i j : Nat) :
    totalOn (ways E s) (fun a => totalOn (ways E s) (fun b =>
      weight D (p.prime^i*a) (p.prime^j*b))) =
    (reciprocal p.prime i*reciprocal p.prime j)*mass E (D/(p.prime^i*p.prime^j)) s := by
  let v := reciprocal p.prime i*reciprocal p.prime j
  let k := p.prime^i*p.prime^j
  have kp : 0<k := Nat.mul_pos (Nat.pow_pos (by have := p.isPrime.1; omega))
    (Nat.pow_pos (by have := p.isPrime.1; omega))
  have single (a b : Nat) : weight D (p.prime^i*a) (p.prime^j*b)=v*weight (D/k) a b := by
    have eq : p.prime^i*a*(p.prime^j*b)=(a*b)*k := by dsimp [k]; grind
    have test := Nat.le_div_iff_mul_le kp (x:=a*b) (y:=D)
    simp only [weight,eq,← test]
    split
    · dsimp [v,reciprocal]; simp only [Rat.natCast_mul,Rat.div_def,Rat.inv_mul_rev]; grind
    · grind
  simp only [single,sum_scale]
  rfl

private theorem mass_step (E D : Nat) (p : Site) (s : List Site) :
    let b := totalOn (List.range (E+1)) (reciprocal p.prime)
    mass E D (p::s) ≤ mass E D s + (b^2-1)*mass E (D/p.prime) s := by
  let ex := List.range (E+1)
  let v := reciprocal p.prime
  let A := mass E D s
  let B := mass E (D/p.prime) s
  let line := fun i j => (v i*v j)*mass E (D/(p.prime^i*p.prime^j)) s
  have pp : 0<p.prime := by have := p.isPrime.1; omega
  have entry (i j : Nat) : line i j ≤ v i*(v j*B) +
      (if i=0 then (if j=0 then A-B else 0) else 0) := by
    by_cases empty : i=0 ∧ j=0
    · obtain ⟨rfl,rfl⟩ := empty; simp [line,v,reciprocal,A]; grind
    · have den : p.prime≤p.prime^i*p.prime^j := by
        cases i with
        | zero => cases j with
          | zero => simp at empty
          | succ j => simp; simpa [Nat.pow_one] using Nat.pow_le_pow_right pp (by omega : 1≤j+1)
        | succ i =>
          have a := Nat.pow_le_pow_right pp (by omega : 1≤i+1)
          have b := Nat.le_mul_of_pos_right (p.prime^(i+1)) (Nat.pow_pos (n:=j) pp)
          simp only [Nat.pow_one] at a; omega
      have m := mono_mass E s (Nat.div_le_div_left (a:=D) den pp)
      have z := Rat.mul_le_mul_of_nonneg_left m
        (Rat.le_of_lt (Rat.mul_pos (reciprocal_pos _ i pp) (reciprocal_pos _ j pp)))
      dsimp [line,v,B]; split <;> simp_all <;> grind
  have singleton (a : Rat) : totalOn ex (fun j => if j=0 then a else 0)=a := by
    have rest : totalOn (List.range E) (fun j => if j+1=0 then a else 0)=0 := by simp [sum_zero]
    simp [ex,List.range_succ_eq_map,totalOn,List.sum_cons,List.map_map,Function.comp_def] at rest ⊢
    grind
  have upper := sum_le ex (fun i _ => sum_le ex (fun j _ => entry i j))
  have row (i) : totalOn ex (fun j => v i*(v j*B) +
      (if i=0 then (if j=0 then A-B else 0) else 0)) =
      v i*(B*totalOn ex v) + (if i=0 then A-B else 0) := by
    rw [sum_add,sum_scale]; simp only [Rat.mul_comm _ B,sum_scale]
    split <;> simp_all [sum_zero]
  simp only [row,sum_add,singleton] at upper
  have outer : totalOn ex (fun i => v i*(B*totalOn ex v))=(B*totalOn ex v)*totalOn ex v := by
    simp only [Rat.mul_comm _ (B*totalOn ex v),sum_scale]
  rw [outer] at upper
  have expression : mass E D (p::s)=totalOn ex (fun i => totalOn ex (line i)) := by
    unfold mass
    rw [site_sum]
    apply congrArg List.sum; apply List.map_congr_left; intro i _
    simp only [site_sum]; rw [sum_swap]
    simp only [layer,line,v,ex]
  rw [expression]
  change totalOn ex (fun i => totalOn ex (line i))≤A+((totalOn ex v)^2-1)*B
  grind only

def localCorrection (N : Nat) (p : Site) : Rat :=
  if p.prime ∣ N then 1+1/((p.prime:Rat)-1) else 1

def correction (N : Nat) : List Site→Rat
  | [] => 1
  | p::s => localCorrection N p*correction N s

theorem corr_pos (N) (s) : 0<correction N s := by
  induction s with
  | nil => change (0:Rat)<1; decide
  | cons p s ih =>
    apply Rat.mul_pos _ ih
    have pn : (2:Rat)≤p.prime := by exact_mod_cast p.isPrime.1
    have := Rat.inv_pos.mpr (show 0<(p.prime:Rat)-1 by grind)
    unfold localCorrection; split <;> grind [Rat.div_def]

private theorem mono_normalizer (s : List Site) {a b : Nat} (ab : a≤b) :
    normalizer s a≤normalizer s b := by
  apply total_mono; intro d
  apply Rat.mul_le_mul_of_nonneg_left _ (Rat.le_of_lt d.h_pos)
  unfold cutoff; split <;> split <;> first | omega | decide +kernel

private theorem normalizer_cons (p : Site) (s : List Site) (D : Nat) :
    normalizer (p::s) D=normalizer s D+p.h*normalizer s (D/p.prime) := by
  have test (d : Mask s) := Nat.le_div_iff_mul_le (show 0<p.prime by have := p.isPrime.1; omega)
    (x:=d.value) (y:=D)
  unfold normalizer; simp only [total,truncatedH,cutoff,h,value,ite_false,ite_true,Bool.false_eq_true]
  have eq (d : Mask s) : (p.prime*d.value≤D)=(d.value≤D/p.prime) := by
    rw [test,Nat.mul_comm]
  simp only [eq,Rat.mul_assoc,total_scale]; rfl

private theorem geometric (p : Site) (E : Nat) :
    totalOn (List.range (E+1)) (reciprocal p.prime)≤1+1/((p.prime:Rat)-1) := by
  let P : Rat := p.prime
  have h : 2≤P := by dsimp [P]; exact_mod_cast p.isPrime.1
  have inv := Rat.inv_pos.mpr (show 0<P by grind)
  have inv' := Rat.inv_pos.mpr (show 0<P-1 by grind)
  have c := Rat.mul_inv_cancel P (by grind)
  have c' := Rat.mul_inv_cancel (P-1) (by grind)
  have id : 1+P⁻¹*(1+(P-1)⁻¹)=1+(P-1)⁻¹ := by
    have e := congrArg (fun a => P⁻¹*(a*(P-1)⁻¹)) (show P=(P-1)+1 by grind)
    grind
  induction E with
  | zero => simp [totalOn,reciprocal,List.sum_cons]; change _≤1+1/(P-1); grind [Rat.div_def]
  | succ E ih =>
    have succ (j) : reciprocal p.prime (j+1)=P⁻¹*reciprocal p.prime j := by
      simp [reciprocal,Nat.pow_succ,Rat.natCast_mul,Rat.div_def,Rat.inv_mul_rev,P]
    have step : totalOn (List.range (E+2)) (reciprocal p.prime) =
        1+P⁻¹*totalOn (List.range (E+1)) (reciprocal p.prime) := by
      rw [List.range_succ_eq_map]
      simp only [totalOn,List.map_cons,List.map_map,Function.comp_def,List.sum_cons]
      change reciprocal p.prime 0+totalOn (List.range (E+1)) (fun j => reciprocal p.prime (j+1))=_
      simp only [succ,sum_scale]; rw [show reciprocal p.prime 0=1 by change (1/(1:Rat))=1; decide +kernel]; rfl
    rw [step]
    have := Rat.mul_le_mul_of_nonneg_left ih (Rat.le_of_lt inv)
    change _≤1+1/(P-1); grind [Rat.div_def]

private theorem local_harmonic_bound (N : Nat) (p : Site)
    (localG : p.g=((if p.prime ∣ N then 1 else 2 : Nat):Rat)/p.prime)
    {A B : Rat} (hb : 0≤B) (ba : B≤A) :
    let u := 1/((p.prime:Rat)-1)
    A+(2*u+u*u)*B ≤ localCorrection N p*(A+p.h*B) := by
  let P : Rat := p.prime
  let u := 1/(P-1)
  have two : 2≤P := by dsimp [P]; exact_mod_cast p.isPrime.1
  have pu : (P-1)*u=1 := by
    dsimp [u]; rw [Rat.div_def,Rat.one_mul]; exact Rat.mul_inv_cancel _ (by grind)
  have up : 0<u := by
    dsimp [u]; rw [Rat.div_def,Rat.one_mul]; apply Rat.inv_pos.mpr; grind
  have relation := congrArg (fun x => P*x) p.h_relation
  have c := Rat.mul_inv_cancel P (by grind)
  by_cases div : p.prime∣N
  · have eq : p.g=1/P := by simpa [div,P] using localG
    rw [eq] at relation
    have hh : (P-1)*p.h=1 := by grind [Rat.div_def]
    have eql := congrArg (fun x => u*x) hh
    have pu' := congrArg (fun x => p.h*x) pu
    have eh : p.h=u := by grind
    have diff := Rat.mul_nonneg (Rat.le_of_lt up) (show 0≤A-B by grind)
    simp only [localCorrection,div,ite_true,eh]; change A+(2*u+u*u)*B≤(1+u)*(A+u*B)
    grind
  · have eq : p.g=2/P := by simpa [div,P] using localG
    rw [eq] at relation
    have hh : (P-2)*p.h=2 := by grind [Rat.div_def]
    have hp := p.h_pos
    have p2 : 0<P-2 := by
      apply Classical.byContradiction; intro hn
      have := Rat.mul_nonneg (show 0≤-(P-2) by grind) (Rat.le_of_lt hp)
      grind
    have d : (P-2)*(p.h-(2*u+u*u))=u+u*u := by
      have a := congrArg (fun t => t*u) pu
      grind
    have pos := Rat.mul_pos up up
    have small : 2*u+u*u≤p.h := by
      apply Classical.byContradiction; intro fail
      have := Rat.mul_nonneg (Rat.le_of_lt p2) (show 0≤ -(p.h-(2*u+u*u)) by grind)
      grind
    have w := Rat.mul_le_mul_of_nonneg_right small hb
    simp only [localCorrection,div,ite_false,Rat.one_mul]
    change A+(2*u+u*u)*B≤A+p.h*B
    grind

private theorem mass_le_normalizer (N E : Nat) (s : List Site) (loc : AllLocal N s) (D : Nat) :
    mass E D s ≤ correction N s * normalizer s D := by
  induction s generalizing D with
  | nil =>
    simp only [mass,ways,totalOn,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Rat.add_zero,
      correction,normalizer,Mask.total,truncatedH,cutoff,Mask.h,Mask.value,weight,Nat.one_mul]
    by_cases hh : 1≤D <;> simp only [hh,ite_true,ite_false] <;> decide +kernel
  | cons p s ih =>
    have tail : AllLocal N s := fun x hx => loc x (by simp [hx])
    let u := 1/((p.prime:Rat)-1)
    let b := totalOn (List.range (E+1)) (reciprocal p.prime)
    let A := normalizer s D
    let B := normalizer s (D/p.prime)
    have mp := mass_step E D p s
    have bw := geometric p E
    have bn : 0≤b := sum_nonnegative _ (fun i _ => Rat.le_of_lt (reciprocal_pos _ i (by have := p.isPrime.1; omega)))
    have pn : (2:Rat)≤p.prime := by exact_mod_cast p.isPrime.1
    have up : 0<u := by dsimp [u]; rw [Rat.div_def,Rat.one_mul]; apply Rat.inv_pos.mpr; grind
    change b≤1+u at bw
    have sq := Rat.mul_nonneg (show 0≤1+u-b by grind) (show 0≤1+u+b by grind)
    have hi : b^2-1≤2*u+u*u := by grind
    have cp : 0≤2*u+u*u := by have := Rat.mul_pos up up; grind
    have left := Rat.mul_le_mul_of_nonneg_right hi (mass_pos E (D/p.prime) s)
    have right := Rat.mul_le_mul_of_nonneg_left (ih tail (D/p.prime)) cp
    have g0 : 0≤B := by
      apply total_nonneg; intro d
      unfold truncatedH cutoff
      split <;> simp [Rat.le_of_lt d.h_pos]
    have locBound := local_harmonic_bound N p (loc p (by simp)) g0
      (mono_normalizer s (Nat.div_le_self D p.prime))
    have fin := Rat.mul_le_mul_of_nonneg_left locBound (Rat.le_of_lt (corr_pos N s))
    have hA := ih tail D
    change mass E D (p::s)≤mass E D s+(b^2-1)*mass E (D/p.prime) s at mp
    change correction N s*(A+(2*u+u*u)*B)≤_ at fin
    rw [correction,normalizer_cons]
    dsimp [A,B] at fin
    grind only

theorem harmonic_denominator (N R D : Nat) (s : List Site) (bound : R*R≤D)
    (complete : ∀ p≤R, Prime p → p∈s.map Site.prime) (loc : AllLocal N s) :
    (harmonic R)^2 ≤ correction N s * normalizer s D :=
  Rat.le_trans (harmonic_covered R D s bound complete) (mass_le_normalizer N R s loc D)

end Window.Sieve
