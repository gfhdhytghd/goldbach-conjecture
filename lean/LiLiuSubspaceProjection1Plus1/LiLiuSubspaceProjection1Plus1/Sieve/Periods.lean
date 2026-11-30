import LiLiuSubspaceProjection1Plus1.Sieve.Selberg
import LiLiuSubspaceProjection1Plus1.Moments

namespace Window.Sieve
open Mask

def hit (N p n : Nat) : Bool := decide (n%p=0 ∨ n%p=N%p)

def matchMask (N : Nat) : Mask s → Nat → Bool
  | .nil,_ => true
  | @Mask.bit p _ b d,n => (!b || hit N p.prime n) && matchMask N d n

def countBelow (M : Nat) (f : Nat→Bool) := (List.range M).countP f

private theorem countAdd (x y : Nat) (f : Nat→Bool) :
    countBelow (x+y) f = countBelow x f + countBelow y (fun n => f (x+n)) := by
  simp [countBelow,List.range_add,List.countP_map,Function.comp_def]

theorem periodic_match (N : Nat) (d : Mask s) (n : Nat) :
    matchMask N d (n%d.value)=matchMask N d n := by
  induction d generalizing n with
  | nil => rfl
  | @bit p _ b d ih =>
    cases b with
    | false => simpa [matchMask,value] using ih n
    | true =>
      simp only [matchMask,value,ite_true,Bool.not_true,Bool.false_or,hit]
      have pd : p.prime ∣ p.prime*d.value := Nat.dvd_mul_right ..
      have dd : d.value ∣ p.prime*d.value := Nat.dvd_mul_left ..
      rw [Nat.mod_mod_of_dvd n pd, ← ih (n%(p.prime*d.value)), Nat.mod_mod_of_dvd n dd,ih]

theorem dvd_gap {a b d : Nat} (le : a≤b) (same : a%d=b%d) : d ∣ b-a := by
  have qa := Nat.mod_add_div a d
  have qb := Nat.mod_add_div b d
  have hab := Nat.div_le_div_right (c:=d) le
  refine ⟨b/d-a/d,?_⟩
  rw [Nat.mul_sub]
  omega

private theorem finite_perm (K : Nat) (f : Nat→Nat)
    (range : ∀ n<K, f n<K)
    (inj : ∀ x<K, ∀ y<K, f x=f y → x=y) :
    ((List.range K).map f).Perm (List.range K) := by
  let xs := (List.range K).map f
  have subset : xs ⊆ List.range K := by
    intro n hn
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hn
    exact List.mem_range.mpr (range _ (List.mem_range.mp hx))
  have aux (l : List Nat) (nd : l.Nodup) (bd : ∀ n∈l, n<K) : (l.map f).Nodup := by
    induction l with
    | nil => simp
    | cons a l ih =>
      simp only [List.map_cons,List.nodup_cons] at *
      refine ⟨?_, ih nd.2 (fun n hn => bd n (by simp [hn]))⟩
      rintro h
      obtain ⟨n,hn,eq⟩ := List.mem_map.mp h
      have := inj _ (bd _ (by simp [hn])) _ (bd a (by simp)) eq
      exact nd.1 (this ▸ hn)
  have nd : xs.Nodup := aux _ List.nodup_range (fun _ hn => List.mem_range.mp hn)
  apply (List.perm_ext_iff_of_nodup nd List.nodup_range).mpr
  intro x
  refine ⟨fun h => subset h,?_⟩
  intro hx
  apply Classical.byContradiction
  intro absent
  have nd' : (x::xs).Nodup := List.nodup_cons.mpr ⟨absent,nd⟩
  have below : x::xs ⊆ List.range K := by
    intro n hn
    rcases List.mem_cons.mp hn with rfl | h
    · exact hx
    · exact subset h
  have := nd'.length_le_of_subset below
  simp [xs] at this; omega

/-- Chinese remainder theorem in the form used for counting residues. -/
theorem crt_permutation (p d : Nat) (hp : 0<p) (hd : 0<d) (cp : Nat.Coprime p d) :
    ((List.range (p*d)).map (fun n => d*(n%p)+n%d)).Perm (List.range (p*d)) := by
  apply finite_perm
  · intro n _
    have bound := Nat.mul_le_mul_left d (show n%p+1≤p from Nat.mod_lt _ hp)
    have := Nat.mod_lt n hd
    rw [Nat.mul_succ,Nat.mul_comm d p] at bound
    omega
  · intro x hx y hy eq
    have rp := congrArg (·/d) eq
    simp only [Nat.mul_add_div hd, Nat.div_eq_of_lt (Nat.mod_lt _ hd),Nat.add_zero] at rp
    have rd := congrArg (·%d) eq
    simp at rd
    have sub {a b : Nat} (le : a≤b) (hb : b<p*d) (a1 : a%p=b%p) (a2 : a%d=b%d) : a=b := by
      have dv := cp.mul_dvd_of_dvd_of_dvd (dvd_gap le a1) (dvd_gap le a2)
      by_cases h : 0<b-a
      · have := Nat.le_of_dvd h dv; omega
      · omega
    rcases Nat.le_total x y with le | le
    · exact sub le hy rp rd
    · exact (sub le hx rp.symm rd.symm).symm

private theorem rectangularCount (p d : Nat) (hd : 0<d) (a b : Nat→Bool) :
    countBelow (p*d) (fun n => a (n/d) && b (n%d)) = countBelow p a * countBelow d b := by
  induction p with
  | zero => simp [countBelow]
  | succ p ih =>
    rw [Nat.succ_mul,countAdd,ih,show p+1=p+1 from rfl,countAdd]
    have eq : countBelow d (fun n => a ((p*d+n)/d) && b ((p*d+n)%d)) =
        (if a p then countBelow d b else 0) := by
      unfold countBelow
      rw [List.countP_congr (l:=List.range d) (p:=fun n => a ((p*d+n)/d) && b ((p*d+n)%d)) (q:=fun n => a p && b n) (by
        intro n h
        have lt := List.mem_range.mp h
        simp [Nat.mul_comm p d,Nat.mul_add_div hd,Nat.div_eq_of_lt lt,Nat.mod_eq_of_lt lt])]
      cases a p <;> simp
    rw [eq]
    simp [countBelow]; cases a p <;> simp [Nat.add_mul]

private theorem singleHit (N p : Nat) (hp : 0<p) :
    countBelow p (hit N p) = (if p ∣ N then 1 else 2) := by
  let r := N%p
  have hr : r<p := Nat.mod_lt _ hp
  have one (x : Nat) (lt : x<p) : (List.range p).countP (fun n => n==x)=1 := by
    have mem := List.mem_range.mpr lt
    simpa [List.count_eq_countP,BEq.comm] using (List.nodup_range.count_of_mem mem)
  unfold countBelow
  rw [List.countP_congr (l:=List.range p) (p:=hit N p) (q:=fun n => (n==0 || n==r)) (by
    intro n h
    have lt := List.mem_range.mp h
    simp [hit,Nat.mod_eq_of_lt lt,r])]
  by_cases hd : p ∣ N
  · have z : r=0 := Nat.mod_eq_zero_of_dvd hd
    simpa [hd,z] using one 0 hp
  · have nz : r≠0 := fun z => hd (Nat.dvd_of_mod_eq_zero z)
    have split (l : List Nat) : l.countP (fun n => n==0 || n==r) =
        l.countP (fun n => n==0) + l.countP (fun n => n==r) := by
      induction l with
      | nil => simp
      | cons a l ih =>
        by_cases eq : a=0 <;> by_cases er : a=r <;>
          simp [eq,er,nz,Ne.symm nz,ih] at * <;> omega
    rw [split,one 0 hp,one r hr]; simp [hd]

def multiplicity (N : Nat) : Mask s → Nat
  | .nil => 1
  | @Mask.bit p _ b d => (if b then (if p.prime ∣ N then 1 else 2) else 1)*multiplicity N d

theorem complete_period (N : Nat) (d : Mask s) (distinct : DistinctPrimes s) :
    countBelow d.value (matchMask N d)=multiplicity N d := by
  induction d with
  | nil => rfl
  | @bit p s b d ih =>
    have ⟨absent,tail⟩ := List.nodup_cons.mp distinct
    have pp := p.isPrime.1
    have cp := Nat.Coprime.coprime_dvd_right (value_dvd_product d)
      (prime_coprime_product p.isPrime s absent)
    cases b with
    | false => simpa [value,matchMask,multiplicity] using ih tail
    | true =>
      let t := d.value
      have pos : 0<t := value_pos d
      let f := fun n => hit N p.prime (n/t) && matchMask N d (n%t)
      have perm := (crt_permutation p.prime t (by omega) pos cp).countP_eq f
      simp only [List.countP_map,Function.comp_def] at perm
      have comp (n : Nat) :
          f (t*(n%p.prime)+n%t)=(hit N p.prime n && matchMask N d n) := by
        simp [f,Nat.mul_add_div pos,Nat.div_eq_of_lt (Nat.mod_lt _ pos),hit,t]; rw [periodic_match]
      simp only [comp] at perm
      have rect := rectangularCount p.prime t pos (hit N p.prime) (matchMask N d)
      change countBelow (p.prime*t) (fun n => hit N p.prime n && matchMask N d n)=_
      change countBelow (p.prime*t) _ = countBelow (p.prime*t) f at perm
      rw [perm,rect,singleHit N _ (by omega),ih tail]
      rfl

private theorem partial_blocks (k q r : Nat) (f : Nat→Bool)
    (per : ∀ n, f (n%k)=f n) :
    countBelow (k*q+r) f=q*countBelow k f + countBelow r f := by
  have shift (a b : Nat) : countBelow b (fun i => f (k*a+i))=countBelow b f := by
    have eq (i : Nat) : f (k*a+i)=f i := by rw [← per (k*a+i)]; simpa using per i
    simp only [eq]
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Nat.mul_succ,show k*q+k+r=k+(k*q+r) by omega,countAdd]
    have shiftOne := shift 1 (k*q+r)
    simp only [Nat.mul_one] at shiftOne
    rw [shiftOne,ih,Nat.succ_mul]; omega

/-- The incomplete-period error is at most the selected squarefree modulus,
sufficient for the explicit D^4 total remainder. -/
theorem period_error (M N : Nat) (d : Mask s) (distinct : DistinctPrimes s) :
    let k := d.value
    let rho := multiplicity N d
    let a : Rat := countBelow M (matchMask N d)
    (a-(M:Rat)*rho/k).abs≤k := by
  let k := d.value
  let f := matchMask N d
  let b := countBelow k f
  let r := M%k
  let q := M/k
  have kp : 0<k := value_pos d
  have kr : r<k := Nat.mod_lt _ kp
  have div : k*q+r=M := Nat.div_add_mod M k
  have blocks := partial_blocks k q r f (periodic_match N d)
  rw [div] at blocks
  have B : b=multiplicity N d := complete_period N d distinct
  have rem_bd : countBelow r f≤r := by simpa [countBelow] using
    (List.countP_le_length (l:=List.range r) (p:=f))
  have per_bd : b≤k := by simpa [b,countBelow] using
    (List.countP_le_length (l:=List.range k) (p:=f))
  have lift {x y : Nat} (h : x≤y) : (x:Rat)≤y := by exact_mod_cast h
  have pos : 0<(k:Rat) := by exact_mod_cast kp
  have mr := lift rem_bd
  have bk := lift per_bd
  have rk := lift (Nat.le_of_lt kr)
  have rr : 0≤(r:Rat) := by exact_mod_cast Nat.zero_le r
  have br : 0≤(b:Rat) := by exact_mod_cast Nat.zero_le b
  have small := Rat.mul_le_mul_of_nonneg_left bk rr
  have ce : (k:Rat)*q+r=M := by exact_mod_cast div
  have mass : (countBelow M f:Rat)=(q:Rat)*b+countBelow r f := by exact_mod_cast blocks
  have bound : 0≤(r:Rat)*b/k ∧ (r:Rat)*b/k≤r := by
    have inv := Rat.le_of_lt (Rat.inv_pos.mpr pos)
    have up := Rat.mul_le_mul_of_nonneg_right small inv
    have cancel := Rat.mul_inv_cancel (k:Rat) (Rat.ne_of_gt pos)
    exact ⟨Rat.mul_nonneg (Rat.mul_nonneg rr br) inv,by grind [Rat.div_def]⟩
  have main : (M:Rat)*b/k=(q:Rat)*b+(r:Rat)*b/k := by
    rw [←ce]; have := Rat.mul_inv_cancel (k:Rat) (Rat.ne_of_gt pos); grind [Rat.div_def]
  change ((countBelow M f:Rat)-(M:Rat)*multiplicity N d/k).abs≤k
  rw [←B,main,mass,abs_le_iff]
  have zeroRem : 0≤(countBelow r f:Rat) := by exact_mod_cast Nat.zero_le _
  grind

end Window.Sieve
