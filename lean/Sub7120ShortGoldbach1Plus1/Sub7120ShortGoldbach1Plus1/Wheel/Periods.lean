import Sub7120ShortGoldbach1Plus1.Wheel.Finite

namespace Sub7120ShortGoldbach1Plus1.Wheel
open Std Lean.Grind
attribute [local instance] Semiring.natCast

private theorem affine_inj_le {p d r i j : Nat} (_hp : 0<p) (cop : p.Coprime d)
    (ij : i≤j) (hj : j<p) (eq : (r+d*i)%p=(r+d*j)%p) : i=j := by
  obtain ⟨u,v,uv⟩ := Nat.mod_eq_mod_iff.mp eq
  have decomp : i+(j-i)=j := by omega
  rw [← decomp, Nat.mul_add] at uv
  have div : p ∣ d*(j-i)+v*p := by exact ⟨u,by rw [Nat.mul_comm p u]; omega⟩
  have diff := cop.dvd_of_dvd_mul_left ((Nat.dvd_add_iff_left (Nat.dvd_mul_left p v)).mpr div)
  have hlt : j-i<p := by omega
  have rem := Nat.mod_eq_zero_of_dvd diff
  rw [Nat.mod_eq_of_lt hlt] at rem
  omega

theorem affine_permutation (p d r : Nat) (hp : 0<p) (cop : p.Coprime d) :
    ((List.range p).map (fun i => (r+d*i)%p)).Perm (List.range p) := by
  let f := fun i => (r+d*i)%p
  let ys := (List.range p).map f
  have nd : ys.Nodup := by
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp_of_mem _ List.nodup_range
    intro i j hi hj neq eq
    by_cases ij : i≤j
    · exact neq (affine_inj_le hp cop ij (List.mem_range.mp hj) eq)
    · exact neq (affine_inj_le hp cop (by omega) (List.mem_range.mp hi) eq.symm).symm
  have sub : ys ⊆ List.range p := by
    intro n hn
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hn
    exact List.mem_range.mpr (Nat.mod_lt _ hp)
  apply (List.perm_ext_iff_of_nodup nd List.nodup_range).mpr
  intro k
  refine ⟨fun h => sub h, fun hk => ?_⟩
  apply Classical.byContradiction
  intro no
  have nd' := List.nodup_cons.mpr (And.intro no nd)
  have sub' : k::ys ⊆ List.range p := by
    intro n hn; rcases List.mem_cons.mp hn with rfl | hn
    · exact hk
    · exact sub hn
  have bad := nd'.length_le_of_subset sub'
  simp [ys] at bad
  omega

variable {K : Type} [Field K]

/-- Normalized Ramanujan prime kernel at n-u; congruence works even when n<u. -/
def kp (p n u : Nat) : K := if n%p=u%p then -1 else ((p:K)-1)⁻¹

def ker (ps : List Nat) (n u : Nat) : K := (ps.map (fun p => kp (K:=K) p n u)).prod

@[simp] theorem ker_nil (n u : Nat) : ker (K:=K) [] n u = 1 := rfl
@[simp] theorem ker_cons (p n u : Nat) (ps : List Nat) :
    ker (K:=K) (p::ps) n u = kp p n u * ker ps n u := by simp [ker]

theorem ker_append (as bs : List Nat) (n u : Nat) :
    ker (K:=K) (as++bs) n u = ker as n u * ker bs n u := by
  induction as <;> simp [*,Semiring.one_mul] <;> grind

theorem ker_eq_mod {ps : List Nat} {n m : Nat} (u : Nat)
    (h : ∀ q ∈ ps, n%q=m%q) : ker (K:=K) ps n u = ker ps m u := by
  unfold ker; apply congrArg List.prod; apply List.map_congr_left
  intro p hp; simp [kp,h p hp]

def row {ι : Type} (fac res : ι → List Nat) (b : ι → Nat → K) (s : ι) (n : Nat) :=
  sumOn (res s) (fun u => b s u * ker (fac s) n u)

def rowProd {ι : Type} (v : ι → Nat → K) (ss : List ι) (n : Nat) :=
  (ss.map (fun i => v i n)).prod

theorem rowProd_append {ι : Type} (v : ι → Nat → K) (as bs : List ι) (n : Nat) :
    rowProd v (as++bs) n = rowProd v as n * rowProd v bs n := by
  induction as with
  | nil => simp [rowProd,Semiring.one_mul]
  | cons s as ih =>
    change v s n * rowProd v (as++bs) n = (v s n * rowProd v as n)*_
    rw [ih]; grind

theorem rect_period (p d : Nat) (f : Nat → K) :
    sumOn (List.range (p*d)) f =
      sumOn (List.range d) (fun r => sumOn (List.range p) (fun j => f (r+d*j))) := by
  rw [sswap]
  induction p with
  | zero => simp
  | succ p ih =>
    rw [Nat.succ_mul,List.range_add,sappend,smap,ih,List.range_succ,sappend,scons,snil]
    simp only [Semiring.add_zero]
    congr 1; apply scongr; intro j _; congr 1; grind

theorem stable_mod {q d : Nat} (h : q ∣ d) (r k : Nat) : (r+d*k)%q=r%q := by
  obtain ⟨j,rfl⟩ := h
  rw [Nat.mul_assoc, Nat.mul_comm q, Nat.add_mul_mod_self_right]

variable [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]

theorem kp_zero (p d r u : Nat) (hp : 2≤p) (cop : p.Coprime d) :
    sumOn (List.range p) (fun j => kp (K:=K) p (r+d*j) u) = 0 := by
  let b : K := ((p:K)-1)⁻¹
  have hn : (p:K)-1 ≠ 0 := by
    have h := OrderedRing.natCast_lt_natCast_of_lt (R:=K) 1 p (by omega)
    simp only [Semiring.natCast_one] at h; grind
  have inv := Field.mul_inv_cancel hn
  let f := fun j : Nat => if u%p=j then (-1:K) else b
  have transform : sumOn (List.range p) (fun j => kp (K:=K) p (r+d*j) u) =
      sumOn (List.range p) f := by
    rw [← sperm (affine_permutation p d r (by omega) cop) f, smap]
    apply scongr; intro i _; simp [kp,f,b,eq_comm]
  rw [transform]
  have expand : sumOn (List.range p) f = sumOn (List.range p)
      (fun j => b+(if u%p=j then -1-b else 0)) := by
    apply scongr; intro i _; dsimp [f]; split <;> grind
  rw [expand,sadd,sconst,spoint _ List.nodup_range (u%p) (fun _ => -1-b)]
  simp [List.mem_range.mpr (Nat.mod_lt u (by omega : 0<p)),b] at *
  grind

/-- A singleton prime is split off one row. All other primes divide stride*d.
The interval begins at any offset, so this also applies to every complete block
inside a sampled progression n=start+stride*j. In particular stride=W is allowed. -/
theorem singleton_period {ι : Type} (fac res : ι → List Nat) (b : ι → Nat → K)
    (as bs : List ι) (s : ι) (pre post : List Nat) (p d start stride : Nat)
    (hp : 2≤p) (cop : p.Coprime (stride*d)) (hs : fac s=pre++p::post)
    (others : ∀ i ∈ as++bs, ∀ q ∈ fac i, q ∣ stride*d)
    (own : ∀ q ∈ pre++post, q ∣ stride*d) :
    sumOn (List.range (p*d)) (fun j => rowProd (row fac res b) (as++s::bs) (start+stride*j)) = 0 := by
  rw [rect_period]
  calc
    _ = sumOn (List.range d) (fun _ => (0:K)) := by
      apply scongr; intro r _
      let n := start+stride*r
      let step := stride*d
      have idx (j : Nat) : start+stride*(r+d*j)=n+step*j := by dsimp [n,step]; grind
      have stable (ss : List Nat) (h : ∀ q ∈ ss, q ∣ step) (u j : Nat) :
          ker (K:=K) ss (n+step*j) u = ker ss n u := ker_eq_mod u (fun q hq => stable_mod (h q hq) n j)
      let R := row fac res b
      have fixed (ss : List ι) (sub : ss ⊆ as++bs) (j : Nat) :
          rowProd R ss (n+step*j) = rowProd R ss n := by
        apply congrArg List.prod; apply List.map_congr_left; intro i hi
        apply scongr; intro u _; rw [stable _ (others i (sub hi))]
      have ownRow (j : Nat) : R s (n+step*j) =
          sumOn (res s) (fun u => (b s u*ker (pre++post) n u)*kp p (n+step*j) u) := by
        unfold R row; apply scongr; intro u _
        rw [hs, ker_append, ker_cons, ker_append, stable pre (fun q h => own q (by simp [h])),
          stable post (fun q h => own q (by simp [h]))]; grind
      let A := rowProd R as n * rowProd R bs n
      have expand (j : Nat) :
          rowProd R (as++s::bs) (start+stride*(r+d*j)) =
          A*sumOn (res s) (fun u => (b s u*ker (pre++post) n u)*kp p (n+step*j) u) := by
        rw [idx,rowProd_append]
        change rowProd R as _ * (R s _ * rowProd R bs _) = _
        rw [fixed as (fun _ h => List.mem_append_left _ h), fixed bs (fun _ h => List.mem_append_right _ h),ownRow]
        dsimp [A]; grind
      change sumOn (List.range p) (fun j => rowProd R _ _) = _
      simp only [expand,smul]
      rw [sswap]
      simp only [smul, kp_zero p step n _ hp cop, Semiring.mul_zero, szero]
    _ = _ := szero _

end Sub7120ShortGoldbach1Plus1.Wheel
