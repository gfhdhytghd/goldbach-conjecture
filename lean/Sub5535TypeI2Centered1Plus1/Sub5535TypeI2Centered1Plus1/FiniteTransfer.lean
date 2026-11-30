import Std
import Init.Grind.Ordered.Field

namespace AN3Transfer
open Std Lean.Grind
attribute [local instance] Semiring.natCast

variable {α β : Type} {K : Type} [Field K]

def sumOn (xs : List α) (f : α → K) : K := (xs.map f).sum

@[simp] theorem snil (f : α → K) : sumOn [] f = 0 := rfl
@[simp] theorem scons (i : α) (xs : List α) (f : α → K) :
    sumOn (i::xs) f = f i + sumOn xs f := by simp [sumOn]

theorem scongr {xs : List α} {f g : α → K} (h : ∀ i ∈ xs, f i = g i) :
    sumOn xs f = sumOn xs g := congrArg List.sum (List.map_congr_left h)

@[simp] theorem szero (xs : List α) : sumOn xs (fun _ => (0:K)) = 0 := by
  induction xs <;> simp [*] <;> grind

theorem sadd (xs : List α) (f g : α → K) :
    sumOn xs (fun i => f i+g i) = sumOn xs f + sumOn xs g := by
  induction xs <;> simp [*] <;> grind

theorem smul (xs : List α) (c : K) (f : α → K) :
    sumOn xs (fun i => c*f i) = c*sumOn xs f := by
  induction xs <;> simp [*] <;> grind

theorem sswap (xs : List α) (ys : List β) (f : α → β → K) :
    sumOn xs (fun i => sumOn ys (f i)) = sumOn ys (fun j => sumOn xs (fun i => f i j)) := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp only [scons, sadd, ih]

@[simp] theorem sappend (xs ys : List α) (f : α → K) :
    sumOn (xs++ys) f = sumOn xs f+sumOn ys f := by
  induction xs <;> simp [*] <;> grind

@[simp] theorem smap (xs : List α) (g : α → β) (f : β → K) :
    sumOn (xs.map g) f = sumOn xs (fun i => f (g i)) := by simp [sumOn, Function.comp_def]

theorem sflat (xs : List α) (g : α → List β) (f : β → K) :
    sumOn (xs.flatMap g) f = sumOn xs (fun i => sumOn (g i) f) := by
  induction xs <;> simp [*]

theorem sconst (xs : List α) (a : K) : sumOn xs (fun _ => a) = (xs.length:K)*a := by
  induction xs <;> simp [*, Semiring.natCast_succ, Semiring.natCast_zero] <;> grind

theorem sfilter [DecidablePred P] (xs : List α) (f : α → K) :
    sumOn (xs.filter (fun i => decide (P i))) f =
      sumOn xs (fun i => if P i then f i else 0) := by
  induction xs with
  | nil => simp
  | cons x xs ih => by_cases h : P x <;> simp [ih,h] <;> grind

theorem spoint [DecidableEq α] (xs : List α) (nd : xs.Nodup) (i : α) (f : α → K) :
    sumOn xs (fun j => if i=j then f j else 0) = if i ∈ xs then f i else 0 := by
  induction xs with
  | nil => simp
  | cons j xs ih =>
    obtain ⟨hj,ht⟩ := List.nodup_cons.mp nd
    by_cases h : i = j
    · subst j; simp [ih ht,hj]; grind
    · simp [h, ih ht] <;> grind

theorem sperm {xs ys : List α} (per : xs.Perm ys) (f : α → K) :
    sumOn xs f = sumOn ys f := by
  induction per with
  | nil => rfl
  | cons _ _ ih => simp [ih]
  | swap => simp; grind
  | trans _ _ a b => exact a.trans b

variable [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]

theorem sle {xs : List α} {f g : α → K} (h : ∀ i ∈ xs, f i ≤ g i) :
    sumOn xs f ≤ sumOn xs g := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have h₁ := h x (by simp)
    have h₂ := ih (fun j hj => h j (List.mem_cons_of_mem x hj))
    simp only [scons]; grind

theorem snonneg {xs : List α} {f : α → K} (h : ∀ i ∈ xs, 0 ≤ f i) : 0 ≤ sumOn xs f := by
  simpa using (sle (f := fun _ => 0) h)

noncomputable section
local instance finiteDecidable (p : Prop) : Decidable p := Classical.propDecidable p

def mag (a : K) : K := if 0 ≤ a then a else -a

theorem mag_nonneg (a : K) : 0 ≤ mag a := by unfold mag; split <;> grind
theorem le_mag (a : K) : a ≤ mag a := by unfold mag; split <;> grind
theorem neg_le_mag (a : K) : -a ≤ mag a := by unfold mag; split <;> grind

theorem mag_mul (a b : K) : mag (a*b) = mag a * mag b := by
  by_cases ha : 0 ≤ a <;> by_cases hb : 0 ≤ b
  · simp [mag, ha, hb, OrderedRing.mul_nonneg ha hb]
  · have h := OrderedRing.mul_nonpos_of_nonneg_of_nonpos ha (show b ≤ 0 by grind)
    simp [mag, ha, hb]; split <;> grind
  · have h := OrderedRing.mul_nonpos_of_nonpos_of_nonneg (show a ≤ 0 by grind) hb
    simp [mag, ha, hb]; split <;> grind
  · have h := OrderedRing.mul_nonneg_of_nonpos_of_nonpos (show a ≤ 0 by grind) (show b ≤ 0 by grind)
    simp [mag, ha, hb, h]; grind

theorem mag_sum (xs : List α) (f : α → K) : mag (sumOn xs f) ≤ sumOn xs (fun i => mag (f i)) := by
  induction xs with
  | nil => simp [mag]
  | cons x xs ih =>
    have := le_mag (f x)
    have := neg_le_mag (f x)
    have := le_mag (sumOn xs f)
    have := neg_le_mag (sumOn xs f)
    simp only [scons]
    unfold mag; split <;> grind [mag]

theorem pow_pos_or_zero {a : K} (ha : 0 ≤ a) (n : Nat) : 0 ≤ a^n := by
  induction n with
  | zero => simp [Semiring.pow_zero]; grind
  | succ n ih => rw [Semiring.pow_succ]; exact OrderedRing.mul_nonneg ih ha

theorem pow_mono {a b : K} (ha : 0 ≤ a) (hab : a ≤ b) (n : Nat) : a^n ≤ b^n := by
  induction n with
  | zero => simp [Semiring.pow_zero]
  | succ n ih =>
    simp only [Semiring.pow_succ]
    exact Std.le_trans (OrderedRing.mul_le_mul_of_nonneg_right ih ha)
      (OrderedRing.mul_le_mul_of_nonneg_left hab (pow_pos_or_zero (Std.le_trans ha hab) n))

omit [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K] in
theorem even_pow (m : Nat) (a : K) : a^(2*m) = (mag a)^(2*m) := by
  induction m with
  | zero => simp [Semiring.pow_zero]
  | succ m ih =>
    rw [Nat.mul_succ, Semiring.pow_add, Semiring.pow_add, ih]
    unfold mag; split <;> grind

theorem mag_markov (xs : List α) (f : α → K) (d : K) (m : Nat) (hd : 0 ≤ d) :
    (((xs.filter (fun x => decide (d < mag (f x)))).length : Nat) : K)*d^(2*m) ≤
      sumOn xs (fun x => (f x)^(2*m)) := by
  rw [← sconst, sfilter]
  apply sle
  intro i _
  rw [even_pow m (f i)]
  split
  next h => exact pow_mono hd (Std.le_of_lt h) _
  next => exact pow_pos_or_zero (mag_nonneg _) _

end
end AN3Transfer

namespace AN3Transfer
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

end AN3Transfer

namespace AN3Transfer
open Std Lean.Grind
attribute [local instance] Semiring.natCast

theorem divides_product (qs : List Nat) (q : Nat) (hq : q ∈ qs) : q ∣ qs.prod := by
  induction qs with
  | nil => simp at hq
  | cons v vs ih =>
    simp only [List.prod_cons]
    rcases List.mem_cons.mp hq with rfl | h
    · exact Nat.dvd_mul_right _ _
    · exact Nat.dvd_trans (ih h) (Nat.dvd_mul_left _ _)

def phi (ps : List Nat) := (ps.map (fun p => p-1)).prod

/-- Finite squarefree divisors represented by their prime lists. -/
def divisors : List Nat → List (List Nat)
  | [] => [[]]
  | p::ps => divisors ps ++ (divisors ps).map (p::·)

def unitAt (ps : List Nat) (u : Nat) := ps.all fun p => u%p != 0
def survives (ps : List Nat) (n u : Nat) := ps.all fun p => n%p != u%p
def good (ps : List Nat) (t : Nat) :=
  (List.range ps.prod).filter fun r => unitAt ps r && survives ps t r

variable {K : Type} [Field K]

def normalizer (ps : List Nat) : K := (ps.map fun (p : Nat) => (1:K)+((p:K)-1)⁻¹).prod

theorem divisor_identity (ps : List Nat) (n u : Nat) :
    sumOn (divisors ps) (fun ds => ker (K:=K) ds n u) =
      if survives ps n u then normalizer ps else 0 := by
  induction ps with
  | nil => simp [divisors,survives,normalizer,Semiring.add_zero]
  | cons p ps ih =>
    simp only [divisors,sappend,smap,ker_cons,smul,ih]
    by_cases h : n%p=u%p <;> cases e : survives ps n u <;>
      simp [kp,h,survives,normalizer] at * <;> grind

/-- The small-prime class filter is constant on each residue modulo W. -/
theorem class_filter (ps : List Nat) {n t u : Nat} (nt : n%ps.prod=t%ps.prod)
    (pos : 0<ps.prod) (hu : unitAt ps u = true) : u%ps.prod ∈ good ps t ↔ survives ps n u = true := by
  have modW (p : Nat) (hp : p∈ps) (j : Nat) :
      (j%ps.prod)%p=j%p := Nat.mod_mod_of_dvd _ (divides_product ps p hp)
  have eq (p : Nat) (hp : p∈ps) : t%p=n%p := by rw [← modW p hp t,← nt,modW p hp n]
  simp only [good,List.mem_filter,List.mem_range,Bool.and_eq_true]
  rw [show unitAt ps (u%ps.prod)=true by
        apply List.all_eq_true.mpr; intro p hp; rw [modW p hp]; exact List.all_eq_true.mp hu p hp]
  simp only [Nat.mod_lt u pos,true_and]
  unfold survives
  simp only [List.all_eq_true]
  exact ⟨fun h p hp => by simpa only [modW p hp, eq p hp] using h p hp,
    fun h p hp => by simpa only [modW p hp, eq p hp] using h p hp⟩

def bucket (xs : List Nat) (mass : Nat → K) (W s r u : Nat) :=
  sumOn xs (fun i => if i%W=r ∧ i%s=u then mass i else 0)

def coefficient (ps : List Nat) (t : Nat) (norm : K) (xs : List Nat) (mass : Nat → K)
    (qs : List Nat) (u : Nat) := norm * sumOn (good ps t) (fun r => bucket xs mass ps.prod qs.prod r u)

def conditioned (ps : List Nat) (t : Nat) (norm : K) (xs : List Nat) (mass : Nat → K)
    (qs : List Nat) (n : Nat) :=
  row id (fun rs => List.range rs.prod) (coefficient ps t norm xs mass) qs n

def starRow (ps qs : List Nat) (xs : List Nat) (mass : Nat → K) (n : Nat) :=
  sumOn xs fun i => mass i * sumOn (divisors ps) (fun ds => ker ds n i) * ker qs n i

theorem condition_identity (ps qs : List Nat) (xs : List Nat) (mass : Nat → K)
    (t n : Nat) (norm D : K) (sc : D*norm=normalizer ps)
    (wp : 0<ps.prod) (sp : 0<qs.prod) (nt : n%ps.prod=t%ps.prod)
    (unit : ∀ i ∈ xs, unitAt ps i=true) :
    starRow ps qs xs mass n = D*conditioned ps t norm xs mass qs n := by
  let G := good ps t
  let us := List.range qs.prod
  have gd : G.Nodup := List.Pairwise.filter _ List.nodup_range
  let F := fun i r u => if i%ps.prod=r ∧ i%qs.prod=u then mass i*ker qs n u else (0:K)
  have rebin (i : Nat) : sumOn us (fun u => sumOn G (fun r => F i r u)) =
      if i%ps.prod ∈ G then mass i*ker qs n i else 0 := by
    rw [sswap]
    have reduce (r : Nat) : sumOn us (fun u => F i r u) =
        if i%ps.prod=r then mass i*ker qs n i else 0 := by
      by_cases h : i%ps.prod=r
      · have eq := spoint us List.nodup_range (i%qs.prod) (fun u => mass i*ker qs n u)
        have same : ker (K:=K) qs n (i%qs.prod) = ker qs n i := by
          unfold ker; apply congrArg List.prod; apply List.map_congr_left
          intro q hq; simp [kp,Nat.mod_mod_of_dvd _ (divides_product qs q hq)]
        simpa [us,F,h,Nat.mod_lt i sp,same] using eq
      · simp [F,h]
    simp only [reduce]
    exact spoint G gd _ (fun _ => mass i*ker qs n i)
  have cells (u r : Nat) : bucket xs mass ps.prod qs.prod r u * ker qs n u =
      sumOn xs (fun i => F i r u) := by
    unfold bucket; rw [CommSemiring.mul_comm,← smul]; apply scongr; intro i _
    unfold F; split <;> grind
  have factor : D*conditioned ps t norm xs mass qs n =
      normalizer ps * sumOn us (fun u => sumOn G (fun r => sumOn xs (fun i => F i r u))) := by
    unfold conditioned row coefficient
    change D * sumOn us _ = _
    rw [← sc, Semiring.mul_assoc]
    congr 1
    rw [← smul]
    apply scongr; intro u _
    change (norm*sumOn G _)*ker qs n u = _
    rw [Semiring.mul_assoc]; congr 1
    rw [CommSemiring.mul_comm, ← smul]
    apply scongr; intro r _
    rw [CommSemiring.mul_comm, cells]
  rw [factor]
  unfold starRow
  have swap (u : Nat) : sumOn G (fun r => sumOn xs (fun i => F i r u)) =
      sumOn xs (fun i => sumOn G (fun r => F i r u)) := sswap _ _ _
  simp only [swap]; rw [sswap, ← smul]
  apply scongr; intro i hi
  rw [divisor_identity, rebin]
  have iff := class_filter ps nt wp (unit i hi)
  change (i%ps.prod ∈ G ↔ _) at iff
  by_cases e : survives ps n i=true <;> simp [e,iff] <;> grind


end AN3Transfer

namespace AN3Transfer
open Std Lean.Grind
attribute [local instance] Semiring.natCast

variable {K : Type} [Field K] [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]

theorem kp_mass (p d r n : Nat) (hp : 2≤p) (cop : p.Coprime d) :
    sumOn (List.range p) (fun j => mag (kp (K:=K) p n (r+d*j))) = 2 := by
  let b : K := ((p:K)-1)⁻¹
  have h := OrderedRing.natCast_lt_natCast_of_lt (R:=K) 1 p (by omega)
  simp only [Semiring.natCast_one] at h
  have hi : 0 < (p:K)-1 := by grind
  have hb : 0≤b := Std.le_of_lt (Field.IsOrdered.inv_pos_iff.mpr hi)
  have inv := Field.mul_inv_cancel (show (p:K)-1≠0 by grind)
  let f := fun j : Nat => if n%p=j then (1:K) else b
  have replace : sumOn (List.range p) (fun j => mag (kp (K:=K) p n (r+d*j))) =
      sumOn (List.range p) f := by
    rw [← sperm (affine_permutation p d r (by omega) cop) f, smap]
    apply scongr; intro i _; unfold kp f
    split <;> simp_all [mag,b] <;> grind
  rw [replace]
  have splitF : sumOn (List.range p) f = sumOn (List.range p)
      (fun j => b+(if n%p=j then 1-b else 0)) := by
    apply scongr; intro i _; dsimp [f]; split <;> grind
  rw [splitF,sadd,sconst,spoint _ List.nodup_range (n%p) (fun _ => 1-b)]
  simp [Nat.mod_lt n (by omega : 0<p),b] at *; grind

/-- Exact l¹ norm on a complete period. Allowing also the nonunit residue only
increases the upper bound used on the prime progression weights. -/
theorem kernel_mass (qs : List Nat) (n : Nat) (large : ∀ p∈qs, 2≤p)
    (cop : qs.Pairwise Nat.Coprime) :
    sumOn (List.range qs.prod) (fun u => mag (ker (K:=K) qs n u)) = 2^qs.length := by
  induction qs with
  | nil => have z : (0:K) ≤ 1 := by grind
           simp [mag,Semiring.pow_zero,Semiring.add_zero,z]
  | cons p qs ih =>
    have hp := large p (by simp)
    obtain ⟨hpq,ht⟩ := List.pairwise_cons.mp cop
    have cp (as : List Nat) (h : ∀ q∈as, p.Coprime q) : p.Coprime as.prod := by
      induction as with
      | nil => exact Nat.coprime_one_right _
      | cons a as ih => exact (h a (by simp)).mul_right (ih (fun q hq => h q (by simp [hq])))
    simp only [List.prod_cons,List.length_cons,ker_cons,mag_mul]
    rw [rect_period]
    have sumP (r : Nat) : sumOn (List.range p) (fun j =>
        mag (kp (K:=K) p n (r+qs.prod*j))*mag (ker qs n (r+qs.prod*j))) =
        2*mag (ker qs n r) := by
      have same (j : Nat) : ker (K:=K) qs n (r+qs.prod*j)=ker qs n r := by
        unfold ker; apply congrArg List.prod; apply List.map_congr_left; intro q hq
        rw [kp,kp,stable_mod (divides_product qs q hq)]
      simp only [same]
      rw [CommSemiring.mul_comm 2, ← kp_mass p qs.prod r n hp (cp qs hpq), ← smul]
      apply scongr; intros; grind
    simp only [sumP, smul, ih (fun q hq => large q (by simp [hq])) ht, Semiring.pow_succ]
    grind

theorem row_envelope (qs : List Nat) (coef : List Nat → Nat → K) (n : Nat) (cap : K)
    (large : ∀ p∈qs, 2≤p) (cop : qs.Pairwise Nat.Coprime)
    (hb : ∀ u<qs.prod, 0≤coef qs u ∧ coef qs u≤cap) :
    mag (row id (fun rs => List.range rs.prod) coef qs n) ≤ cap*2^qs.length := by
  apply Std.le_trans (mag_sum _ _)
  rw [← kernel_mass qs n large cop, ← smul]
  apply sle; intro u hu
  obtain ⟨pos,bound⟩ := hb u (List.mem_range.mp hu)
  rw [mag_mul,show mag (coef qs u)=coef qs u from by simp [mag,pos]]
  exact OrderedRing.mul_le_mul_of_nonneg_right bound (mag_nonneg _)

theorem bucket_nonnegative (xs : List Nat) (mass : Nat → K) (W s r u : Nat)
    (pos : ∀ i∈xs, 0≤mass i) : 0≤bucket xs mass W s r u := by
  apply snonneg; intro i hi; split <;> first | exact pos i hi | exact Std.le_refl _

/-- The class masses are on the joint CRT cells (r,u), normalized by the
length of the raw interval. No lower bound for a Fourier model is assumed. -/
structure Sandwich (ps : List Nat) (t : Nat) (qs : List (List Nat))
    (xs : List Nat) (mass : Nat → K) (norm delta C : K) : Prop where
  positive : ∀ i∈xs, 0≤mass i
  norm_nonnegative : 0≤norm
  normalization : norm*((good ps t).length:K)=(phi ps:K)
  lower : ∀ r∈good ps t, delta ≤ (phi ps:K)*bucket xs mass ps.prod 1 r 0
  upper : ∀ s∈qs, ∀ r∈good ps t, ∀ u<s.prod,
    (phi ps:K)*bucket xs mass ps.prod s.prod r u ≤ C/(phi s:K)

theorem sandwich_row_bounds {ps : List Nat} {t : Nat} {qs : List (List Nat)}
    {xs : List Nat} {mass : Nat → K} {norm delta C : K}
    (sand : Sandwich ps t qs xs mass norm delta C)
    (ng : 0<((good ps t).length:K)) :
    (∀ n, delta ≤ conditioned ps t norm xs mass [] n) ∧
    (∀ s∈qs, ∀ u<s.prod, 0 ≤ coefficient ps t norm xs mass s u ∧
      coefficient ps t norm xs mass s u ≤ C/(phi s:K)) := by
  let G := good ps t
  have normId : norm*(G.length:K)=(phi ps:K) := sand.normalization
  constructor
  · intro n
    have lb := sle (xs:=G) (fun r hr => sand.lower r hr)
    rw [sconst,smul] at lb
    have elim : delta ≤ norm*sumOn G (fun r => bucket xs mass ps.prod 1 r 0) := by
      apply (Field.IsOrdered.mul_le_mul_iff_of_pos_right ng).mp
      rw [← normId] at lb
      grind
    simpa [conditioned, row, coefficient, List.range_succ,G,Semiring.mul_one,
      Semiring.add_zero] using elim
  · intro s hs u hu
    have pos := snonneg (xs:=G) (fun r _ => bucket_nonnegative xs mass ps.prod s.prod r u sand.positive)
    constructor
    · exact OrderedRing.mul_nonneg sand.norm_nonnegative pos
    · have ub := sle (xs:=G) (fun r hr => sand.upper s hs r hr u hu)
      rw [sconst,smul] at ub
      apply (Field.IsOrdered.mul_le_mul_iff_of_pos_right ng).mp
      unfold coefficient
      rw [← normId] at ub
      change norm*sumOn G _ * (G.length:K) ≤ _
      grind

end AN3Transfer

namespace AN3Transfer
open Std Lean.Grind
attribute [local instance] Semiring.natCast
noncomputable section
local instance momentsDecidable (p : Prop) : Decidable p := Classical.propDecidable p

abbrev Factors := List Nat
def tuples {α : Type} (xs : List α) : Nat → List (List α)
  | 0 => [[]]
  | k+1 => xs.flatMap (fun i => (tuples xs k).map (i::·))

theorem tuple_members {α : Type} {xs : List α} {k : Nat} {ss : List α}
    (h : ss∈tuples xs k) : ss.length=k ∧ ss⊆xs := by
  induction k generalizing ss with
  | zero => simp [tuples] at h; subst ss; simp
  | succ k ih =>
    obtain ⟨s,hs,tail⟩ := List.mem_flatMap.mp h
    obtain ⟨ss,mem,rfl⟩ := List.mem_map.mp tail
    obtain ⟨len,sub⟩ := ih mem
    exact ⟨by simp [len],List.cons_subset.mpr ⟨hs,sub⟩⟩

/-- Exactly one prime occurrence in the concatenated lists, with the
owning row and that prime's position both exhibited. -/
def Single (ss : List Factors) : Prop :=
  ∃ as bs s pre post p, ss=as++s::bs ∧ s=pre++p::post ∧
    p∉(pre++post) ∧ ∀ v∈as++bs, p∉v

def rowPeriod (ss : List Factors) := ss.flatten.prod
def samples (start stride count : Nat) := (List.range count).map (fun j => start+stride*j)

variable {K : Type} [Field K]

theorem power_expansion {α : Type} (xs : List α) (f : α → K) (k : Nat) :
    (sumOn xs f)^k = sumOn (tuples xs k) (fun t => (t.map f).prod) := by
  induction k with
  | zero => simp [tuples,Semiring.pow_zero,Semiring.add_zero]
  | succ k ih =>
    rw [Semiring.pow_succ,tuples,sflat,CommSemiring.mul_comm,ih]
    rw [CommSemiring.mul_comm, ← smul]
    apply scongr; intro i _; rw [smap]
    simp only [List.map_cons,List.prod_cons,smul]; grind

variable [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]

theorem singleton_complete (ss : List Factors) (res : Factors → List Nat)
    (b : Factors → Nat → K) (start stride : Nat) (sing : Single ss)
    (large : ∀ p∈ss.flatten, 2≤p)
    (cop : ∀ p∈ss.flatten, p.Coprime stride)
    (disjoint : ∀ p∈ss.flatten, ∀ q∈ss.flatten, p≠q → p.Coprime q) :
    sumOn (samples start stride (rowPeriod ss)) (rowProd (row id res b) ss) = 0 := by
  obtain ⟨as,bs,s,pre,post,p,rfl,rfl,own,rest⟩ := sing
  let all := (as++(pre++p::post)::bs).flatten
  let co := as.flatten++pre++post++bs.flatten
  have split (q : Nat) : q∈all ↔ q=p ∨ q∈co := by
    simp [all,co,List.flatten_append]; grind
  have primeMem : p∈all := (split p).mpr (.inl rfl)
  have notp : p∉co := by
    have sa : ∀ v∈as, p∉v := fun v hv => rest v (List.mem_append_left _ hv)
    have sb : ∀ v∈bs, p∉v := fun v hv => rest v (List.mem_append_right _ hv)
    simp [co,List.mem_flatten] at *; grind
  have cp (ts : List Nat) (sub : ts⊆co) : p.Coprime ts.prod := by
    induction ts with
    | nil => exact Nat.coprime_one_right _
    | cons q ts ih =>
      have hq := sub (by simp : q∈q::ts)
      exact (disjoint p primeMem q ((split q).mpr (.inr hq)) (by rintro rfl; contradiction)).mul_right
        (ih (fun _ h => sub (List.mem_cons_of_mem _ h)))
  have eq : rowPeriod (as++(pre++p::post)::bs) = p*co.prod := by
    simp [rowPeriod,co,List.flatten_append]; grind
  rw [samples,eq,smap]
  apply singleton_period id res b as bs (pre++p::post) pre post p co.prod start stride
    (large p primeMem) ((cop p primeMem).mul_right (cp co (fun _ h => h))) rfl
  · intro i hi q hq
    have mem : q∈co := by simp [co,List.mem_flatten] at *; grind
    exact Nat.dvd_trans (divides_product co q mem) (Nat.dvd_mul_left _ _)
  · intro q hq
    exact Nat.dvd_trans (divides_product co q (by simp [co] at *; grind)) (Nat.dvd_mul_left _ _)

theorem incomplete_period (f : Nat → K) (start stride count period : Nat)
    (complete : ∀ s, sumOn (samples s stride period) f=0)
    {bound : K} (cap : ∀ n, f n≤bound) :
    sumOn (samples start stride count) f ≤ ((count%period:Nat):K)*bound := by
  have blocks (k : Nat) : sumOn (samples start stride (k*period)) f=0 := by
    unfold samples; rw [smap,rect_period,sswap]
    have vanish (j : Nat) : sumOn (List.range period) (fun i => f (start+stride*(i+period*j)))=0 := by
      have eq := complete (start+stride*(period*j))
      rw [samples,smap] at eq
      rw [← eq]; apply scongr; intro i _; congr 1; grind
    simp only [vanish,szero]
  let k := count/period
  let rem := count%period
  have eq : k*period+rem=count := Nat.div_add_mod' count period
  calc
    _ = sumOn (samples start stride (k*period)) f+
        sumOn (List.range rem) (fun j => f (start+stride*(k*period+j))) := by
      rw [← eq]; simp only [samples,smap,List.range_add,sappend]
    _ ≤ _ := by
      rw [blocks]
      have le := sle (xs:=List.range rem) (fun j _ => cap (start+stride*(k*period+j)))
      rw [sconst,List.length_range] at le
      change _ ≤ (rem:K)*bound; grind

def envelope (R : Factors → K) (count : Nat) (ss : List Factors) : K :=
  ((if Single ss then count % rowPeriod ss else count : Nat):K)*(ss.map R).prod

/-- The right side depends only on the denominator lists, the progression
length and the one-row caps. It contains no target values or measured moments. -/
def momentBudget (rows : List Factors) (R : Factors → K) (count k : Nat) :=
  sumOn (tuples rows k) (envelope R count)

theorem moment_bound (rows : List Factors) (res : Factors → List Nat) (b : Factors → Nat → K)
    (R : Factors → K) (k count start stride : Nat)
    (large : ∀ p∈rows.flatten, 2≤p) (cop : ∀ p∈rows.flatten, p.Coprime stride)
    (disjoint : ∀ p∈rows.flatten, ∀ q∈rows.flatten, p≠q → p.Coprime q)
    (cap : ∀ s∈rows, ∀ n, mag (row id res b s n) ≤ R s) :
    sumOn (samples start stride count) (fun n => (sumOn rows (fun s => row id res b s n))^k) ≤
      momentBudget rows R count k := by
  let V := row id res b
  simp only [power_expansion]
  rw [sswap]
  apply sle
  intro ss ht
  have sub := (tuple_members ht).2
  have incl : ss.flatten ⊆ rows.flatten := by
    intro p hp; obtain ⟨s,hs,hp⟩ := List.mem_flatten.mp hp
    exact List.mem_flatten.mpr ⟨s,sub hs,hp⟩
  have prodBound (ts : List Factors) (h : ts⊆rows) (n : Nat) :
      mag (rowProd V ts n) ≤ (ts.map R).prod := by
    induction ts with
    | nil => simp [rowProd,mag,show (0:K)≤1 by grind]
    | cons s ts ih =>
      have hh := List.cons_subset.mp h
      have lim := ih hh.2
      have pos := mag_nonneg (rowProd V ts n)
      have one := cap s hh.1 n
      change mag (V s n * rowProd V ts n) ≤ R s * (ts.map R).prod
      rw [mag_mul]
      exact Std.le_trans (OrderedRing.mul_le_mul_of_nonneg_right one pos)
        (OrderedRing.mul_le_mul_of_nonneg_left lim (Std.le_trans (mag_nonneg _) one))
  have raw (n : Nat) := Std.le_trans (le_mag (rowProd V ss n)) (prodBound ss sub n)
  change sumOn _ (rowProd V ss) ≤ envelope R count ss
  by_cases sing : Single ss
  · simp only [envelope,sing,↓reduceIte]
    apply incomplete_period _ _ _ _ _ _ raw
    intro s
    exact singleton_complete ss res b s stride sing (fun p hp => large p (incl hp))
      (fun p hp => cop p (incl hp)) (fun p hp q hq => disjoint p (incl hp) q (incl hq))
  · simp only [envelope,sing,↓reduceIte]
    have cmp := sle (xs:=samples start stride count) (fun n _ => raw n)
    simpa [sconst,samples,List.length_map,List.length_range] using cmp

theorem progression_markov (rows : List Factors) (res : Factors → List Nat) (b : Factors → Nat → K)
    (R : Factors → K) (m count start stride : Nat) (d : K) (hd : 0≤d)
    (large : ∀ p∈rows.flatten, 2≤p) (cop : ∀ p∈rows.flatten, p.Coprime stride)
    (disjoint : ∀ p∈rows.flatten, ∀ q∈rows.flatten, p≠q → p.Coprime q)
    (cap : ∀ s∈rows, ∀ n, mag (row id res b s n) ≤ R s) :
    let S := fun n => sumOn rows (fun s => row id res b s n)
    ((((samples start stride count).filter (fun n => decide (d<mag (S n)))).length:Nat):K)*d^(2*m) ≤
      momentBudget rows R count (2*m) := by
  exact Std.le_trans (mag_markov _ _ d m hd)
    (moment_bound rows res b R (2*m) count start stride large cop disjoint cap)

end
end AN3Transfer

namespace AN3Transfer
open Std Lean.Grind
attribute [local instance] Semiring.natCast
noncomputable section
local instance transferDecidable (p : Prop) : Decidable p := Classical.propDecidable p

variable {K : Type} [Field K] [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]

def star (ps : Factors) (rows : List Factors) (xs : List Nat) (mass : Nat → K) (n : Nat) :=
  sumOn ([]::rows) (fun s => starRow ps s xs mass n)

def rowCap (C : K) (s : Factors) : K := (C/(phi s:K))*2^s.length

structure Family (W : Nat) (rows : List Factors) : Prop where
  large : ∀ p∈rows.flatten, 2≤p
  coprime : ∀ p∈rows.flatten, p.Coprime W
  distinct : ∀ p∈rows.flatten, ∀ q∈rows.flatten, p≠q → p.Coprime q
  squarefree : ∀ s∈rows, s.Pairwise Nat.Coprime
  positive : ∀ s∈rows, 0<s.prod

/-- A one-sided transfer theorem. Its only distributional hypotheses are on
the actual joint residue masses. The exception cap is an explicit finite sum
over denominator tuples, including the incomplete-period remainders. -/
theorem progression_transfer (ps : Factors) (rows : List Factors) (xs : List Nat) (mass : Nat → K)
    (t start count m : Nat) (d delta C norm D : K)
    (wp : 0<ps.prod) (st : start%ps.prod=t%ps.prod) (unit : ∀ i∈xs, unitAt ps i=true)
    (fam : Family ps.prod rows) (sand : Sandwich ps t rows xs mass norm delta C)
    (ng : 0<((good ps t).length:K)) (sc : D*norm=normalizer ps) (singular : 1≤D)
    (hd : 0≤d) (margin : 2*d≤delta) :
    ∃ bad : List Nat, (bad.length:K)*d^(2*m) ≤ momentBudget rows (rowCap C) count (2*m) ∧
      ∀ n∈samples start ps.prod count, n∉bad → d≤star ps rows xs mass n := by
  let V := conditioned ps t norm xs mass
  let S := fun n => sumOn rows (fun s => V s n)
  let ns := samples start ps.prod count
  let bad := ns.filter (fun n => decide (d<mag (S n)))
  obtain ⟨base, coef⟩ := sandwich_row_bounds sand ng
  have bounds (s : Factors) (hs : s∈rows) (n : Nat) : mag (V s n) ≤ rowCap C s :=
    row_envelope s _ n _ (fun p hp => fam.large p (List.mem_flatten.mpr ⟨s,hs,hp⟩))
      (fam.squarefree s hs) (coef s hs)
  refine ⟨bad,progression_markov rows _ _ _ m count start ps.prod d hd fam.large fam.coprime
    fam.distinct bounds,?_⟩
  intro n hn pass
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hn
  have same : (start+ps.prod*j)%ps.prod=t%ps.prod := (stable_mod (Nat.dvd_refl _) _ _).trans st
  let n := start+ps.prod*j
  have identity (s : Factors) (hs : s∈([]::rows)) : starRow ps s xs mass n = D*V s n := by
    apply condition_identity _ _ _ _ t n _ _ sc wp _ same unit
    rcases List.mem_cons.mp hs with rfl | h
    · decide
    · exact fam.positive _ h
  have close : mag (S n) ≤ d := by
    apply Classical.byContradiction; intro h
    have larger : d < mag (S n) := by grind
    exact pass (List.mem_filter.mpr ⟨List.mem_map.mpr ⟨j,hj,rfl⟩,decide_eq_true larger⟩)
  have lower := neg_le_mag (S n)
  have one := base n
  change delta≤V [] n at one
  have main : d≤V [] n + S n := by grind
  have cmp := OrderedRing.mul_le_mul_of_nonneg_right singular (Std.le_trans hd main)
  change d≤sumOn ([]::rows) (fun s => starRow ps s xs mass n)
  rw [scongr identity,smul,scons]
  change d≤D*(V [] n + S n)
  grind

end
end AN3Transfer

namespace AN3Transfer

def starts (x H : Nat) : List Nat := [x, x+H/3, x+2*(H/3), x+3*(H/3)]
def left (u h : Nat) := List.range' ((u+1)/2-h) (2*h+1)
def right (u h : Nat) := List.range' (u/2-h) ((u+1)/2+2*h-(u/2-h)+1)
def centered (N H p : Nat) := N ≤ 2*p+2*H ∧ 2*p ≤ N+2*H

theorem centered_iff_distance {N H p : Nat} :
    centered N H p ↔ ((2*(p:Int)-(N:Int)).natAbs ≤ 2*H) := by
  by_cases h : 0≤2*(p:Int)-(N:Int)
  · have eq := Int.ofNat_natAbs_of_nonneg h
    unfold centered
    omega
  · have eq := Int.ofNat_natAbs_of_nonpos (Int.le_of_lt (Int.lt_of_not_ge h))
    unfold centered
    omega

theorem cover {x H n : Nat} (hH : 12 ≤ H) (hn : x<n ∧ n≤x+H) :
    ∃ u ∈ starts x H, u<n ∧ n≤u+H/3 := by
  simp only [starts, List.mem_cons, List.not_mem_nil, or_false]
  by_cases a : n≤x+H/3
  · exact ⟨x,by simp,by omega⟩
  by_cases b : n≤x+2*(H/3)
  · exact ⟨_,.inr (.inl rfl),by omega⟩
  by_cases c : n≤x+3*(H/3)
  · exact ⟨_,.inr (.inr (.inl rfl)),by omega⟩
  exact ⟨_,.inr (.inr (.inr rfl)),by omega⟩

theorem reflect_center {u h H N p : Nat} (hu : 2*h ≤ u) (hh : 3*h ≤ H)
    (hn : u<N ∧ N≤u+h) (hp : p ∈ left u h) :
    p≤N ∧ N-p ∈ right u h ∧ centered N H p ∧ centered N H (N-p) ∧
    N≤2*p+3*h ∧ 2*p≤N+3*h := by
  simp only [left, right, List.mem_range'_1, centered] at *; omega

theorem window_lengths {u h : Nat} (hu : 2*h ≤ u) :
    (left u h).length = 2*h+1 ∧ (right u h).length = 3*h+1+u%2 := by
  simp [left, right]; omega

end AN3Transfer

namespace AN3Transfer
open Std Lean.Grind
attribute [local instance] Semiring.natCast

variable {K : Type} [Field K]

/-- Sparse physical convolution. Both inputs and the output are indexed by ordinary integers
in the application. A Fourier grid larger than the largest sum has no wraparound. -/
def convolve (xs ys : List Nat) (a b : Nat → K) (n : Nat) : K :=
  sumOn xs fun i => sumOn ys fun j => if i+j=n then a i*b j else 0

theorem test_convolution (xs ys ns : List Nat) (a b f : Nat → K) (nd : ns.Nodup)
    (covers : ∀ i ∈ xs, ∀ j ∈ ys, i+j ∈ ns) :
    sumOn ns (fun n => convolve xs ys a b n*f n) =
      sumOn xs (fun i => sumOn ys (fun j => a i*b j*f (i+j))) := by
  have expand (n : Nat) : convolve xs ys a b n * f n =
      sumOn xs (fun i => sumOn ys (fun j => if i+j=n then a i*b j*f n else 0)) := by
    unfold convolve
    rw [CommSemiring.mul_comm, ← smul]
    apply scongr; intro i _
    rw [← smul]
    apply scongr; intro j _
    by_cases eq : i+j=n <;> simp [eq] <;> grind
  simp only [expand]
  rw [sswap]
  apply scongr; intro i hi
  rw [sswap]
  apply scongr; intro j hj
  exact (spoint ns nd (i+j) (fun n => a i*b j*f n)).trans (ite_eq_left (covers i hi j hj))

def component (xs : List Nat) (a f : Nat → K) := sumOn xs (fun i => a i * f i)
def spectrum (xs : List Nat) (a c s : Nat → K) := (component xs a c)^2+(component xs a s)^2

theorem component_conv (xs ys ns : List Nat) (a b c s : Nat → K) (nd : ns.Nodup)
    (covers : ∀ i ∈ xs, ∀ j ∈ ys, i+j ∈ ns)
    (ca : ∀ i ∈ xs, ∀ j ∈ ys, c (i+j)=c i*c j-s i*s j)
    (sa : ∀ i ∈ xs, ∀ j ∈ ys, s (i+j)=s i*c j+c i*s j) :
    spectrum ns (convolve xs ys a b) c s = spectrum xs a c s*spectrum ys b c s := by
  have sep (u v : Nat → K) :
      sumOn xs (fun i => sumOn ys (fun j => (a i*u i)*(b j*v j))) =
        component xs a u*component ys b v := by
    simp only [smul]
    unfold component
    rw [CommSemiring.mul_comm, ← smul]
    apply scongr; intros; grind
  have minus (f g : Nat → K) (ws : List Nat) :
      sumOn ws (fun i => f i-g i) = sumOn ws f-sumOn ws g := by
    induction ws <;> simp [*] <;> grind
  have re : component ns (convolve xs ys a b) c =
      component xs a c * component ys b c - component xs a s * component ys b s := by
    unfold component at ⊢; rw [test_convolution xs ys ns a b c nd covers]
    change _ = component xs a c * component ys b c - component xs a s * component ys b s
    rw [← sep, ← sep, ← minus]
    apply scongr; intro i hi; rw [← minus]; apply scongr; intro j hj
    rw [ca i hi j hj]; grind
  have im : component ns (convolve xs ys a b) s =
      component xs a s * component ys b c + component xs a c * component ys b s := by
    unfold component at ⊢; rw [test_convolution xs ys ns a b s nd covers]
    change _ = component xs a s * component ys b c + component xs a c * component ys b s
    rw [← sep, ← sep, ← sadd]
    apply scongr; intro i hi; rw [← sadd]; apply scongr; intro j hj
    rw [sa i hi j hj]; grind
  unfold spectrum; rw [re, im]; grind

/-- Real and imaginary parts of a finite character table. Orthogonality is a condition
on the phases only. It is independent of the sequences and of the convolution. -/
def orthogonal (rows sites : List Nat) (v : Nat → K) (c s : Nat → Nat → K) :=
  ∀ i ∈ sites, ∀ j ∈ sites,
    sumOn rows (fun r => v r*(c r i*c r j+s r i*s r j)) = if i=j then 1 else 0

theorem parseval (rows sites : List Nat) (nd : sites.Nodup) (v a : Nat → K)
    (c s : Nat → Nat → K) (orth : orthogonal rows sites v c s) :
    sumOn rows (fun r => v r*spectrum sites a (c r) (s r)) = sumOn sites (fun i => (a i)^2) := by
  have square (r : Nat) (u : Nat → Nat → K) : (component sites a (u r))^2 =
      sumOn sites (fun i => sumOn sites (fun j => (a i*u r i)*(a j*u r j))) := by
    simp only [smul]
    rw [Semiring.pow_succ, Semiring.pow_succ, Semiring.pow_zero, Semiring.one_mul]
    unfold component
    rw [← smul]; apply scongr; intros; grind
  have expansion (r : Nat) :
      v r*spectrum sites a (c r) (s r) =
      sumOn sites (fun i => sumOn sites (fun j => a i*a j*(v r*(c r i*c r j+s r i*s r j)))) := by
    unfold spectrum; rw [square, square, ← sadd, ← smul]
    apply scongr; intro i _; rw [← sadd, ← smul]; apply scongr; intros; grind
  simp only [expansion]
  rw [sswap]
  apply scongr; intro i hi; rw [sswap]
  calc
    _ = sumOn sites (fun j => if i=j then (a j)^2 else 0) := by
      apply scongr; intro j hj; rw [smul, orth i hi j hj]
      by_cases h : i=j <;> simp [h] <;> grind
    _ = _ := (spoint sites nd i _).trans (ite_eq_left hi)

variable [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]

theorem convolution_energy (rows xs ys ns : List Nat) (xd : xs.Nodup) (nd : ns.Nodup)
    (covers : ∀ i ∈ xs, ∀ j ∈ ys, i+j ∈ ns) (v a e : Nat → K) (c s : Nat → Nat → K)
    (hv : ∀ r ∈ rows, 0 ≤ v r) (ox : orthogonal rows xs v c s) (on : orthogonal rows ns v c s)
    (ca : ∀ r ∈ rows, ∀ i ∈ xs, ∀ j ∈ ys, c r (i+j)=c r i*c r j-s r i*s r j)
    (sa : ∀ r ∈ rows, ∀ i ∈ xs, ∀ j ∈ ys, s r (i+j)=s r i*c r j+c r i*s r j)
    (B : K) (sup : ∀ r ∈ rows, spectrum ys e (c r) (s r) ≤ B^2) :
    sumOn ns (fun n => (convolve xs ys a e n)^2) ≤ B^2*sumOn xs (fun i => (a i)^2) := by
  rw [← parseval rows ns nd v _ c s on, ← parseval rows xs xd v _ c s ox, ← smul]
  apply sle; intro r hr
  rw [component_conv xs ys ns a e _ _ nd covers (ca r hr) (sa r hr)]
  have pos : 0 ≤ spectrum xs a (c r) (s r) := by
    unfold spectrum
    have := OrderedRing.sq_nonneg (a := component xs a (c r))
    have := OrderedRing.sq_nonneg (a := component xs a (s r)); grind
  have := OrderedRing.mul_le_mul_of_nonneg_left (sup r hr) (OrderedRing.mul_nonneg (hv r hr) pos)
  grind

end AN3Transfer
