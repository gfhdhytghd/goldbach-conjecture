import Sub550CenteredGoldbach1Plus1.Arithmetic
import Sub550CenteredGoldbach1Plus1.FiniteTransfer

namespace AO2Transfer
open Std Lean.Grind
open AO2Sieve (Prime)
attribute [local instance] Semiring.natCast
noncomputable section
local instance goldbachDecidable (p : Prop) : Decidable p := Classical.propDecidable p

def primesLeft (u h : Nat) := (left u h).filter fun p => decide (Prime p)
def pairs (u h n : Nat) := (primesLeft u h).filter fun p => decide (Prime (n-p))

theorem prime_support {p u h : Nat} (mem : p∈primesLeft u h) : p∈left u h ∧ Prime p :=
  ⟨(List.mem_filter.mp mem).1,of_decide_eq_true (List.mem_filter.mp mem).2⟩

theorem centered_pair {u h H n p : Nat} (hu : 2*h≤u) (hh : 3*h≤H)
    (hn : u<n ∧ n≤u+h) (mem : p∈pairs u h n) :
    Prime p ∧ Prime (n-p) ∧ p+(n-p)=n ∧ centered n H p ∧ centered n H (n-p) := by
  obtain ⟨hs,hq⟩ := List.mem_filter.mp mem
  obtain ⟨hp,prime⟩ := prime_support hs
  obtain ⟨le,_,a,b,_⟩ := reflect_center hu hh hn hp
  exact ⟨prime,of_decide_eq_true hq,by omega,a,b⟩

variable {K : Type} [Field K]

def primeWeight (w : Nat → K) (q : Nat) : K := if Prime q then w q else 0

theorem reflect_convolution (u h n : Nat) (hu : 2*h≤u) (hn : u<n ∧ n≤u+h) (a b : Nat → K) :
    convolve (primesLeft u h) (right u h) a b n =
      sumOn (primesLeft u h) (fun p => a p*b (n-p)) := by
  unfold convolve; apply scongr; intro p hp
  obtain ⟨le,mem,_⟩ := reflect_center hu (Nat.le_refl _) hn (prime_support hp).1
  calc
    _ = sumOn (right u h) (fun j => if n-p=j then a p*b j else 0) := by
      apply scongr; intro j _; by_cases eq : p+j=n
      · simp [eq,show n-p=j by omega]
      · simp [eq,show n-p≠j by omega]
    _ = _ := (spoint _ (List.nodup_range' (step:=1) (by decide)) _ _).trans (ite_eq_left mem)

theorem kernel_shift (ps : Factors) (n p : Nat) (le : p≤n) :
    ker (K:=K) ps (n-p) 0 = ker ps n p := by
  apply congrArg List.prod; apply List.map_congr_left; intro q _
  unfold kp; simp only [Nat.zero_mod]
  suffices iff : (n-p)%q=0 ↔ n%q=p%q by simp [iff]
  constructor
  · intro h
    obtain ⟨k,hk⟩ := Nat.dvd_of_mod_eq_zero h
    have e : n=p+q*k := by omega
    rw [e,Nat.mul_comm,Nat.add_mul_mod_self_right]
  · intro e
    obtain ⟨i,j,eq⟩ := Nat.mod_eq_mod_iff.mp e
    have d : q ∣ n-p+i*q := by exact ⟨j,by rw [Nat.mul_comm q]; omega⟩
    exact Nat.mod_eq_zero_of_dvd ((Nat.dvd_add_iff_left (Nat.dvd_mul_left q i)).mpr d)

def modelWeight (ps : Factors) (rows : List Factors) (c : K) (q : Nat) :=
  c * sumOn ([]::rows) (fun s => sumOn (divisors ps) (fun ds => ker ds q 0) * ker s q 0)

theorem reflected_model (u h n : Nat) (hu : 2*h≤u) (hn : u<n ∧ n≤u+h)
    (ps : Factors) (rows : List Factors) (c : K) (a : Nat → K) :
    convolve (primesLeft u h) (right u h) a (modelWeight ps rows c) n =
      c*star ps rows (primesLeft u h) a n := by
  rw [reflect_convolution u h n hu hn]
  unfold star starRow
  rw [sswap, ← smul]
  apply scongr; intro p hp
  have le := (reflect_center hu (Nat.le_refl _) hn (prime_support hp).1).1
  unfold modelWeight
  simp only [kernel_shift _ n p le]
  rw [← Semiring.mul_assoc,CommSemiring.mul_comm (a p) c,Semiring.mul_assoc]
  congr 1; rw [← smul]; apply scongr; intros; grind

variable [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]

theorem genuine_minorization (xs ys : List Nat) (a nu model w : Nat → K) (n : Nat)
    (pos : ∀ p∈xs, 0≤a p) (minor : ∀ q∈ys, nu q≤primeWeight w q) :
    convolve xs ys a model n + convolve xs ys a (fun q => nu q-model q) n ≤
      convolve xs ys a (primeWeight w) n := by
  unfold convolve; rw [← sadd]; apply sle; intro p hp
  rw [← sadd]; apply sle; intro q hq
  by_cases eq : p+q=n
  · simp only [eq,↓reduceIte]
    have := OrderedRing.mul_le_mul_of_nonneg_left (minor q hq) (pos p hp); grind
  · simp [eq,Semiring.add_zero]

theorem count_bound (u h n : Nat) (hu : 2*h≤u) (hn : u<n ∧ n≤u+h) (a w : Nat → K) (cap : K)
    (bound : ∀ p∈primesLeft u h, Prime (n-p) → a p*w (n-p)≤cap) :
    convolve (primesLeft u h) (right u h) a (primeWeight w) n ≤ ((pairs u h n).length:K)*cap := by
  rw [reflect_convolution u h n hu hn, ← sconst]
  unfold pairs; rw [sfilter]; apply sle; intro p hp
  by_cases q : Prime (n-p)
  · simpa [primeWeight,q] using bound p hp q
  · simp [primeWeight,q,Semiring.mul_zero]

/-- The finite DFT grid hypotheses concern character orthogonality and addition.
The only estimate in this record bounds the minorant-model Fourier discrepancy. -/
structure ArcGrid (xs ys : List Nat) (e : Nat → K) (B : K) where
  freq : List Nat
  output : List Nat
  c : Nat → Nat → K
  s : Nat → Nat → K
  v : Nat → K
  nodup : output.Nodup
  covers : ∀ i∈xs, ∀ j∈ys, i+j∈output
  positive : ∀ r∈freq, 0≤v r
  leftOrth : orthogonal freq xs v c s
  outputOrth : orthogonal freq output v c s
  cosine : ∀ r∈freq, ∀ i∈xs, ∀ j∈ys, c r (i+j)=c r i*c r j-s r i*s r j
  sine : ∀ r∈freq, ∀ i∈xs, ∀ j∈ys, s r (i+j)=s r i*c r j+c r i*s r j
  uniform : ∀ r∈freq, spectrum ys e (c r) (s r) ≤ B^2

/-- End-to-end finite estimate on one even CRT class of a tile. In the analytic
application a(p)=log(p)/|I_L|, w(q)=log(q), cap=(log x)^2/|I_L|.
The two exception costs are computed from the Fourier supremum and AP sandwich.
Neither the model floor nor an exceptional-set or convolution estimate is an input. -/
theorem centered_goldbach (u h H start count t m : Nat) (ps : Factors) (rows : List Factors)
    (a w nu : Nat → K) (c d delta C norm D B eps cap : K)
    (hu : 2*h≤u) (hh : 3*h≤H) (wp : 0<ps.prod) (st : start%ps.prod=t%ps.prod)
    (tile : ∀ n∈samples start ps.prod count, u<n ∧ n≤u+h)
    (unit : ∀ i∈primesLeft u h, unitAt ps i=true) (fam : Family ps.prod rows)
    (sand : Sandwich ps t rows (primesLeft u h) a norm delta C)
    (ng : 0<((good ps t).length:K)) (sc : D*norm=normalizer ps) (singular : 1≤D)
    (hd : 0≤d) (margin : 2*d≤delta) (hc : 0≤c) (he : 0<eps) (gap : 2*eps≤c*d)
    (minor : ∀ q∈right u h, nu q≤primeWeight w q)
    (pairCap : ∀ n∈samples start ps.prod count, ∀ p∈primesLeft u h,
      Prime (n-p) → a p*w (n-p)≤cap)
    (g : ArcGrid (primesLeft u h) (right u h) (fun q => nu q-modelWeight ps rows c q) B)
    (outputs : samples start ps.prod count ⊆ g.output) :
    ∃ modelBad fourierBad : List Nat,
      (modelBad.length:K)*d^(2*m) ≤ momentBudget rows (rowCap C) count (2*m) ∧
      (fourierBad.length:K)*eps^2 ≤ B^2*sumOn (primesLeft u h) (fun p => (a p)^2) ∧
      ∀ n∈samples start ps.prod count, n∉modelBad → n∉fourierBad →
        eps ≤ ((pairs u h n).length:K)*cap ∧
        ∃ p q, Prime p ∧ Prime q ∧ n=p+q ∧ centered n H p ∧ centered n H q := by
  let xs := primesLeft u h
  let ys := right u h
  let T := modelWeight ps rows c
  let e := fun q => nu q-T q
  let err := convolve xs ys a e
  let F := g.output.filter fun i => decide (eps<mag (err i))
  obtain ⟨P,small,goodP⟩ := progression_transfer ps rows xs a t start count m d delta C norm D wp st
    unit fam sand ng sc singular hd margin
  have xd : xs.Nodup := List.Pairwise.filter _ (List.nodup_range' (step:=1) (by decide))
  have energy := convolution_energy g.freq xs ys g.output xd g.nodup g.covers g.v a e
    g.c g.s g.positive g.leftOrth g.outputOrth g.cosine g.sine B g.uniform
  have exc := mag_markov g.output err eps 1 (Std.le_of_lt he)
  refine ⟨P,F,small,Std.le_trans exc energy,?_⟩
  intro n hn np nf
  have main := OrderedRing.mul_le_mul_of_nonneg_left (goodP n hn np) hc
  rw [← reflected_model u h n hu (tile n hn) ps rows c a] at main
  have close : -err n ≤ eps := by
    have cmp := neg_le_mag (err n)
    by_cases bad : eps<mag (err n)
    · exact False.elim (nf (List.mem_filter.mpr ⟨outputs hn,decide_eq_true bad⟩))
    · grind
  have tr := genuine_minorization xs ys a nu T w n sand.positive minor
  have pairsCap := count_bound u h n hu (tile n hn) a w cap (pairCap n hn)
  change c*d ≤ convolve xs ys a T n at main
  change convolve xs ys a T n+err n≤_ at tr
  have enough : eps≤((pairs u h n).length:K)*cap := by
    change convolve xs ys a (primeWeight w) n ≤ _ at pairsCap; grind
  refine ⟨enough,?_⟩
  have nonempty : 0<(pairs u h n).length := by
    by_cases empty : (pairs u h n).length=0
    · rw [empty,Semiring.natCast_zero,Semiring.zero_mul] at enough; grind
    · omega
  obtain ⟨p,mem⟩ := List.length_pos_iff_exists_mem.mp nonempty
  obtain ⟨pri,sec,eq,x,y⟩ := centered_pair hu hh (tile n hn) mem
  exact ⟨p,n-p,pri,sec,eq.symm,x,y⟩

end
end AO2Transfer

namespace AO2Transfer
open AO2Sieve

theorem prime_divisor_test (p : Nat) : Nat.Prime p ↔
    2≤p ∧ ∀ d, d∣p → d=1 ∨ d=p := by
  constructor
  · intro h
    exact ⟨h.1,fun _ hd => Prime.divisors h hd⟩
  · rintro ⟨h,divisors⟩
    refine ⟨h,fun d hd => ?_⟩
    rcases divisors d.val hd with one|eq
    · exact one
    · have := d.isLt
      omega

/-- One entry for each distinct ordered pair, indexed by its first prime. -/
def allCentered (n H : Nat) := (List.range (n+1)).filter fun p =>
  decide (Nat.Prime p ∧ Nat.Prime (n-p) ∧
    (2*(p:Int)-(n:Int)).natAbs≤2*H ∧ (2*((n-p:Nat):Int)-(n:Int)).natAbs≤2*H)

theorem mem_allCentered {n H p : Nat} : p∈allCentered n H ↔
    ∃ q, Nat.Prime p ∧ Nat.Prime q ∧ n=p+q ∧
      (2*(p:Int)-(n:Int)).natAbs≤2*H ∧ (2*(q:Int)-(n:Int)).natAbs≤2*H := by
  simp only [allCentered,List.mem_filter,List.mem_range,decide_eq_true_eq]
  constructor
  · rintro ⟨hle,hp,hq,a,b⟩
    exact ⟨n-p,hp,hq,by omega,a,b⟩
  · rintro ⟨q,hp,hq,e,a,b⟩
    have eq : n-p=q := by omega
    exact ⟨by omega,hp,eq ▸ hq,a,eq ▸ b⟩

theorem distinct_allCentered (n H : Nat) : (allCentered n H).Nodup :=
  List.Pairwise.filter _ List.nodup_range

theorem tile_le_full {u h H n : Nat} (hu : 2*h≤u) (hh : 3*h≤H)
    (hn : u<n ∧ n≤u+h) : (pairs u h n).length≤(allCentered n H).length := by
  have nd : (pairs u h n).Nodup :=
    List.Pairwise.filter _ (List.Pairwise.filter _ (List.nodup_range' (step:=1) (by decide)))
  apply nd.length_le_of_subset
  intro p hp
  obtain ⟨a,b,e,c,d⟩ := centered_pair hu hh hn hp
  exact mem_allCentered.mpr ⟨n-p,a,b,e.symm,centered_iff_distance.mp c,centered_iff_distance.mp d⟩

theorem integer_pair_floor {k m : Nat} {eps cap : Rat} (hc : 0<cap)
    (floorBound : (k:Rat)*cap≤eps) (mass : eps≤(m:Rat)*cap) : k≤m :=
  Rat.natCast_le_natCast.mp (Rat.le_of_mul_le_mul_right (Rat.le_trans floorBound mass) hc)

def bucketCount (h W i : Nat) := if i<h then (h-1-i)/W+1 else 0

theorem bucket_covers {u h W n : Nat} (wp : 0<W) (hn : u<n ∧ n≤u+h) :
    ∃ i<W, n∈samples (u+1+i) W (bucketCount h W i) := by
  let d:=n-(u+1)
  let i:=d%W
  have dh : d<h := by dsimp [d]; omega
  have split : i+W*(d/W)=d := Nat.mod_add_div d W
  have ih : i<h := by omega
  refine ⟨i,Nat.mod_lt d wp,List.mem_map.mpr ⟨d/W,List.mem_range.mpr ?_,?_⟩⟩
  · rw [bucketCount,ite_eq_left ih]
    apply Nat.lt_succ_of_le
    apply (Nat.le_div_iff_mul_le wp).mpr
    rw [Nat.mul_comm]
    omega
  · dsimp [d] at split ⊢
    omega

theorem bucket_inside {u h W i n : Nat} (wp : 0<W)
    (hn : n∈samples (u+1+i) W (bucketCount h W i)) : u<n ∧ n≤u+h := by
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hn
  have hl := List.mem_range.mp hj
  by_cases ih : i<h
  · rw [bucketCount,ite_eq_left ih] at hl
    have mul := (Nat.le_div_iff_mul_le wp).mp (Nat.le_of_lt_succ hl)
    rw [Nat.mul_comm] at mul
    omega
  · simp [bucketCount,ih] at hl

def deficient (x H k : Nat) := (List.range' (x+1) H).filter fun n =>
  n%2==0 && (allCentered n H).length<k

def classIndices (x H W : Nat) := (starts x H).flatMap fun u =>
  (List.range W).map fun i => (u,i)

/-- Clip all four tiles to the original interval, and count each deficient
even integer at most once even if exception lists overlap. -/
theorem interval_exception_count {x H W k : Nat} (big : 12≤H) (wp : 0<W)
    (hu : 2*(H/3)≤x) (modelBad fourierBad : Nat→Nat→List Nat)
    (counts : ∀ u∈starts x H, ∀ i<W, ∀ n∈samples (u+1+i) W (bucketCount (H/3) W i),
      n%2=0 → n∉modelBad u i → n∉fourierBad u i → k≤(pairs u (H/3) n).length) :
    (deficient x H k).length ≤ ((classIndices x H W).map (fun (u,i) =>
      (modelBad u i).length+(fourierBad u i).length)).sum := by
  let bad := fun p : Nat×Nat => modelBad p.1 p.2 ++ fourierBad p.1 p.2
  have nd : (deficient x H k).Nodup := List.Pairwise.filter _ (List.nodup_range' (step:=1) (by decide))
  have sub : deficient x H k ⊆ (classIndices x H W).flatMap bad := by
    intro n hn
    simp only [deficient,List.mem_filter,List.mem_range'_1,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at hn
    obtain ⟨u,mem,tile⟩ := cover big (show x<n ∧ n≤x+H by omega)
    obtain ⟨i,hi,hs⟩ := bucket_covers wp tile
    have index : (u,i)∈classIndices x H W :=
      List.mem_flatMap.mpr ⟨u,mem,List.mem_map.mpr ⟨i,List.mem_range.mpr hi,rfl⟩⟩
    apply List.mem_flatMap.mpr
    refine ⟨(u,i),index,?_⟩
    by_cases hm : n∈modelBad u i
    · exact List.mem_append_left _ hm
    by_cases hf : n∈fourierBad u i
    · exact List.mem_append_right _ hf
    have ge : x≤u := by simp [starts] at mem; omega
    have good := counts u mem i hi n hs hn.2.1 hm hf
    have upper := tile_le_full (Nat.le_trans hu ge) (show 3*(H/3)≤H by omega) tile
    omega
  have sizes : ∀ ps : List (Nat×Nat), (ps.flatMap bad).length =
      (ps.map (fun (u,i) => (modelBad u i).length+(fourierBad u i).length)).sum := by
    intro ps
    induction ps with
    | nil => rfl
    | cons p ps ih => simp [bad,List.flatMap_cons,List.length_append,ih,Nat.add_assoc]
  exact (sizes _ ▸ nd.length_le_of_subset sub)

end AO2Transfer

namespace AO2Transfer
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
end AO2Transfer

namespace AO2Transfer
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

end AO2Transfer

namespace AO2Transfer
open Std Lean.Grind
open AO2Sieve (Prime)
attribute [local instance] Semiring.natCast
variable {K : Type} [Field K]

def primeEnvelope (p : Nat) : K := 2/((p-1:Nat):K)

theorem rowCap_product (C : K) (s : Factors) : rowCap C s=C*productOn s primeEnvelope := by
  suffices e : productOn s (primeEnvelope (K:=K))=2^s.length*(phi s:K)⁻¹ by
    rw [rowCap,e,Field.div_eq_mul_inv]; grind
  induction s with
  | nil => simp [productOn,phi,Semiring.natCast_one,Semiring.pow_zero,Field.inv_one,Semiring.mul_one]
  | cons p ps ih =>
    change primeEnvelope p*productOn ps primeEnvelope = 2^(ps.length+1)*(((p-1)*phi ps:Nat):K)⁻¹
    rw [ih,primeEnvelope,Field.div_eq_mul_inv,Semiring.natCast_mul,Field.inv_mul,Semiring.pow_succ]
    grind

variable [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]

private theorem envelope_pos (p : Nat) : 0≤primeEnvelope (K:=K) p := by
  unfold primeEnvelope
  by_cases zero : p-1=0
  · simp only [zero,Semiring.natCast_zero,Field.div_zero]; grind
  · have hp := OrderedRing.natCast_lt_natCast_of_lt (R:=K) 0 (p-1) (by omega)
    simp only [Semiring.natCast_zero] at hp
    have inv := Field.IsOrdered.inv_pos_iff.mpr hp
    rw [Field.div_eq_mul_inv]; grind

private theorem envelope_small (p : Nat) (hp : 3≤p) : primeEnvelope (K:=K) p≤1 := by
  have np := OrderedRing.natCast_le_natCast_of_le (R:=K) 2 (p-1) (by omega)
  have two : ((2:Nat):K)=(2:K) := by
    rw [show (2:Nat)=1+1 by rfl,Semiring.natCast_succ,Semiring.natCast_one]; grind
  rw [two] at np
  have pos : 0<((p-1:Nat):K) := by grind
  have inv := Field.IsOrdered.inv_pos_iff.mpr pos
  have h := OrderedRing.mul_le_mul_of_nonneg_right np (Std.le_of_lt inv)
  rwa [Field.mul_inv_cancel (by grind),← Field.div_eq_mul_inv] at h

def tiltedCost (pr : Factors) (number count k Q : Nat) (z C : K) :=
  z^k*((number^k:Nat):K)*((Q^k:Nat):K)*C^k +
    (count:K)*C^k*productOn pr
      (fun p => sumOn (masks k) (fun bs => (z*primeEnvelope p)^bs.count true))

theorem actual_budget (pr : Factors) (rows : List Factors) (k count Q : Nat) (z C : K)
    (nd : pr.Nodup) (rn : rows.Nodup) (big : ∀ p∈pr, 3≤p)
    (shape : ∀ s∈rows, s.Sublist pr ∧ s≠[] ∧ s.prod≤Q) (hz : 1≤z) (hc : 0≤C) :
    z^k*momentBudget rows (rowCap C) count k ≤ tiltedCost pr rows.length count k Q z C := by
  have sm (s : Factors) (hs : s∈rows) : productOn s (primeEnvelope (K:=K))≤1 := by
    have prod1 (ss : Factors) : productOn ss (fun _ => (1:K))=1 := by
      induction ss <;> simp_all [productOn,Semiring.one_mul]
    rw [← prod1 s]
    exact product_mono _ _ _ (fun p hp => ⟨envelope_pos p,envelope_small p (big p ((shape s hs).1.subset hp))⟩)
  have eq : rowCap C=fun s => C*productOn s primeEnvelope := funext (rowCap_product C)
  rw [eq]
  exact budget_euler pr rows k count Q primeEnvelope z C nd rn (fun p hp => by have := big p hp; omega)
    shape envelope_pos sm hz hc

/-- The two exceptions and the genuine-prime count using the tilted Euler product
directly. The even local density and all row envelopes are proved internally. -/
theorem centered_transfer {odds : Factors} (u h H start count t m Q : Nat) (pr : Factors) (rows : List Factors)
    (a w nu : Nat → K) (c d delta C norm B eps cap z : K)
    (hu : 2*h≤u) (hh : 3*h≤H) (even : t%2=0) (order : odds.Pairwise (·<·))
    (above : ∀ p∈odds, 2<p) (cp : (2::odds).Pairwise Nat.Coprime)
    (st : start%(2::odds).prod=t%(2::odds).prod)
    (tile : ∀ n∈samples start (2::odds).prod count, u<n ∧ n≤u+h)
    (unit : ∀ i∈primesLeft u h, unitAt (2::odds) i=true) (fam : Family (2::odds).prod rows)
    (nd : pr.Nodup) (rn : rows.Nodup) (big : ∀ p∈pr, 3≤p)
    (shape : ∀ s∈rows, s.Sublist pr ∧ s≠[] ∧ s.prod≤Q)
    (sand : Sandwich (2::odds) t rows (primesLeft u h) a norm delta C)
    (hz : 1≤z) (hC : 0≤C) (hd : 0≤d) (margin : 2*d≤delta) (hc : 0≤c) (he : 0<eps) (gap : 2*eps≤c*d)
    (minor : ∀ q∈right u h, nu q≤primeWeight w q)
    (pairCap : ∀ n∈samples start (2::odds).prod count, ∀ p∈primesLeft u h,
      Prime (n-p) → a p*w (n-p)≤cap)
    (g : ArcGrid (primesLeft u h) (right u h) (fun q => nu q-modelWeight (2::odds) rows c q) B)
    (outputs : samples start (2::odds).prod count ⊆ g.output) :
    ∃ modelBad fourierBad : List Nat,
      z^(2*m)*((modelBad.length:K)*d^(2*m)) ≤ tiltedCost pr rows.length count (2*m) Q z C ∧
      (fourierBad.length:K)*eps^2 ≤ B^2*sumOn (primesLeft u h) (fun p => (a p)^2) ∧
      ∀ n∈samples start (2::odds).prod count, n∉modelBad → n∉fourierBad →
        eps ≤ ((pairs u h n).length:K)*cap ∧
        ∃ p q, Prime p ∧ Prime q ∧ n=p+q ∧ centered n H p ∧ centered n H q := by
  obtain ⟨ng,D,sc,one⟩ := even_normalization even order above cp sand.norm_nonnegative sand.normalization
  have nz (ps : Factors) (pos : ∀ p∈ps, 0<p) : 0<ps.prod := by
    induction ps with
    | nil => decide
    | cons p ps ih => exact Nat.mul_pos (pos p (by simp)) (ih (fun q hq => pos q (by simp [hq])))
  have wp := nz (2::odds) (fun p hp => by rcases List.mem_cons.mp hp with rfl | h; decide; have := above p h; omega)
  obtain ⟨P,F,pm,em,pairs⟩ := centered_goldbach u h H start count t m (2::odds) rows a w nu
    c d delta C norm D B eps cap hu hh wp st tile unit fam sand ng sc one hd margin hc he gap minor pairCap g outputs
  exact ⟨P,F,Std.le_trans (OrderedRing.mul_le_mul_of_nonneg_left pm (pow_pos_or_zero (by grind) (2*m)))
    (actual_budget pr rows (2*m) count Q z C nd rn big shape hz hC),em,pairs⟩

end AO2Transfer

namespace AO2Transfer
open Std Lean.Grind
attribute [local instance] Semiring.natCast
variable {K : Type} [Field K]

def column (k : Nat) (v : K) := sumOn (masks k) (fun bs => v^bs.count true)

private theorem boolean_step (k : Nat) (f : List Bool → K) :
    sumOn (tuples [false,true] (k+1)) f =
    sumOn (tuples [false,true] k) (fun s => f (false::s))+
    sumOn (tuples [false,true] k) (fun s => f (true::s)) := by
  simp [tuples,List.flatMap_cons,List.flatMap_nil,sappend,smap]

private theorem binomial_total (k : Nat) (v : K) :
    sumOn (tuples [false,true] k) (fun s => v^s.count true)=(1+v)^k := by
  induction k with
  | zero => simp [tuples,Semiring.pow_zero,Semiring.add_zero]
  | succ k ih =>
    rw [boolean_step]
    simp only [List.count_cons,beq_self_eq_true,↓reduceIte,
      Nat.add_one,Semiring.pow_succ]
    rw [show (fun s : List Bool => v^s.count true*v)=(fun s => v*v^s.count true)
      by funext s; grind,smul,ih]; grind

private theorem one_column (k : Nat) :
    sumOn (tuples [false,true] k) (fun s => if s.count true=0 then (1:K) else 0)=1 ∧
    sumOn (tuples [false,true] k) (fun s => if s.count true=1 then (1:K) else 0)=(k:K) := by
  induction k with
  | zero => simp [tuples,Semiring.add_zero,Semiring.natCast_zero]
  | succ k ih =>
    rw [boolean_step,boolean_step]
    simp only [List.count_cons,beq_self_eq_true,↓reduceIte,
      Nat.add_one,Nat.succ_ne_zero,Nat.succ_inj,ih.1,sconst,
      Semiring.mul_zero,Semiring.add_zero,Semiring.natCast_succ]
    grind

theorem column_polynomial (k : Nat) (v : K) : column k v+(k:K)*v=(1+v)^k := by
  unfold column masks
  have same : (fun s : List Bool => s.count true != 1)=(fun s => decide (s.count true≠1)) := by
    funext s; by_cases e : s.count true=1 <;> simp [e]
  rw [same,sfilter,← binomial_total]
  have aux : (k:K)*v=sumOn (tuples [false,true] k) (fun s => if s.count true=1 then v else 0) := by
    rw [CommSemiring.mul_comm,← (one_column (K:=K) k).2,← smul]
    apply scongr; intro s _
    split <;> grind
  rw [aux,← sadd]
  apply scongr; intro s _
  by_cases e : s.count true=1 <;> simp [e,Semiring.pow_one,Semiring.add_zero] <;> grind

variable [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]

private theorem small_power (k : Nat) (v : K) (hv : 0≤v) :
    (1+v)^k*(1-(k:K)*v)≤1 := by
  induction k with
  | zero => simp [Semiring.pow_zero,Semiring.natCast_zero,Semiring.zero_mul]; grind
  | succ k ih =>
    rw [Semiring.pow_succ,Semiring.natCast_succ]
    have sq := OrderedRing.mul_nonneg hv hv
    have pos : 0≤(k:K)+1 := by have n : 0≤(k:K) := OrderedRing.natCast_nonneg; grind
    have h := OrderedRing.mul_nonneg pos sq
    have step : (1+v)*(1-((k:K)+1)*v)≤1-(k:K)*v := by grind
    have scaled := OrderedRing.mul_le_mul_of_nonneg_left step (pow_pos_or_zero (show 0≤1+v by grind) k)
    grind

theorem column_quadratic (k : Nat) (v : K) (hv : 0≤v) (small : 2*(k:K)*v≤1) :
    column k v ≤ 1+2*((k:K)*v)^2 := by
  have total := column_polynomial k v
  have h := small_power k v hv
  let a : K := (k:K)*v
  change column k v+a=(1+v)^k at total
  change (1+v)^k*(1-a)≤1 at h
  rw [Semiring.mul_assoc] at small
  change 2*a≤1 at small
  change column k v≤1+2*a^2
  have cmp : 0≤1-2*a := by grind
  have sq := OrderedRing.sq_nonneg (a:=a)
  have mul := OrderedRing.mul_nonneg cmp sq
  apply Classical.byContradiction
  intro bad
  have lt : 1+2*a^2<column k v := by grind
  have strict := OrderedRing.mul_lt_mul_of_pos_right lt (show 0<1-a by grind)
  rw [← total] at h
  grind

private theorem bernoulli (k : Nat) (v : K) (hv : 0≤v) : 1+(k:K)*v≤(1+v)^k := by
  induction k with
  | zero => simp [Semiring.natCast_zero,Semiring.zero_mul,Semiring.add_zero,Semiring.pow_zero]
  | succ k ih =>
    rw [Semiring.pow_succ,Semiring.natCast_succ]
    have cmp := OrderedRing.mul_le_mul_of_nonneg_right ih (show 0≤1+v by grind)
    have nk : 0≤(k:K) := OrderedRing.natCast_nonneg
    have quad := OrderedRing.mul_nonneg nk (OrderedRing.mul_nonneg hv hv)
    grind

private theorem varying_power {α : Type} (xs : List α) (f : α → K) (h : ∀ i∈xs, 0≤f i) :
    productOn xs (fun i => 1+f i)*(1-sumOn xs f)≤1 := by
  induction xs with
  | nil => simp [productOn,Semiring.one_mul]; grind
  | cons i xs ih =>
    have hp := h i (by simp)
    have pos := fun j (hj : j∈xs) => h j (by simp [hj])
    have rest := ih pos
    have sp := snonneg pos
    have pp := product_nonneg xs (fun i => 1+f i) (fun j hj => by have := pos j hj; grind)
    have q := OrderedRing.mul_nonneg hp hp
    have c := OrderedRing.mul_nonneg hp sp
    have step : (1+f i)*(1-(f i+sumOn xs f))≤1-sumOn xs f := by grind
    have mult := OrderedRing.mul_le_mul_of_nonneg_left step pp
    change ((1+f i)*productOn xs (fun j => 1+f j))*(1-sumOn (i::xs) f)≤1
    rw [scons]; grind

/-- Rational version of the exponential Euler-product bound. The sum assumption
is checked by a telescoping inverse-square estimate below. -/
theorem column_product {α : Type} (xs : List α) (k : Nat) (v : α → K)
    (pos : ∀ i∈xs, 0≤v i) (small : ∀ i∈xs, 2*(k:K)*v i≤1)
    (total : 2*sumOn xs (fun i => 2*(k:K)*(v i)^2)≤1) :
    productOn xs (fun i => column k (v i))≤(2:K)^k := by
  let f := fun i => 2*(k:K)*(v i)^2
  have nk : 0≤(k:K) := OrderedRing.natCast_nonneg
  have fp (i : α) : 0≤f i := by
    have h := OrderedRing.mul_nonneg nk (OrderedRing.sq_nonneg (a:=v i))
    dsimp [f]; grind
  have one (i : α) (hi : i∈xs) : 0≤column k (v i) ∧ column k (v i)≤(1+f i)^k := by
    refine ⟨snonneg (fun _ _ => pow_pos_or_zero (pos i hi) _),?_⟩
    have c := column_quadratic k (v i) (pos i hi) (small i hi)
    have b := bernoulli k (f i) (fp i)
    dsimp [f] at *; grind
  have cmp := product_mono xs _ _ one
  have poweq (ys : List α) : productOn ys (fun i => (1+f i)^k)=(productOn ys (fun i => 1+f i))^k := by
    induction ys with
    | nil => simp [productOn,Semiring.one_pow]
    | cons j ys ih =>
      change (1+f j)^k*productOn ys _=((1+f j)*productOn ys _)^k
      rw [ih,CommSemiring.mul_pow]
  rw [poweq] at cmp
  have var := varying_power xs f (fun i _ => fp i)
  have pp := product_nonneg xs (fun i => 1+f i) (fun j _ => by have := fp j; grind)
  have h : productOn xs (fun i => 1+f i)≤2 := by
    change 2*sumOn xs f≤1 at total
    apply Classical.byContradiction; intro no
    have strict := OrderedRing.mul_lt_mul_of_pos_right
      (show (2:K)<productOn xs (fun i => 1+f i) by grind) (show 0<1-sumOn xs f by grind)
    grind
  exact Std.le_trans cmp (pow_mono pp h k)

private theorem inverse_step {a b : K} (ap : 0<a) (bp : 0<b) (gap : a+1≤b) :
    b⁻¹^2+b⁻¹ ≤ a⁻¹ := by
  have ai := Field.mul_inv_cancel (show a≠0 by grind)
  have bi := Field.mul_inv_cancel (show b≠0 by grind)
  have mul1 := OrderedRing.mul_le_mul_of_nonneg_right gap (show 0≤b by grind)
  have ab : a*(1+b)≤b*b := by grind
  have exact₁ : (b⁻¹^2+b⁻¹)*(a*(b*b))=a*(1+b) := by
    have e₁ : b⁻¹^2*(b*b)=(b*b⁻¹)*(b*b⁻¹) := by grind
    have e₂ : b⁻¹*(b*b)=b*(b*b⁻¹) := by grind
    have e₃ : (b⁻¹^2+b⁻¹)*(b*b)=(b*b⁻¹)*(b*b⁻¹)+b*(b*b⁻¹) := by grind
    have := congrArg (fun x => a*x) e₃
    simp only [bi,Semiring.mul_one] at this; grind
  have exact₂ : a⁻¹*(a*(b*b))=b*b := by
    calc
      _ = (a*a⁻¹)*(b*b) := by grind
      _ = _ := by rw [ai,Semiring.one_mul]
  apply Classical.byContradiction; intro no
  have strict := OrderedRing.mul_lt_mul_of_pos_right (show a⁻¹<b⁻¹^2+b⁻¹ by grind)
    (OrderedRing.mul_pos ap (OrderedRing.mul_pos bp bp))
  rw [exact₁,exact₂] at strict; grind

theorem square_tail (pr : Factors) (b : Nat) (bpos : 0<b) (inc : pr.Pairwise (·<·))
    (large : ∀ p∈pr, b+1<p) :
    sumOn pr (fun p => (((p-1:Nat):K)⁻¹)^2)≤(b:K)⁻¹ := by
  induction pr generalizing b with
  | nil =>
    have n := OrderedRing.natCast_lt_natCast_of_lt (R:=K) 0 b bpos
    simp only [Semiring.natCast_zero] at n
    exact Std.le_of_lt (Field.IsOrdered.inv_pos_iff.mpr n)
  | cons p pr ih =>
    have hp := large p (by simp)
    obtain ⟨after,order⟩ := List.pairwise_cons.mp inc
    have tail := ih (p-1) (by omega) order (fun q hq => by have := after q hq; omega)
    have bn := OrderedRing.natCast_lt_natCast_of_lt (R:=K) 0 b bpos
    have pn := OrderedRing.natCast_lt_natCast_of_lt (R:=K) 0 (p-1) (by omega)
    have gap := OrderedRing.natCast_le_natCast_of_le (R:=K) (b+1) (p-1) (by omega)
    simp only [Semiring.natCast_zero,Semiring.natCast_succ] at *
    have step := inverse_step bn pn gap
    rw [scons]; grind

/-- The Euler product costs at most two to the moment order. The parameter b can
be floor(w)-1; the only large denominators are subproducts of primes above w. -/
theorem euler_concentration (pr : Factors) (k b : Nat) (z : K) (hz : 1≤z)
    (bpos : 0<b) (inc : pr.Pairwise (·<·)) (large : ∀ p∈pr, b+1<p)
    (momentSize : 16*(k:K)*z^2≤(b:K)) :
    productOn pr (fun p => column k (z*primeEnvelope p))≤(2:K)^k := by
  let v (p : Nat) : K := z*primeEnvelope p
  have bn := OrderedRing.natCast_lt_natCast_of_lt (R:=K) 0 b bpos
  simp only [Semiring.natCast_zero] at bn
  have nk : 0≤(k:K) := OrderedRing.natCast_nonneg
  have zn : 0≤z := by grind
  have zz := OrderedRing.mul_nonneg zn (show 0≤z-1 by grind)
  have zz' := OrderedRing.mul_nonneg nk (show 0≤16*z^2-4*z by grind)
  have up : 4*(k:K)*z≤(b:K) := by grind
  have positive (p : Nat) (hp : p∈pr) : 0<((p-1:Nat):K) := by
    have := large p hp
    have n := OrderedRing.natCast_lt_natCast_of_lt (R:=K) 0 (p-1) (by omega)
    simpa only [Semiring.natCast_zero] using n
  have pos (p : Nat) (hp : p∈pr) : 0≤v p := by
    have hi := Field.IsOrdered.inv_pos_iff.mpr (positive p hp)
    have mul := OrderedRing.mul_nonneg zn (Std.le_of_lt hi)
    dsimp [v,primeEnvelope]; rw [Field.div_eq_mul_inv]; grind
  have small (p : Nat) (hp : p∈pr) : 2*(k:K)*v p≤1 := by
    have np := large p hp
    have bottom := OrderedRing.natCast_le_natCast_of_le (R:=K) b (p-1) (by omega)
    have ip := positive p hp
    have scale := OrderedRing.mul_le_mul_of_nonneg_right (Std.le_trans up bottom)
      (Std.le_of_lt (Field.IsOrdered.inv_pos_iff.mpr ip))
    rw [Field.mul_inv_cancel (by grind)] at scale
    dsimp [v,primeEnvelope]; rw [Field.div_eq_mul_inv]; grind
  have tail := square_tail (K:=K) pr b bpos inc large
  have whole := OrderedRing.mul_le_mul_of_nonneg_left tail
      (show 0≤16*(k:K)*z^2 by have := OrderedRing.mul_nonneg nk (OrderedRing.sq_nonneg (a:=z)); grind)
  have size := OrderedRing.mul_le_mul_of_nonneg_right momentSize
      (Std.le_of_lt (Field.IsOrdered.inv_pos_iff.mpr bn))
  rw [Field.mul_inv_cancel (by grind)] at size
  have eq (p : Nat) : 2*(k:K)*(v p)^2 = (8*(k:K)*z^2)*(((p-1:Nat):K)⁻¹)^2 := by
    dsimp [v,primeEnvelope]; rw [Field.div_eq_mul_inv]; grind
  apply column_product pr k v pos small
  rw [scongr (fun p _ => eq p),smul]; grind

def concentrationCost (number count k Q : Nat) (z C : K) :=
  z^k*((number^k:Nat):K)*((Q^k:Nat):K)*C^k + (count:K)*(2*C)^k

theorem tilted_concentration (pr : Factors) (number count k Q b : Nat) (z C : K) (hz : 1≤z) (hc : 0≤C)
    (bpos : 0<b) (inc : pr.Pairwise (·<·)) (large : ∀ p∈pr, b+1<p)
    (momentSize : 16*(k:K)*z^2≤(b:K)) :
    tiltedCost pr number count k Q z C≤concentrationCost number count k Q z C := by
  have e := euler_concentration pr k b z hz bpos inc large momentSize
  have sc := OrderedRing.mul_le_mul_of_nonneg_left e
    (OrderedRing.mul_nonneg (OrderedRing.natCast_nonneg (a:=count) (R:=K)) (pow_pos_or_zero hc k))
  unfold tiltedCost concentrationCost
  unfold column at sc
  rw [CommSemiring.mul_pow]; grind

open AO2Sieve (Prime)

/-- The centered pair count with a geometric exceptional-set bound and an explicit incomplete-period remainder. -/
theorem centered_concentration {odds : Factors} (u h H start count t m Q b : Nat) (pr : Factors) (rows : List Factors)
    (a w nu : Nat → K) (c d delta C norm B eps cap z : K)
    (hu : 2*h≤u) (hh : 3*h≤H) (even : t%2=0) (order : odds.Pairwise (·<·))
    (above : ∀ p∈odds, 2<p) (cp : (2::odds).Pairwise Nat.Coprime)
    (st : start%(2::odds).prod=t%(2::odds).prod)
    (tile : ∀ n∈samples start (2::odds).prod count, u<n ∧ n≤u+h)
    (unit : ∀ i∈primesLeft u h, unitAt (2::odds) i=true) (fam : Family (2::odds).prod rows)
    (nd : pr.Nodup) (rn : rows.Nodup) (big : ∀ p∈pr, 3≤p)
    (shape : ∀ s∈rows, s.Sublist pr ∧ s≠[] ∧ s.prod≤Q)
    (bpos : 0<b) (inc : pr.Pairwise (·<·)) (large : ∀ p∈pr, b+1<p)
    (momentSize : 16*((2*m:Nat):K)*z^2≤(b:K))
    (sand : Sandwich (2::odds) t rows (primesLeft u h) a norm delta C)
    (hz : 1≤z) (hC : 0≤C) (hd : 0≤d) (margin : 2*d≤delta) (hc : 0≤c) (he : 0<eps) (gap : 2*eps≤c*d)
    (minor : ∀ q∈right u h, nu q≤primeWeight w q)
    (pairCap : ∀ n∈samples start (2::odds).prod count, ∀ p∈primesLeft u h,
      Prime (n-p) → a p*w (n-p)≤cap)
    (g : ArcGrid (primesLeft u h) (right u h) (fun q => nu q-modelWeight (2::odds) rows c q) B)
    (outputs : samples start (2::odds).prod count ⊆ g.output) :
    ∃ modelBad fourierBad : List Nat,
      z^(2*m)*((modelBad.length:K)*d^(2*m)) ≤ concentrationCost rows.length count (2*m) Q z C ∧
      (fourierBad.length:K)*eps^2 ≤ B^2*sumOn (primesLeft u h) (fun p => (a p)^2) ∧
      ∀ n∈samples start (2::odds).prod count, n∉modelBad → n∉fourierBad →
        eps ≤ ((pairs u h n).length:K)*cap ∧
        ∃ p q, Prime p ∧ Prime q ∧ n=p+q ∧ centered n H p ∧ centered n H q := by
  obtain ⟨P,F,pm,em,countPairs⟩ := centered_transfer u h H start count t m Q pr rows a w nu
    c d delta C norm B eps cap z hu hh even order above cp st tile unit fam nd rn big shape
    sand hz hC hd margin hc he gap minor pairCap g outputs
  exact ⟨P,F,Std.le_trans pm (tilted_concentration pr rows.length count (2*m) Q b z C hz hC
    bpos inc large momentSize),em,countPairs⟩

end AO2Transfer

namespace AO2Transfer
open Std Lean.Grind AO2Sieve
attribute [local instance] Semiring.natCast
variable {K : Type} [Field K] [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]

def sliceSamples (u h W i : Nat) := samples (u+1+i) W (bucketCount h W i)

/-- Measured inputs on one physical tile and one even progression.
The two allowances are compared with the explicit analytical error budgets. -/
structure SliceInputs (odds : Factors) (u h i k mLimit fLimit : Nat)
    (c : K) (nu : Nat → K → Nat → K) where
  height : Nat
  mult : K
  m : Nat
  Q : Nat
  b : Nat
  pr : Factors
  rows : List Factors
  a : Nat→K
  w : Nat→K
  d : K
  delta : K
  C : K
  norm : K
  B : K
  eps : K
  cap : K
  z : K
  unit : ∀ p∈primesLeft u h, unitAt (2::odds) p=true
  fam : Family (2::odds).prod rows
  nd : pr.Nodup
  rn : rows.Nodup
  big : ∀ p∈pr, 3≤p
  shape : ∀ s∈rows, s.Sublist pr ∧ s≠[] ∧ s.prod≤Q
  bpos : 0<b
  inc : pr.Pairwise (·<·)
  large : ∀ p∈pr, b+1<p
  momentSize : 16*((2*m:Nat):K)*z^2≤(b:K)
  sand : Sandwich (2::odds) (u+1+i) rows (primesLeft u h) a norm delta C
  hz : 1≤z
  hC : 0≤C
  hd : 0≤d
  margin : 2*d≤delta
  he : 0<eps
  gap : 2*eps≤c*d
  hm : 0≤mult
  logFloor : ∀ q∈right u h, Nat.Prime q → mult≤w q
  pairCap : ∀ n∈sliceSamples u h (2::odds).prod i, ∀ p∈primesLeft u h,
    Nat.Prime (n-p) → a p*w (n-p)≤cap
  capPos : 0<cap
  floorBound : (k:K)*cap≤eps
  grid : ArcGrid (primesLeft u h) (right u h)
    (fun q => nu height mult q-modelWeight (2::odds) rows c q) B
  outputs : sliceSamples u h (2::odds).prod i ⊆ grid.output
  modelBound : concentrationCost rows.length (bucketCount h (2::odds).prod i) (2*m) Q z C <
    z^(2*m)*(((mLimit+1:Nat):K)*d^(2*m))
  fourierBound : B^2*sumOn (primesLeft u h) (fun p => (a p)^2) <
    ((fLimit+1:Nat):K)*eps^2

private theorem count_at_most {n k : Nat} {a b value : K} (ha : 0≤a) (hb : 0≤b)
    (hp : a*((n:K)*b)≤value) (limit : value<a*(((k+1:Nat):K)*b)) : n≤k := by
  by_cases enough : n≤k
  · exact enough
  · have h := OrderedRing.natCast_le_natCast_of_le (R:=K) (k+1) n (by omega)
    have m := OrderedRing.mul_le_mul_of_nonneg_left (OrderedRing.mul_le_mul_of_nonneg_right h hb) ha
    grind

private theorem count_at_least {n k : Nat} {cap : K} (hc : 0<cap)
    (mass : (k:K)*cap≤(n:K)*cap) : k≤n := by
  by_cases enough : k≤n
  · exact enough
  · have h := OrderedRing.natCast_lt_natCast_of_lt (R:=K) n k (by omega)
    have m := OrderedRing.mul_lt_mul_of_pos_right h hc
    grind

theorem slice_counts {odds : Factors} {u h H i k mLimit fLimit : Nat}
    {c : K} {nu : Nat→K→Nat→K} (v : SliceInputs odds u h i k mLimit fLimit c nu)
    (wp : 0<(2::odds).prod) (origin : 2*h≤u) (width : 3*h≤H) (even : (u+1+i)%2=0)
    (ord : odds.Pairwise (·<·)) (above : ∀ p∈odds, 2<p) (cp : (2::odds).Pairwise Nat.Coprime)
    (hc : 0≤c) (minor : ∀ q∈right u h, nu v.height v.mult q≤primeWeight v.w q) :
    ∃ P F : List Nat, P.length≤mLimit ∧ F.length≤fLimit ∧ ∀ n∈sliceSamples u h (2::odds).prod i,
      n∉P → n∉F → k≤(pairs u h n).length := by
  obtain ⟨P,F,mp,fp,good⟩ := centered_concentration u h H (u+1+i)
    (bucketCount h (2::odds).prod i) (u+1+i) v.m v.Q v.b v.pr v.rows v.a v.w
    (nu v.height v.mult) c v.d v.delta v.C v.norm v.B v.eps v.cap v.z
    origin width even ord above cp rfl (fun _ => bucket_inside wp) v.unit v.fam v.nd v.rn v.big
    v.shape v.bpos v.inc v.large v.momentSize v.sand v.hz v.hC v.hd v.margin hc v.he v.gap minor
    v.pairCap v.grid v.outputs
  have one : (0:K)≤1 := OrderedRing.zero_le_one
  have model := count_at_most (pow_pos_or_zero (Std.le_trans one v.hz) _) (pow_pos_or_zero v.hd _) mp v.modelBound
  have fourier := count_at_most one (OrderedRing.sq_nonneg (a:=v.eps))
    (by simpa only [Semiring.one_mul] using fp) (by simpa only [Semiring.one_mul] using v.fourierBound)
  exact ⟨P,F,model,fourier,fun n hn hp hf => count_at_least v.capPos
    (Std.le_trans v.floorBound (good n hn hp hf).1)⟩

private theorem even_origin {odds : Factors} {u h i n : Nat}
    (hn : n∈sliceSamples u h (2::odds).prod i) (even : n%2=0) : (u+1+i)%2=0 := by
  obtain ⟨j,_,e⟩ := List.mem_map.mp hn
  change u+1+i+(2::odds).prod*j=n at e
  rw [←e,List.prod_cons,Nat.mul_assoc] at even
  simpa using even

/-- Exact full-interval transfer. Only even progressions require input data. -/
theorem window_from_slices {odds : Factors} {x H k : Nat} (big : 12≤H) (hu : 2*(H/3)≤x)
    (wp : 0<(2::odds).prod) (ord : odds.Pairwise (·<·)) (above : ∀ p∈odds, 2<p)
    (cp : (2::odds).Pairwise Nat.Coprime) (mLimit fLimit : Nat→Nat→Nat)
    (c : K) (nu : Nat→K→Nat→K) (hc : 0≤c)
    (data : ∀ u∈starts x H, ∀ i<(2::odds).prod, (u+1+i)%2=0 →
      SliceInputs odds u (H/3) i k (mLimit u i) (fLimit u i) c nu)
    (minor : ∀ (u h height : Nat) (mult : K) (w : Nat→K), 0≤mult →
      (∀ q∈right u h, Nat.Prime q → mult≤w q) → ∀ q∈right u h, nu height mult q≤primeWeight w q) :
    (deficient x H k).length ≤ ((classIndices x H (2::odds).prod).map
      (fun (u,i) => mLimit u i+fLimit u i)).sum := by
  classical
  have localLists : ∀ u i, ∃ P F : List Nat, P.length≤mLimit u i ∧ F.length≤fLimit u i ∧
      (u∈starts x H → i<(2::odds).prod → ∀ n∈sliceSamples u (H/3) (2::odds).prod i,
       n%2=0 → n∉P → n∉F → k≤(pairs u (H/3) n).length) := by
    intro u i
    by_cases active : u∈starts x H ∧ i<(2::odds).prod ∧ (u+1+i)%2=0
    · let v := data u active.1 i active.2.1 active.2.2
      have orig : x≤u := by have hm:=active.1; simp [starts] at hm; omega
      obtain ⟨P,F,mb,fb,g⟩ := slice_counts v wp (Nat.le_trans hu orig)
        (show 3*(H/3)≤H by omega) active.2.2 ord above cp hc
        (minor u (H/3) v.height v.mult v.w v.hm v.logFloor)
      exact ⟨P,F,mb,fb,fun _ _ n hn _ => g n hn⟩
    · refine ⟨[],[],Nat.zero_le _,Nat.zero_le _,?_⟩
      intro hm hi n hn even _ _
      exact (active ⟨hm,hi,even_origin hn even⟩).elim
  let P := fun u i => Classical.choose (localLists u i)
  let F := fun u i => Classical.choose (Classical.choose_spec (localLists u i))
  have spec := fun u i => Classical.choose_spec (Classical.choose_spec (localLists u i))
  have exc := interval_exception_count big wp hu P F
    (fun u hm i hi n hn => (spec u i).2.2 hm hi n hn)
  apply Nat.le_trans exc
  generalize classIndices x H (2::odds).prod = ls
  induction ls with
  | nil => exact Nat.le_refl _
  | cons p ps ih =>
    change (P p.1 p.2).length+(F p.1 p.2).length+_≤mLimit p.1 p.2+fLimit p.1 p.2+_
    exact Nat.add_le_add (Nat.add_le_add (spec p.1 p.2).1 (spec p.1 p.2).2.1) ih

end AO2Transfer
