import UnconditionalSub916Centered1Plus1.Arithmetic
import UnconditionalSub916Centered1Plus1.Transfer
import UnconditionalSub916Centered1Plus1.Fourier
import UnconditionalSub916Centered1Plus1.Windows

namespace Sub916
open Std Lean.Grind
open UnconditionalSub916Centered1Plus1 (Prime)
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
end Sub916
