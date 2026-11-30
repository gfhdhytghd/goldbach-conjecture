import UnconditionalSub916Centered1Plus1.Endpoint

namespace Sub916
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

open UnconditionalSub916Centered1Plus1 (Prime)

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

end Sub916
