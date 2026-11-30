import Sub55CenteredGoldbach1Plus1.IntervalCount
import Sub55CenteredGoldbach1Plus1.Concentration

namespace AJ3
open Std Lean.Grind Sub55CenteredGoldbach1Plus1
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

end AJ3
