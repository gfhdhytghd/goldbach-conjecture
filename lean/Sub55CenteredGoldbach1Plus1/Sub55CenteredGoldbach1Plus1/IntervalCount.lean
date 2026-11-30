import Sub55CenteredGoldbach1Plus1.Goldbach

namespace AJ3
open Sub55CenteredGoldbach1Plus1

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

end AJ3
