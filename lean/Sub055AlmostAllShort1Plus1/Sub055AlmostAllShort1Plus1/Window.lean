import Sub055AlmostAllShort1Plus1.Reflection

namespace Sub055AlmostAllShort1Plus1

def richTargets (U h Y t : Nat) :=
  (evenTargets U h).filter fun n => decide (t ≤ (primeSummands Y n).length)

private theorem rich_append (U h k Y t : Nat) :
    richTargets U (h+k) Y t = richTargets U h Y t ++ richTargets (U+h) k Y t := by
  simp only [richTargets,evenTargets,← List.filter_append]
  rw [show U+h+1=U+1+h by omega,List.range'_append_1]

private theorem tile_count {U h Y t B k : Nat}
    (good : ∀ j < k, h/2 ≤ B*(richTargets (U+j*h) h Y t).length) :
    k*(h/2) ≤ B*(richTargets U (k*h) Y t).length := by
  induction k with
  | zero => simp
  | succ k ih =>
    have prev := ih (fun j hj => good j (by omega))
    have last := good k (by omega)
    simp only [Nat.succ_mul,rich_append,List.length_append,Nat.mul_add]
    exact Nat.add_le_add prev last

/-- Quantitative hypotheses on individual prime supplies and the sieve upper moment.
The threshold is common to every block of the original window. -/
structure BlockSupply (U h Y t B k : Nat) (qs : List Nat) (near : Nat → List Nat) : Prop where
  distinct : qs.Nodup
  long : ∀ q ∈ qs, q.Prime ∧ 2 < q
  noRepeat : ∀ q ∈ qs, (near q).Nodup
  supply : ∀ q ∈ qs, k ≤ (near q).length
  sites : ∀ q ∈ qs, ∀ p ∈ near q, p.Prime ∧ 2 < p ∧ Y < p ∧ p ≤ 2*Y ∧ U < q+p ∧ q+p ≤ U+h
  firstBudget : 2*t*(evenTargets U h).length ≤ qs.length*k
  second : moment (evenTargets U h) (fun n => (primeSummands Y n).length^2) ≤
    B*(evenTargets U h).length*(t*t)

/-- Gluing the disjoint blocks with arbitrary final remainder. The conclusion
gives a fixed fraction of the full window and logarithmic multiplicity in each row. -/
theorem rich_window {U H h Y C B : Nat} (hh : 2 ≤ h) (fits : h ≤ H) (hb : 0 < B)
    (blocks : ∀ j < H/h, ∃ k qs near,
      BlockSupply (U+j*h) h Y (countLevel U H Y C) B k qs near) :
    ∃ ns : List Nat, ns.Nodup ∧ H ≤ 6*B*ns.length ∧
      ∀ n ∈ ns, U < n ∧ n ≤ U+H ∧ n%2=0 ∧
        ∃ ps : List Nat, ps.Nodup ∧ Y ≤ logScale U H C * ps.length ∧
          ∀ p ∈ ps, Y < p ∧ p ≤ 2*Y ∧ ∃ q, Nat.Prime p ∧ Nat.Prime q ∧ p+q=n := by
  let t := countLevel U H Y C
  let ns := richTargets U H Y t
  have good (j : Nat) (hj : j < H/h) : h/2 ≤ B*(richTargets (U+j*h) h Y t).length := by
    obtain ⟨k,qs,near,s⟩ := blocks j hj
    have reflected := reflected_first_moment qs near s.distinct s.long s.noRepeat s.supply s.sites
    have prop := binary_prime_multiplicity hb (show 0<t by simp [t,countLevel])
      (Nat.le_trans s.firstBudget reflected) s.second
    exact Nat.le_trans (half_window _ _) prop
  have tile := tile_count good
  have split : H/h*h + H%h = H := by
    simpa [Nat.mul_comm,Nat.add_comm] using Nat.mod_add_div H h
  have incl : (richTargets U (H/h*h) Y t).length ≤ ns.length := by
    dsimp [ns]
    conv => rhs; rw [← split,rich_append,List.length_append]
    omega
  have hpos : 0<h := by omega
  have kpos : 1 ≤ H/h := (Nat.le_div_iff_mul_le hpos).mpr (by simpa using fits)
  have kh := Nat.mul_le_mul_right h kpos
  have rem := Nat.mod_lt H hpos
  have big : H ≤ 2*(H/h*h) := by simp only [Nat.one_mul] at kh; omega
  have half := Nat.mul_le_mul_left (H/h) (show h ≤ 3*(h/2) by omega)
  have bound : H ≤ 6*B*ns.length := by
    have cap := Nat.le_trans tile (Nat.mul_le_mul_left B incl)
    have cover := Nat.le_trans big (Nat.mul_le_mul_left 2 half)
    have six := Nat.mul_le_mul_left 6 cap
    calc
      H ≤ 2*(H/h*(3*(h/2))) := cover
      _ = 6*(H/h*(h/2)) := by grind only
      _ ≤ 6*(B*ns.length) := six
      _ = _ := by grind only
  have nd : (evenTargets U H).Nodup := (List.nodup_range' _).filter _
  refine ⟨ns,nd.filter _,bound,?_⟩
  intro n hn
  obtain ⟨mem,rich⟩ := List.mem_filter.mp hn
  obtain ⟨left,right,parity⟩ := mem_evenTargets.mp mem
  have level : t ≤ (primeSummands Y n).length := of_decide_eq_true rich
  exact ⟨left,right,parity,primeSummands Y n,primeSummands_nodup _ _,
    Nat.le_trans (countLevel_spec U H Y C) (Nat.mul_le_mul_left _ level),fun _ hp => mem_primeSummands.mp hp⟩

def poorTargets (U h Y t : Nat) :=
  (evenTargets U h).filter fun n => decide ((primeSummands Y n).length < t)

private theorem poor_append (U h k Y t : Nat) :
    poorTargets U (h+k) Y t = poorTargets U h Y t ++ poorTargets (U+h) k Y t := by
  simp only [poorTargets,evenTargets,← List.filter_append]
  rw [show U+h+1=U+1+h by omega,List.range'_append_1]

private theorem tile_poor {U h Y t K k : Nat}
    (est : ∀ j < k, K*(poorTargets (U+j*h) h Y t).length ≤ h) :
    K*(poorTargets U (k*h) Y t).length ≤ k*h := by
  induction k with
  | zero => simp [poorTargets,evenTargets]
  | succ k ih =>
    have prev := ih (fun j hj => est j (by omega))
    have last := est k (by omega)
    simp only [Nat.succ_mul,poor_append,List.length_append,Nat.mul_add]
    exact Nat.add_le_add prev last

/-- Local exceptional budgets give a global budget on the original half-open
window. K can be an arbitrary power of the integer logarithm. -/
theorem almost_all_window {U H h Y C K : Nat} (hp : 0 < h) (fits : h ≤ H)
    (blocks : ∀ j < H/h+1, ∃ bad : List Nat, K*bad.length ≤ h ∧
      ∀ n ∈ evenTargets (U+j*h) h, n ∉ bad →
      countLevel U H Y C ≤ (primeSummands Y n).length) :
    ∃ bad : List Nat, bad.Nodup ∧ K*bad.length ≤ 2*H ∧
      ∀ n ∈ evenTargets U H, n ∉ bad → ∃ ps : List Nat, ps.Nodup ∧
        Y ≤ logScale U H C * ps.length ∧
        ∀ p ∈ ps, Y < p ∧ p ≤ 2*Y ∧ ∃ q, Nat.Prime p ∧ Nat.Prime q ∧ p+q=n := by
  let t := countLevel U H Y C
  let bad := poorTargets U H Y t
  have nd (v l : Nat) : (poorTargets v l Y t).Nodup := by
    have base : (evenTargets v l).Nodup := (List.nodup_range' _).filter _
    exact base.filter _
  have localBound (j : Nat) (hj : j < H/h+1) :
      K*(poorTargets (U+j*h) h Y t).length ≤ h := by
    obtain ⟨xs,limit,large⟩ := blocks j hj
    have sub : poorTargets (U+j*h) h Y t ⊆ xs := by
      intro n hn
      obtain ⟨target,small⟩ := List.mem_filter.mp hn
      have small' : (primeSummands Y n).length < t := of_decide_eq_true small
      exact Classical.byContradiction fun missing => (Nat.not_lt_of_ge (large n target missing)) small'
    exact Nat.le_trans (Nat.mul_le_mul_left K ((nd _ _).length_le_of_subset sub)) limit
  have mass := tile_poor localBound
  have rem := Nat.mod_lt H hp
  have split : H/h*h + H%h = H := by
    simpa [Nat.mul_comm,Nat.add_comm] using Nat.mod_add_div H h
  have bounds : H ≤ (H/h+1)*h ∧ (H/h+1)*h ≤ 2*H := by rw [Nat.add_mul,Nat.one_mul]; omega
  have sub : bad ⊆ poorTargets U ((H/h+1)*h) Y t := by
    intro n hn
    obtain ⟨target,small⟩ := List.mem_filter.mp hn
    obtain ⟨left,right,parity⟩ := mem_evenTargets.mp target
    exact List.mem_filter.mpr ⟨mem_evenTargets.mpr ⟨left,by omega,parity⟩,small⟩
  refine ⟨bad,nd _ _,Nat.le_trans (Nat.mul_le_mul_left K ((nd _ _).length_le_of_subset sub))
    (Nat.le_trans mass bounds.2),?_⟩
  intro n hn outside
  have hit : t ≤ (primeSummands Y n).length := by
    by_cases h : (primeSummands Y n).length < t
    · exact (outside (List.mem_filter.mpr ⟨hn,decide_eq_true h⟩)).elim
    · omega
  exact ⟨primeSummands Y n,primeSummands_nodup _ _,Nat.le_trans (countLevel_spec U H Y C)
    (Nat.mul_le_mul_left _ hit),fun _ h => mem_primeSummands.mp h⟩

end Sub055AlmostAllShort1Plus1

