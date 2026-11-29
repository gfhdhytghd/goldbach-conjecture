import ShortIntervalGoldbach.BlockCover

namespace ShortIntervalGoldbach
open Std Lean.Grind
attribute [local instance] Semiring.natCast Ring.intCast

private def divisorsTo (n J : Nat) := (List.range' 1 J).filter (fun d => n % d == 0)

private theorem mem_divisors {n J d : Nat} :
    d ∈ divisorsTo n J ↔ 0 < d ∧ d ≤ J ∧ d ∣ n := by
  simp only [divisorsTo, List.mem_filter, List.mem_range'_1, beq_iff_eq, ← Nat.dvd_iff_mod_eq_zero]
  omega

private theorem divisor_length (n : Nat) : divisorCount n = (divisorsTo n n).length :=
  List.countP_eq_length_filter

private theorem divisors_nodup (n J : Nat) : (divisorsTo n J).Nodup :=
  (List.nodup_range' (s := 1) (n := J)).filter _

theorem tau_twice {n : Nat} (hn : 0 < n) : divisorCount (2*n) ≤ 2*divisorCount n := by
  let D := divisorsTo n n
  have sub : divisorsTo (2*n) (2*n) ⊆ D ++ D.map (2*·) := by
    intro d hd
    obtain ⟨hp,_,k,hk⟩ := mem_divisors.mp hd
    by_cases even : d % 2 = 0
    · obtain ⟨e,he⟩ := Nat.dvd_of_mod_eq_zero even
      have hmul : n=e*k := by rw [he, Nat.mul_assoc] at hk; omega
      have hed : e ∣ n := ⟨k,hmul⟩
      have hem : e ∈ D := mem_divisors.mpr ⟨by omega,Nat.le_of_dvd hn hed,hed⟩
      apply List.mem_append.mpr ∘ Or.inr
      exact List.mem_map.mpr ⟨e,hem,he.symm⟩
    · have kEven : k % 2 = 0 := by
        have eqn := congrArg (· % 2) hk
        rw [Nat.mul_mod d k 2, show d%2=1 by omega, Nat.one_mul, Nat.mod_mod] at eqn
        omega
      obtain ⟨e,he⟩ := Nat.dvd_of_mod_eq_zero kEven
      have hmul : n=d*e := by rw [he, Nat.mul_left_comm d 2 e] at hk; omega
      have hdiv : d ∣ n := ⟨e,hmul⟩
      exact List.mem_append.mpr (Or.inl (mem_divisors.mpr ⟨hp,Nat.le_of_dvd hn hdiv,hdiv⟩))
  have count := (divisors_nodup (2*n) (2*n)).length_le_of_subset sub
  simp [List.length_map, D, ← divisor_length] at count
  omega

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

private theorem cast_above_floor (s : RealScale R) {x : R} {n : Nat} (hn : s.floorNat x < n) :
    x < (n:R) := Std.lt_of_lt_of_le (s.lt_succ x)
      (OrderedRing.natCast_le_natCast_of_le _ _ (by omega))

/-- Divisors above sqrt(X) are complementary to divisors at most sqrt(X). -/
private theorem divisor_pair_bound (s : RealScale R) {r X : R} (hr : 0 ≤ r) (hr2 : r^2=X)
    {n : Nat} (hn : 0 < n) (upper : (n:R) ≤ X) :
    divisorCount n ≤ 2*(divisorsTo n (s.floorNat r)).length := by
  let D := divisorsTo n (s.floorNat r)
  have sub : divisorsTo n n ⊆ D ++ D.map (n / ·) := by
    intro d hd
    obtain ⟨dp,_,hdvd⟩ := mem_divisors.mp hd
    by_cases small : d ≤ s.floorNat r
    · exact List.mem_append.mpr (Or.inl (mem_divisors.mpr ⟨dp,small,hdvd⟩))
    obtain ⟨e,he⟩ := hdvd
    have ep : 0 < e := by cases e <;> simp_all
    have smallE : e ≤ s.floorNat r := by
      apply Classical.byContradiction
      intro big
      have hrD := cast_above_floor s (x := r) (n := d) (by omega)
      have hrE := cast_above_floor s (x := r) (n := e) (by omega)
      have hp := OrderedRing.mul_pos (a := (d:R)-r) (b := (e:R)) (by grind)
        (OrderedRing.pos_natCast_of_pos _ ep)
      have hq := OrderedRing.mul_le_mul_of_nonneg_left (Preorder.le_of_lt hrE) hr
      have eqn := congrArg (fun k : Nat => (k:R)) he
      rw [Semiring.natCast_mul] at eqn
      grind
    have ed : e ∣ n := ⟨d,by rw [he, Nat.mul_comm]⟩
    apply List.mem_append.mpr ∘ Or.inr
    exact List.mem_map.mpr ⟨e,mem_divisors.mpr ⟨ep,smallE,ed⟩,by rw [he, Nat.mul_div_cancel _ ep]⟩
  have cnt := (divisors_nodup n n).length_le_of_subset sub
  simp only [List.length_append, List.length_map] at cnt
  rw [divisor_length]
  change _ ≤ 2*D.length
  omega

private theorem multiples_in_block (s : RealScale R) {a b : R} (ha : 0 ≤ a) (ab : a ≤ b)
    {d : Nat} (hd : 0 < d) :
    ((midpoints s a b).countP (fun n => n%d == 0) : R) ≤ (b-a)/(d:R)+1 := by
  let K := midpoints s a b
  let J := midpoints s (a/(d:R)) (b/(d:R))
  have dp := OrderedRing.pos_natCast_of_pos (R := R) _ hd
  have ca := Field.div_mul_cancel (x := a) (Preorder.ne_of_gt dp)
  have cb := Field.div_mul_cancel (x := b) (Preorder.ne_of_gt dp)
  have nonneg : 0 ≤ a/(d:R) := by
    apply (Field.IsOrdered.mul_le_mul_iff_of_pos_right dp).mp
    grind
  have ord : a/(d:R) ≤ b/(d:R) := by
    apply (Field.IsOrdered.mul_le_mul_iff_of_pos_right dp).mp
    grind
  have sub : K.filter (fun n => n%d == 0) ⊆ J.map (·*d) := by
    intro n hn
    obtain ⟨hk,hm⟩ := List.mem_filter.mp hn
    have he := Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero (eq_of_beq hm))
    have cast := congrArg (fun k : Nat => (k:R)) he
    rw [Semiring.natCast_mul] at cast
    have pos := (midpoint_mem s ha ab n).mp hk
    apply List.mem_map.mpr
    refine ⟨n/d,(midpoint_mem s nonneg ord _).mpr ⟨?_,?_⟩,he⟩
    · apply (Field.IsOrdered.mul_lt_mul_iff_of_pos_right dp).mp
      grind
    · apply (Field.IsOrdered.mul_le_mul_iff_of_pos_right dp).mp
      grind
  have dup := (midpoint_nodup s a b).filter (fun n => n%d == 0)
  have len := List.Nodup.length_le_of_subset dup sub
  rw [← List.countP_eq_length_filter, List.length_map] at len
  have fl := s.floor_mono nonneg ord
  have diff : J.length+s.floorNat (a/(d:R)) = s.floorNat (b/(d:R)) := by
    simp only [J,midpoints,List.length_range']
    omega
  have ce := congrArg (fun k : Nat => (k:R)) diff
  rw [Semiring.natCast_add] at ce
  have hf := s.floor_le (b/(d:R)) (Std.le_trans nonneg ord)
  have hs := s.lt_succ (a/(d:R))
  rw [Semiring.natCast_succ] at hs
  have card := OrderedRing.natCast_le_natCast_of_le (R := R) _ _ len
  grind

omit [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] [LE R] [LT R] in
private theorem cast_countP (K : List Nat) (p : Nat → Bool) :
    (K.countP p : R) = total K (fun n => if p n then 1 else 0) := by
  induction K with
  | nil => simp [total, Semiring.natCast_zero]
  | cons n ns ih =>
    cases hp : p n <;> simp [total, hp, Semiring.natCast_succ] at * <;> grind

omit [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] [LE R] [LT R] in
private theorem total_add (K : List Nat) (f g : Nat → R) :
    total K (fun n => f n+g n) = total K f+total K g := by
  induction K with
  | nil => simp [total, Semiring.add_zero]
  | cons n ns ih => simp only [total, List.sum_cons, List.map_cons] at *; grind

omit [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] [LE R] [LT R] in
private theorem total_const (K : List Nat) (c : R) : total K (fun _ => c) = (K.length:R)*c := by
  induction K with
  | nil => simp [total, Semiring.natCast_zero, Semiring.zero_mul]
  | cons n ns ih => simp only [total, List.map_cons, List.sum_cons, List.length_cons,
      Semiring.natCast_succ] at *; grind

omit [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] [LE R] [LT R] in
private theorem total_swap (K J : List Nat) (f : Nat → Nat → R) :
    total K (fun n => total J (f n)) = total J (fun d => total K (fun n => f n d)) := by
  induction K with
  | nil =>
    change 0 = total J (fun _ => 0)
    rw [total_const, Semiring.mul_zero]
  | cons n ns ih =>
    change total J (f n)+total ns _ = total J (fun d => f n d + total ns (fun i => f i d))
    rw [total_add, ih]

omit [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] [LE R] [LT R] in
private theorem total_append (I J : List Nat) (f : Nat → R) :
    total (I++J) f = total I f+total J f := by
  induction I with
  | nil => simp [total]; grind
  | cons n ns ih =>
    simp only [List.cons_append,total,List.map_cons,List.sum_cons] at ih ⊢
    grind

private theorem harmonic_bound (s : RealScale R) (J : Nat) (hJ : 0 < J) :
    total (List.range' 1 J) (fun d => (1:R)/(d:R)) ≤ 1+s.log (J:R) := by
  induction J with
  | zero => omega
  | succ n ih =>
    cases n with
    | zero =>
      have eq := s.log_mul (a := 1) (b := 1) (by grind) (by grind)
      simp only [List.range', total, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
      grind
    | succ k =>
      let j := k+1
      have prev := ih (by omega)
      have jp := OrderedRing.pos_natCast_of_pos (R := R) j (by dsimp [j]; omega)
      have jp1 : 0 < (j:R)+1 := by grind
      have ce := Field.div_mul_cancel (x := (j:R)) (Preorder.ne_of_gt jp1)
      have ratio : 0 < (j:R)/((j:R)+1) := by
        apply (Field.IsOrdered.mul_lt_mul_iff_of_pos_right jp1).mp
        grind
      have lg := s.log_mul ratio jp1
      rw [ce] at lg
      have tan := s.log_tangent ratio
      have gap : 1/((j:R)+1) ≤ s.log ((j:R)+1)-s.log (j:R) := by grind
      have split := List.range'_append_1 (s := 1) (m := j) (n := 1)
      change total (List.range' 1 (j+1)) (fun d => (1:R)/(d:R)) ≤ _
      rw [← split,total_append]
      change _ + (1/(↑(1+j):R)+0) ≤ _
      simp only [Semiring.natCast_succ,Semiring.natCast_add,Semiring.add_zero]
      change total (List.range' 1 j) (fun d => (1:R)/(d:R)) ≤ 1+s.log (j:R) at prev
      simp only [j, Semiring.natCast_succ] at gap prev ⊢
      grind

/-- Elementary divisor mass on any actual half-open midpoint block.
This theorem has no prime-distribution or Fourier input. -/
theorem block_divisor_mass (s : RealScale R) {X h a b : R}
    (hx : 4000000000000000000 ≤ X) (wide : s.sqrt X*(s.log X)^3 ≤ 2*h)
    (I : BlockInterval X h a b) :
    total (midpoints s a b) (fun n => (divisorCount (2*n):R)) ≤ (21/20:R)*h*s.log X := by
  let r := s.sqrt X
  let L := s.log X
  let J := s.floorNat r
  let ds := List.range' 1 J
  let ns := midpoints s a b
  let hit (n d : Nat) : R := if n%d == 0 then 1 else 0
  have rr : r^2 = X := s.sqrt_sq X (by grind)
  have hr : 0 < r := s.sqrt_pos (by grind)
  have r1 : 1 ≤ r := le_of_square (Preorder.le_of_lt hr) (by grind)
  have Lmin : 42 ≤ L := s.log_lower hx
  have width := I.width
  have left := I.left
  have right := I.right
  have a0 : 0 ≤ a := by grind
  have jpos : 0 < J := by
    apply Classical.byContradiction
    intro neg
    have := s.lt_succ r
    change r < ((J+1:Nat):R) at this
    rw [show J=0 by omega] at this
    grind
  have jR := OrderedRing.pos_natCast_of_pos (R := R) _ jpos
  have jmax : (J:R) ≤ r := s.floor_le r (Preorder.le_of_lt hr)
  have hc := cube_mono (by grind : 0 ≤ (42:R)) Lmin
  have wr := OrderedRing.mul_le_mul_of_nonneg_left hc (Preorder.le_of_lt hr)
  change r*L^3 ≤ 2*h at wide
  have rh : 40*r ≤ h := by grind
  have hh : 0 ≤ h := by grind
  have byRow (n : Nat) (hn : n ∈ ns) :
      (divisorCount (2*n):R) ≤ 4*total ds (hit n) := by
    have bounds := (midpoint_mem s a0 I.ordered n).mp hn
    have np : 0 < n := by
      apply Nat.pos_of_ne_zero
      intro eq
      rw [eq, Semiring.natCast_zero] at bounds
      grind
    have one := tau_twice np
    have two := divisor_pair_bound s (Preorder.le_of_lt hr) rr np (Std.le_trans bounds.2 right)
    change divisorCount n ≤ 2*(divisorsTo n J).length at two
    have cnt : divisorCount (2*n) ≤ 4*(divisorsTo n J).length := by omega
    have cast := OrderedRing.natCast_le_natCast_of_le (R := R) _ _ cnt
    rw [Semiring.natCast_mul] at cast
    have eqn : (divisorsTo n J).length = ds.countP (fun d => n%d == 0) :=
      List.countP_eq_length_filter.symm
    rw [eqn, cast_countP] at cast
    rw [← Semiring.ofNat_eq_natCast (α := R) 4] at cast
    exact cast
  have row := total_mono ns byRow
  rw [total_scale,total_swap] at row
  have byColumn (d : Nat) (hd : d ∈ ds) :
      total ns (fun n => hit n d) ≤ (h/2)*(1/(d:R))+1 := by
    have hp := (List.mem_range'_1.mp hd).1
    have pos := OrderedRing.pos_natCast_of_pos (R := R) d hp
    have inv := Field.IsOrdered.inv_nonneg_iff.mpr (Preorder.le_of_lt pos)
    have smaller := OrderedRing.mul_le_mul_of_nonneg_right width inv
    have mult := multiples_in_block s a0 I.ordered hp
    rw [cast_countP] at mult
    change total ns (fun n => hit n d) ≤ (b-a)/(d:R)+1 at mult
    grind
  have col := total_mono ds byColumn
  rw [total_add,total_scale,total_const] at col
  have hlen : ds.length = J := List.length_range'
  rw [hlen] at col
  have harmonic := harmonic_bound s J jpos
  have lg := s.log_mono jR jmax
  have logRoot := s.log_mul hr hr
  rw [show r*r=X by grind] at logRoot
  have hsum : total ds (fun d => (1:R)/(d:R)) ≤ 1+L/2 := by
    change _ ≤ 1+s.log X/2
    change total ds _ ≤ _ at harmonic
    grind
  have hm := OrderedRing.mul_le_mul_of_nonneg_left hsum (by grind : 0 ≤ h/2)
  have endBound := OrderedRing.mul_le_mul_of_nonneg_right Lmin hh
  change total ns _ ≤ (21/20:R)*h*L
  grind

end ShortIntervalGoldbach
