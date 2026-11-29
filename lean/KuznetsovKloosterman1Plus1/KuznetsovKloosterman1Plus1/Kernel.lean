import KuznetsovKloosterman1Plus1.Foundation.Master

namespace AA1
open Std Lean.Grind TrackQ TrackQ.Dirichlet Dispersion
attribute [local instance] Semiring.natCast Ring.intCast

variable {R : Type} [Field R]

/-- Summing over v=q*j implements the positive j-sum, scaled by 1/Q. -/
def plus (W : Nat → R) (T q : Nat) : R :=
  sum (T+1) fun v => if 0 < v ∧ 0 < q ∧ q ∣ v then W v / (v:R) else 0

theorem ramanujan_mobius {q : Nat} {A : Type} [CommRing A] (E : AdditivePhase q A) (k : Int) :
    ramanujan E k = ((divisorSum q (fun d t =>
      if (d:Int) ∣ k then (d:Int)*moebius t else 0) : Int) : A) :=
  kluyver_integer E k

theorem complementary_divisors [IsCharP R 0] (W : Nat → R) (T : Nat) (k : Int) :
    sum (T+1) (fun q => ((ramInt q k : Int) : R) * plus W T q) =
    sum (T+1) (fun v => if 0 < v ∧ v ∣ k.natAbs then W v else 0) := by
  unfold plus
  simp only [← sum_scale]
  rw [sum_swap]
  apply sum_congr
  intro v hv
  by_cases hpos : 0 < v
  · let f := fun q => if 0 < q ∧ q ∣ v then ((ramInt q (k.natAbs:Int) : Int) : R) else 0
    have eqn : ∀ q, 0 < q → ramInt q k = ramInt q (k.natAbs:Int) := by
      intro q hq
      apply divisor_congr hq
      intro d t _ _ _
      simp only [← Int.natAbs_dvd_natAbs, Int.natAbs_natCast]
    calc
      _ = sum (T+1) (fun q => f q * (W v / (v:R))) := by
        apply sum_congr
        intro q _
        dsimp only [f]
        by_cases h : 0 < q ∧ q ∣ v
        · rw [ite_eq_left ⟨hpos,h⟩, ite_eq_left h, eqn q h.1]
        · rw [ite_eq_right (fun H => h H.2), ite_eq_right h]; grind
      _ = _ := by
        rw [sum_scale_right, show sum (T+1) f = _ from ramanujan_partition hpos (by omega : v ≤ T) k.natAbs]
        by_cases h : v ∣ k.natAbs
        · rw [ite_eq_left h, ite_eq_left ⟨hpos,h⟩, CommSemiring.mul_comm]
          exact Field.div_mul_cancel (Field.natCast_ne_zero (by omega))
        · rw [ite_eq_right h, ite_eq_right (fun H => h H.2)]; grind
  · simp [hpos, Semiring.mul_zero]

/-- Q times the bounded identity. The nondiagonal sum has no k-dependent cutoff
when W vanishes outside this finite interval. -/
theorem complementary_split [IsCharP R 0] (Q : R) (W : Nat → R) (T : Nat) (k : Int) :
    sum (T+1) (fun q => ((ramInt q k : Int) : R) * (Q * plus W T q)) =
    if k = 0 then Q * sum (T+1) (fun b => if 0 < b then W b else 0)
    else Q * sum (T+1) (fun b => if 0 < b ∧ b ∣ k.natAbs then W b else 0) := by
  have hs := complementary_divisors W T k
  calc
    _ = Q * sum (T+1) (fun q => ((ramInt q k : Int) : R) * plus W T q) := by
      rw [← sum_scale]
      exact sum_congr fun _ _ => by grind
    _ = _ := by rw [hs]; split <;> simp_all

/-- Physical circle sum before normalization, with translation k=a+b-N. -/
def circlePlus (W A B : Nat → R) (N T : Nat) : R :=
  sum (T+1) fun q => plus W T q * sum (N+1) (fun a => sum (N+1) fun b =>
    (A a*B b) * ((ramInt q ((a:Int)+b-N) : Int) : R))

def progressionOff (W A B : Nat → R) (N T : Nat) : R :=
  sum (T+1) fun d => sum (N+1) fun a => sum (N+1) fun b =>
    if 0 < d ∧ a+b ≠ N ∧ (d:Int) ∣ ((a:Int)+b-N) then W d*(A a*B b) else 0

theorem circle_minus_off [IsCharP R 0] (W A B : Nat → R) (N T : Nat) :
    let Z := sum (T+1) (fun v => if 0 < v then W v else 0)
    Z * sum (N+1) (fun a => A a*B (N-a)) = circlePlus W A B N T - progressionOff W A B N T := by
  let k := fun a b : Nat => (a:Int)+b-N
  let Z := sum (T+1) (fun v => if 0 < v then W v else 0)
  let off := fun a b : Nat => sum (T+1) (fun d =>
    if 0 < d ∧ a+b ≠ N ∧ (d:Int) ∣ k a b then W d*(A a*B b) else 0)
  have reorder : progressionOff W A B N T = sum (N+1) (fun a => sum (N+1) (off a)) := by
    unfold progressionOff
    rw [sum_swap]
    exact sum_congr fun _ _ => sum_swap ..
  have circle : circlePlus W A B N T = sum (N+1) (fun a => sum (N+1) fun b =>
      (A a*B b) * sum (T+1) (fun q => ((ramInt q (k a b) : Int) : R) * plus W T q)) := by
    unfold circlePlus
    simp only [← sum_scale]
    rw [sum_swap]
    apply sum_congr
    intro a _
    rw [sum_swap]
    exact sum_congr fun _ _ => sum_congr fun _ _ => by dsimp only [k]; grind
  change Z * sum (N+1) (fun a => A a*B (N-a)) = _
  rw [circle,reorder,← sum_sub,← sum_scale]
  apply sum_congr
  intro a ha
  rw [← sum_sub]
  symm
  apply Eq.trans _ ((sum_pick (by omega : N-a < N+1) (fun b => Z*(A a*B b))))
  apply sum_congr
  intro b _
  rw [complementary_divisors]
  by_cases he : a+b = N
  · have hz : k a b = 0 := by dsimp [k]; omega
    have hb : b = N-a := by omega
    have noff : off a b = 0 := by
      apply Eq.trans _ (sum_zero (T+1))
      exact sum_congr fun d _ => ite_eq_right (fun h => h.2.1 he)
    rw [noff,ite_eq_left hb,hz]
    simp only [Int.natAbs_zero,Nat.dvd_zero,and_true]
    change (A a*B b)*Z-0 = Z*(A a*B b)
    grind
  · have hb : b ≠ N-a := by omega
    rw [ite_eq_right hb]
    dsimp only [off]
    rw [← sum_scale]
    have div (d : Nat) : (d:Int) ∣ k a b ↔ d ∣ (k a b).natAbs := by
      rw [← Int.natAbs_dvd_natAbs,Int.natAbs_natCast]
    have eqn : ∀ d, (A a*B b)*(if 0 < d ∧ d ∣ (k a b).natAbs then W d else 0) =
        (if 0 < d ∧ a+b ≠ N ∧ (d:Int) ∣ k a b then W d*(A a*B b) else 0) := by
      intro d
      simp only [div]
      split <;> grind
    rw [sum_congr (fun d _ => eqn d)]; grind

variable [IsCharP R 0]

def sampled (Q : R) (ω : R → R) (hzero : ω 0 = 0) : DeltaProfile R where
  sample v := ω ((v:R)/Q)
  reverseSample k v := ω (((k:R)/(v:R))/Q)
  atZero v _ := by simp only [Semiring.natCast_zero, Field.div_eq_mul_inv, Semiring.zero_mul, hzero]
  onDivisor k v _ hv hd := by
    have hm := congrArg (fun a : Nat => (a:R)) (Nat.div_mul_cancel hd)
    simp only [Semiring.natCast_mul] at hm
    rw [← hm,Field.div_eq_mul_inv (((k/v : Nat):R)*(v:R)), Semiring.mul_assoc,
      Field.mul_inv_cancel (Field.natCast_ne_zero (by omega : v ≠ 0)), Semiring.mul_one]

variable [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

structure Bump (R : Type) [Field R] [LE R] where
  value : R → R
  lower : ∀ x, 2*x ≤ 1 → value x = 0

omit [IsCharP R 0] in
theorem Bump.at_zero (ω : Bump R) : ω.value 0 = 0 := ω.lower _ (by grind)

def profile (Q : R) (ω : Bump R) := sampled Q ω.value ω.at_zero

private theorem reverse_vanish (Q : R) (ω : Bump R) (hQ : 0 < Q)
    {k v : Nat} (hv : 0 < v) (bound : 2*(k:R) ≤ (v:R)*Q) :
    (profile Q ω).reverseSample k v = 0 := by
  apply ω.lower
  have hvr : 0 < (v:R) := OrderedRing.pos_natCast_of_pos _ hv
  have ha := Field.div_mul_cancel (x := (k:R)) (Preorder.ne_of_gt hvr)
  have hb := Field.div_mul_cancel (x := (k:R)/(v:R)) (Preorder.ne_of_gt hQ)
  change 2*(((k:R)/(v:R))/Q) ≤ 1
  apply Classical.byContradiction
  intro hn
  have h := OrderedRing.mul_lt_mul_of_pos_right (show 1 < 2*(((k:R)/(v:R))/Q) by grind) hQ
  rw [Semiring.one_mul, Semiring.mul_assoc, hb] at h
  have hh := OrderedRing.mul_lt_mul_of_pos_right h hvr
  rw [Semiring.mul_assoc, ha, CommSemiring.mul_comm Q] at hh
  grind

/-- All positive multiples v=q*j have zero reverse sample, including the boundary q=2ηQ. -/
theorem critical_reverse (Q η : R) (ω : Bump R) (hQ : 0 < Q) {k q v : Nat}
    (shift : (k:R) < η*Q*Q) (critical : 2*η*Q ≤ (q:R))
    (hv : 0 < v) (div : q ∣ v) : (profile Q ω).reverseSample k v = 0 := by
  have hqv := Nat.le_of_dvd hv div
  have low := Std.le_trans critical (OrderedRing.natCast_le_natCast_of_le (R := R) _ _ hqv)
  have hi := OrderedRing.mul_le_mul_of_nonneg_right low (Std.le_of_lt hQ)
  exact reverse_vanish Q ω hQ hv (by grind)

theorem critical_h_minus (Q η : R) (ω : Bump R) (hQ : 0 < Q) {k q T : Nat}
    (shift : (k:R) < η*Q*Q) (critical : 2*η*Q ≤ (q:R)) :
    -Q * plus ((profile Q ω).reverseSample k) T q = 0 := by
  have hz : plus ((profile Q ω).reverseSample k) T q = 0 := by
    apply Eq.trans _ (sum_zero (T+1))
    apply sum_congr
    intro v _
    split
    next h => rw [critical_reverse Q η ω hQ shift critical h.1 h.2.2, Field.div_eq_mul_inv]; grind
    next => rfl
  rw [hz,Semiring.mul_zero]

theorem critical_h_minus_signed (Q η : R) (ω : Bump R) (hQ : 0 < Q) (k : Int) {q T : Nat}
    (shift : (k.natAbs:R) < η*Q*Q) (critical : 2*η*Q ≤ (q:R)) :
    -Q * plus ((profile Q ω).reverseSample k.natAbs) T q = 0 :=
  critical_h_minus Q η ω hQ shift critical

omit [IsCharP R 0] in
/-- At nonzero |k| ≤ Q/2 every divisor b of |k| has zero forward sample. -/
theorem no_off_small_shift (Q : R) (ω : Bump R) (hQ : 0 < Q) (k : Int) (hk : k ≠ 0)
    (bound : 2*(k.natAbs:R) ≤ Q) (T : Nat) :
    sum (T+1) (fun b => if 0 < b ∧ b ∣ k.natAbs then ω.value ((b:R)/Q) else 0) = 0 := by
  apply Eq.trans _ (sum_zero (T+1))
  apply sum_congr
  intro b _
  split
  next h =>
    have hnat : 0 < k.natAbs := by omega
    have hb := OrderedRing.natCast_le_natCast_of_le (R := R) _ _ (Nat.le_of_dvd hnat h.2)
    apply ω.lower
    apply Classical.byContradiction
    intro hn
    have hh := OrderedRing.mul_lt_mul_of_pos_right (show 1 < 2*((b:R)/Q) by grind) hQ
    rw [Semiring.one_mul,Semiring.mul_assoc,Field.div_mul_cancel (Preorder.ne_of_gt hQ)] at hh
    grind
  next => rfl

/-- The normalized full weight on a critical modulus is independent of k. -/
theorem critical_kernel (Q η : R) (ω : Bump R) (hQ : 0 < Q) {k q T : Nat}
    (shift : (k:R) < η*Q*Q) (critical : 2*η*Q ≤ (q:R)) :
    kernelWeight (profile Q ω) T q k =
      (normal (profile Q ω) T)⁻¹ * plus (profile Q ω).sample T q := by
  unfold kernelWeight plus
  apply congrArg ((normal (profile Q ω) T)⁻¹ * ·)
  apply sum_congr
  intro v _
  by_cases h : 0 < q ∧ q ∣ v
  · rw [ite_eq_left h]
    by_cases hv : 0 < v
    · rw [ite_eq_left ⟨hv,h⟩, slice, ite_eq_left hv, critical_reverse Q η ω hQ shift critical hv h.2]
      grind
    · rw [ite_eq_right (fun hc => hv hc.1), slice, ite_eq_right hv]
  · rw [ite_eq_right h, ite_eq_right (fun hc => h hc.2)]

end AA1
