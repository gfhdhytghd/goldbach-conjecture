import Sub055AlmostAllShort1Plus1.Wheel.Conditioning

namespace Sub055AlmostAllShort1Plus1.Wheel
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

end Sub055AlmostAllShort1Plus1.Wheel
