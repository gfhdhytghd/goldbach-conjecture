prelude
import ModularGroupAndUndisplacedMoment1Plus1.Input.Principal

namespace AI2
open Lean.Grind TrackQ TrackQ.Dirichlet
attribute [local instance] Semiring.natCast Ring.intCast

/-- Physical support after clearing the two positive denominators. -/
def onWindow (N u : Nat) (k : Int) : Prop :=
  3*(N:Int) < 8*(u:Int)*k ∧ 8*(u:Int)*k < 5*(N:Int)

instance (N u k) : Decidable (onWindow N u k) := inferInstanceAs (Decidable (_ ∧ _))

theorem physical_positive {N u : Nat} {k : Int} (h : onWindow N u k) : 0 < k := by
  have lo := h.1
  apply Classical.byContradiction
  intro hk
  have h' : k ≤ 0 := by omega
  have := Int.mul_nonpos_of_nonneg_of_nonpos (a := 8*(u:Int)) (by omega) h'
  omega

theorem at_most_one_sample {N u : Nat} {k : Int} (lo : 5*N ≤ 16*u)
    (h : onWindow N u k) : k = 1 := by
  have pos := physical_positive h
  have hi := h.2
  apply Classical.byContradiction
  intro hne
  have hk : 2 ≤ k := by omega
  have lower := Int.mul_le_mul_of_nonneg_left hk (show 0 ≤ 8*(u:Int) by omega)
  omega

theorem physical_singleton {N u : Nat} (lo : 3*N < 8*u) (hi : 8*u < 5*N) (k : Int) :
    onWindow N u k ↔ k = 1 := by
  refine ⟨at_most_one_sample (by omega), ?_⟩
  rintro rfl
  unfold onWindow
  omega

theorem mobius_single_lattice {N u d b m : Nat} (hm : 0 < m) (prod : d*b = m)
    (lo : 3*N < 8*u) (hi : 8*u < 5*N) {z : Int}
    (hit : onWindow N u (z*(b:Int))) : z = 1 ∧ d = m := by
  have eqn := (physical_singleton lo hi _).mp hit
  have hb : 0 < b := Nat.pos_of_mul_pos_left (prod ▸ hm : 0 < d*b)
  have hz : 0 < z := by
    apply Classical.byContradiction
    intro h
    have := Int.mul_nonpos_of_nonpos_of_nonneg (show z ≤ 0 by omega) (show (0:Int) ≤ b by omega)
    omega
  have hle := Int.mul_le_mul_of_nonneg_right (show 1 ≤ z by omega) (show (0:Int) ≤ b by omega)
  have one : b = 1 := by omega
  simp_all

theorem empty_gap {N u : Nat} (lo : 5*N ≤ 16*u) (hi : 8*u ≤ 3*N) (k : Int) :
    ¬ onWindow N u k := by
  intro h
  have eqn := at_most_one_sample lo h
  have h' := h.1
  subst k
  omega

theorem empty_above {N u : Nat} (hi : 5*N ≤ 8*u) (k : Int) : ¬ onWindow N u k := by
  intro h
  have h' := h.2
  have := Int.mul_le_mul_of_nonneg_left (show 1 ≤ k from physical_positive h)
    (show 0 ≤ 8*(u:Int) by omega)
  omega

/-- The unbounded multiplier family N=4u puts k=2 at the centre. -/
theorem doubled_sample {u : Nat} (hu : 0 < u) :
    onWindow (4*u) u 2 ∧ 8*u < 3*(4*u) := by
  unfold onWindow
  omega

theorem physical_lattice {N u : Nat} (hu : 0 < u) :
    (∃ k : Int, onWindow N u k) ↔ 16*u < 5*N ∨ (3*N < 8*u ∧ 8*u < 5*N) := by
  constructor
  · rintro ⟨k,h⟩
    by_cases small : 16*u < 5*N
    · exact Or.inl small
    · have eqn := at_most_one_sample (by omega) h
      subst k
      obtain ⟨lo,hi⟩ := h
      exact Or.inr ⟨by omega,by omega⟩
  · rintro (small | ⟨lo,hi⟩)
    · by_cases lo : 3*N < 16*u
      · exact ⟨2,by unfold onWindow; omega⟩
      · let a := 3*N
        let b := 8*u
        have bp : 0 < b := by dsimp [b]; omega
        have rem := Nat.mod_lt a bp
        have parts := Nat.mod_add_div a b
        have prod : b*(a/b+1) = b*(a/b)+b := by rw [Nat.mul_add,Nat.mul_one]
        have low : 3*N < 8*u*(a/b+1) := by change a < b*(a/b+1); omega
        have high : 8*u*(a/b+1) < 5*N := by
          change b*(a/b+1) < 5*N
          dsimp [a,b] at parts prod
          dsimp [a,b]
          omega
        refine ⟨((a/b+1 : Nat):Int),?_,?_⟩ <;> exact_mod_cast (by assumption)
    · exact ⟨1,(physical_singleton lo hi 1).mpr rfl⟩

theorem gcd_independent {h m : Nat} (unit : h.Coprime m) (l d : Nat) :
    ((l*h)*d).gcd (l*m) = l*(d.gcd m) := by
  rw [Nat.mul_assoc,Nat.gcd_mul_left,Nat.gcd_mul_right_left_of_gcd_eq_one unit]

variable {R : Type} [CommRing R]

/-- Finite periodized Fourier bins on Z/m, with the forward sign fixed here. -/
def bin {m : Nat} (E : AdditivePhase m R) (K : Nat) (sample : Nat → R)
    (k : Nat → Int) (h : Nat) : R :=
  sum K fun i => sample i * E.e ((h:Int)*(-k i))

theorem finite_poisson {m : Nat} (E : AdditivePhase m R) (K : Nat)
    (sample : Nat → R) (k : Nat → Int) :
    sum m (fun h => if h.Coprime m then bin E K sample k h else 0) =
      sum K (fun i => sample i*(ramInt m (-k i) : R)) := by
  unfold bin
  calc
    _ = sum m (fun h => sum K fun i =>
        sample i*(if h.Coprime m then E.e ((h:Int)*(-k i)) else 0)) := by
      apply sum_congr
      intro h _
      by_cases co : h.Coprime m
      · grind only
      · simp only [co,ite_false,Semiring.mul_zero,sum_zero]
    _ = _ := by
      rw [sum_swap]
      apply sum_congr
      intro i _
      rw [sum_scale,← kluyver_integer E]
      rfl

/-- The divisor comb uses b=m/d, including both signs of the physical lattice. -/
theorem finite_comb {m : Nat} (hm : 0 < m) (K : Nat) (sample : Nat → Int) (k : Nat → Int) :
    sum K (fun i => sample i * ramInt m (k i)) =
    divisorSum m (fun d b => moebius d * b * sum K (fun i => if (b:Int) ∣ k i then sample i else 0)) := by
  rw [divisor_flip hm]
  unfold ramInt
  calc
    _ = sum K (fun i => divisorSum m (fun b d =>
          if (b:Int) ∣ k i then sample i * ((b:Int)*moebius d) else 0)) := by
      apply sum_congr
      intro i _
      unfold divisorSum
      rw [← sum_scale]
      apply sum_congr
      intro b _
      split <;> (try split) <;> grind
    _ = _ := by
      rw [← divisor_sum_exchange]
      apply divisor_congr hm
      intro b d _ _ _
      rw [← sum_scale]
      apply sum_congr
      intro i _
      split <;> grind

theorem ram_at_neg_one {m : Nat} (hm : 0 < m) : ramInt m (-1) = moebius m := by
  unfold ramInt
  calc
    _ = divisorSum m (fun b d => if b = 1 then moebius d else 0) := by
      apply divisor_congr hm
      intro b d hb _ _
      have iffDvd : ((b:Int) ∣ -1) ↔ b = 1 := by
        rw [Int.dvd_neg,← Int.natCast_one,Int.natCast_dvd_natCast,Nat.dvd_one]
      simp only [iffDvd]
      split <;> simp_all
    _ = _ := by simpa using divisor_pick (R := Int) hm (Nat.one_dvd m) (fun _ d => moebius d)

/-- The zero Fourier mode lies in the selected classes only at modulus one.
The actual zero mode need not equal the finite bin at residue zero. -/
def puncture {S : Type} [CommRing S] (m : Nat) (v zeroMode : S) :=
  v - if m = 1 then zeroMode else 0

theorem punctured_projection {m : Nat} (E : AdditivePhase m R) (K : Nat)
    (sample : Nat → R) (k : Nat → Int) (zeroMode : R) :
    sum m (fun h => if h.Coprime m then
      (bin E K sample k h - if h = 0 then zeroMode else 0) else 0) =
    puncture m (sum K fun i => sample i*(ramInt m (-k i) : R)) zeroMode := by
  rw [puncture,← finite_poisson E]
  have eqn : sum m (fun h => if h.Coprime m then
      (bin E K sample k h - if h = 0 then zeroMode else 0) else 0) =
    sum m (fun h => (if h.Coprime m then bin E K sample k h else 0) +
      (if h = 0 then -(if m = 1 then zeroMode else 0) else 0)) := by
    apply sum_congr
    intro h _
    by_cases z : h = 0
    · subst h
      simp only [Nat.coprime_zero_left,ite_true]
      split <;> grind
    · simp only [z,ite_false,AddCommMonoid.add_zero]
      split <;> grind only
  rw [eqn,sum_add,sum_single,ite_eq_left E.positive]
  grind

theorem single_packet {N u m : Nat} (E : AdditivePhase m R) (K : Nat)
    (lo : 3*N < 8*u) (hi : 8*u < 5*N) (sample : Nat → R) (k : Nat → Int)
    (support : ∀ i < K, ¬ onWindow N u (k i) → sample i = 0) :
    sum m (fun h => if h.Coprime m then bin E K sample k h else 0) =
      (sum K sample)*(moebius m : R) := by
  rw [finite_poisson,← sum_scale_right]
  apply sum_congr
  intro i hi'
  by_cases one : k i = 1
  · rw [one,ram_at_neg_one E.positive]
  · rw [support i hi' (fun h => one ((physical_singleton lo hi _).mp h))]
    grind

/-- Bilinear character Parseval on finite signed-mode lists, allowing repeated
residues. The two arrays of characters may be dual over a cyclotomic field. -/
theorem character_collisions (count H : Nat) (classOf : Nat → Nat)
    (char dual : Nat → Nat → R) (a b : Nat → R) (mass : R)
    (orth : ∀ h < H, ∀ k < H, sum count (fun c => char c h * dual c k) =
      if classOf h = classOf k then mass else 0) :
    sum count (fun c => (sum H fun h => a h*char c h)*(sum H fun k => b k*dual c k)) =
      mass * sum H (fun h => a h*sum H (fun k => if classOf h = classOf k then b k else 0)) := by
  calc
    _ = sum count (fun c => sum H (fun h => sum H (fun k =>
        (a h*char c h)*(b k*dual c k)))) := by
      simp only [sum_scale,sum_scale_right]
    _ = _ := by
      rw [sum_swap,← sum_scale]
      apply sum_congr
      intro h hh
      rw [sum_swap,← Semiring.mul_assoc,← sum_scale]
      apply sum_congr
      intro k hk
      have rearrange : sum count (fun c => (a h*char c h)*(b k*dual c k)) =
          (a h*b k)*sum count (fun c => char c h*dual c k) := by
        rw [← sum_scale]
        apply sum_congr
        intro c _
        grind only
      rw [rearrange,orth h hh k hk]
      split <;> grind only

end AI2
