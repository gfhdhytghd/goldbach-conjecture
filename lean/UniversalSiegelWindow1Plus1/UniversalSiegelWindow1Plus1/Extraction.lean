module
public import UniversalSiegelWindow1Plus1.Rough
public import UniversalSiegelWindow1Plus1.PrimeMass

@[expose] public section
namespace UniversalSiegelWindow1Plus1
namespace QuadraticValues

open Finset Real
open scoped Classical

variable (x : QuadraticValues)

noncomputable def pairWeight (N z a : ℕ) := x.roughWeight z a * x.roughWeight z (N-a)

noncomputable def roughMass (N z : ℕ) := ∑ a ∈ range (N+1), x.pairWeight N z a

noncomputable def squareMass (N z : ℕ) := ∑ a ∈ range (N+1) with
  PrimeSquare a ∨ PrimeSquare (N-a), x.pairWeight N z a

noncomputable def multiMass (N z : ℕ) := ∑ a ∈ range (N+1) with
  ¬PrimeSquare a ∧ ¬PrimeSquare (N-a) ∧ 2 ≤ x.splitCount a + x.splitCount (N-a), x.pairWeight N z a

noncomputable def roughPrimeMass (N z : ℕ) := ∑ a ∈ pairs N, x.pairWeight N z a

def Locked (N z : ℕ) := ∀ a b, a + b = N → z ≤ a → z ≤ b →
  Rough z a → Rough z b → x.χ a * x.χ b = -1

private theorem rough_nonneg (z m : ℕ) : 0 ≤ x.roughWeight z m := by
  unfold roughWeight
  split <;> first | exact x.weight_nonneg m | exact le_refl _

private theorem rough_le {z m N : ℕ} (hz : 2 ≤ z) (cube : N < z^3) (mn : m ≤ N) (hN : 1 ≤ N) :
    x.roughWeight z m ≤ 2*Real.log N := by
  have big := Real.log_nonneg (by exact_mod_cast hN : (1:ℝ) ≤ N)
  unfold roughWeight
  split
  next active =>
    have lelog := Real.log_le_log (by exact_mod_cast (show 0 < m by omega))
      (by exact_mod_cast mn : (m:ℝ) ≤ N)
    rcases rough_factorization hz cube active.1 mn active.2 with pp | ⟨p,q,hp,hq,_,_,eqn⟩
    · rw [x.weight_prime pp]; linarith
    · have l₁ := Real.log_nonneg (by exact_mod_cast hp.one_le : (1:ℝ) ≤ p)
      have l₂ := Real.log_nonneg (by exact_mod_cast hq.one_le : (1:ℝ) ≤ q)
      have logs : Real.log (m:ℝ) = Real.log p + Real.log q := by
        rw [eqn,Nat.cast_mul, Real.log_mul (Nat.cast_ne_zero.mpr hp.ne_zero) (Nat.cast_ne_zero.mpr hq.ne_zero)]
      by_cases e : p = q
      · subst q
        rw [eqn,← sq,x.weight_square hp]
        rcases x.signs p with s|s|s <;> rw [s] <;> linarith
      · rw [eqn,x.weight_semiprime hp hq e]
        rcases x.signs p with s|s|s <;> rcases x.signs q with t|t|t <;>
          rw [s,t] <;> linarith
  next => linarith

/-- An endpoint square costs at most sqrt N choices in either orientation. -/
theorem squareMass_bound {N z : ℕ} (hz : 2 ≤ z) (cube : N < z^3) (hN : 1 ≤ N) :
    x.squareMass N z ≤ 8*(N.sqrt : ℝ)*(Real.log N)^2 := by
  let cap := 4*(Real.log N)^2
  have cap0 : 0 ≤ cap := by dsimp [cap]; positivity
  let flag (a : ℕ) : ℝ := if PrimeSquare a then 1 else 0
  have flags : ∑ a ∈ range (N+1), flag a ≤ (N.sqrt:ℝ) := by
    have h := prime_square_count N
    have eqn : ∑ a ∈ range (N+1), flag a =
        (((range (N+1)).filter PrimeSquare).card : ℝ) := by
      simp [flag]
    rw [eqn]
    exact_mod_cast h
  have mirror : ∑ a ∈ range (N+1), flag (N-a) = ∑ a ∈ range (N+1), flag a := by
    simpa using Finset.sum_range_reflect flag (N+1)
  have major : x.squareMass N z ≤ ∑ a ∈ range (N+1), (flag a + flag (N-a))*cap := by
    unfold squareMass
    rw [Finset.sum_filter]
    apply sum_le_sum
    intro a ha
    have h := mul_le_mul (x.rough_le hz cube (Nat.le_of_lt_succ (mem_range.mp ha)) hN)
      (x.rough_le hz cube (Nat.sub_le N a) hN) (x.rough_nonneg z (N-a))
      (show 0 ≤ 2*Real.log (N:ℝ) from mul_nonneg (by norm_num)
        (Real.log_nonneg (by exact_mod_cast hN)))
    have hcap : x.pairWeight N z a ≤ cap := by dsimp [pairWeight,cap]; nlinarith
    by_cases pa : PrimeSquare a <;> by_cases pb : PrimeSquare (N-a) <;>
      simp [flag,pa,pb] <;> linarith
  rw [← sum_mul,sum_add_distrib,mirror] at major
  have money := mul_le_mul_of_nonneg_right flags cap0
  dsimp [cap] at money major
  nlinarith

theorem rough_partition {N z : ℕ} (hz : 2 ≤ z) (cube : N < z^3) (lock : x.Locked N z) :
    x.roughMass N z = x.roughPrimeMass N z + x.multiMass N z + x.squareMass N z := by
  unfold roughMass roughPrimeMass pairs multiMass squareMass
  simp only [Finset.sum_filter, ← Finset.sum_add_distrib]
  apply sum_congr rfl
  intro a ha
  let b := N-a
  have total : a+b=N := by have := mem_range.mp ha; dsimp [b]; omega
  have primeNS {k : ℕ} (p : k.Prime) : ¬PrimeSquare k := by
    rintro ⟨q,hq,rfl⟩; exact (Nat.not_prime_mul hq.ne_one hq.ne_one) (by simpa [sq] using p)
  change x.pairWeight N z a = (if a.Prime ∧ b.Prime then _ else _) +
    (if ¬PrimeSquare a ∧ ¬PrimeSquare b ∧ 2 ≤ x.splitCount a + x.splitCount b then _ else _) + (if PrimeSquare a ∨ PrimeSquare b then _ else _)
  by_cases zero : x.pairWeight N z a = 0
  · simp [zero]
  by_cases sa : PrimeSquare a ∨ PrimeSquare b
  · have no : ¬ (a.Prime ∧ b.Prime) := fun h => sa.elim (primeNS h.1) (primeNS h.2)
    have no' : ¬ (¬PrimeSquare a ∧ ¬PrimeSquare b ∧ 2 ≤ x.splitCount a + x.splitCount b) :=
      fun h => sa.elim h.1 h.2.1
    simp [no,no',sa]
  have ns := not_or.mp sa
  have ra : z ≤ a ∧ Rough z a := by
    by_contra h; exact zero (by simp [pairWeight,roughWeight,h])
  have rb : z ≤ b ∧ Rough z b := by
    by_contra h; exact zero (by change x.roughWeight z a * x.roughWeight z b = 0; simp [roughWeight,h])
  have pos := lt_of_le_of_ne (mul_nonneg (x.rough_nonneg z a) (x.rough_nonneg z b)) (Ne.symm zero)
  have iff := (x.parity_lock_dichotomy hz cube total (lock a b total ra.1 rb.1 ra.2 rb.2)
    ns.1 ns.2 pos).2.1
  by_cases pair : a.Prime ∧ b.Prime <;> simp [iff, pair, ns.1,ns.2]

theorem roughPrimeMass_pos_iff {N z : ℕ} :
    0 < x.roughPrimeMass N z ↔ ∃ a ∈ pairs N, 0 < x.pairWeight N z a := by
  exact Finset.sum_pos_iff_of_nonneg (fun _ _ => mul_nonneg (x.rough_nonneg _ _) (x.rough_nonneg _ _))

/-- Necessary and sufficient strict budget for an actual rough true-prime pair. -/
theorem sharp_rough_extraction {N z : ℕ} (hz : 2 ≤ z) (cube : N < z^3) (lock : x.Locked N z) :
    x.multiMass N z + x.squareMass N z < x.roughMass N z ↔
      ∃ a ∈ pairs N, 0 < x.pairWeight N z a := by
  rw [← x.roughPrimeMass_pos_iff,x.rough_partition hz cube lock]
  constructor <;> intro h <;> linarith

/-- A linear full-mass lower bound and a quadratic bound on the two marked
split factors leave at least half the linear mass after square stripping. -/
theorem quadratic_extraction {N z : ℕ} {c B t M : ℝ} (hz : 2 ≤ z) (cube : N < z^3)
    (lock : x.Locked N z) (hc : 0 < c) (ht : 0 < t) (hM : 0 < M)
    (small : B*t ≤ c/4) (lower : c*t*M ≤ x.roughMass N z)
    (upper : x.multiMass N z ≤ B*t^2*M) (squares : x.squareMass N z ≤ c/4*t*M) :
    c/2*t*M ≤ x.roughPrimeMass N z ∧ Goldbach N := by
  have bound := mul_le_mul_of_nonneg_right small (mul_nonneg ht.le hM.le)
  rw [x.rough_partition hz cube lock] at lower
  have gap : c/2*t*M ≤ x.roughPrimeMass N z := by nlinarith
  have positive := lt_of_lt_of_le (show 0 < c/2*t*M by positivity) gap
  obtain ⟨a,ha,_⟩ := x.roughPrimeMass_pos_iff.mp positive
  obtain ⟨mem,pa,pb⟩ := mem_filter.mp ha
  exact ⟨gap,⟨a,N-a,pa,pb,by have := mem_range.mp mem; omega⟩⟩

end QuadraticValues
end UniversalSiegelWindow1Plus1
