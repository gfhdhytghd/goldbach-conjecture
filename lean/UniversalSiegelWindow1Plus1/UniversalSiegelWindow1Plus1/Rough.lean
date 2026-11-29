module
public import UniversalSiegelWindow1Plus1.Weights
public import Mathlib.Data.Nat.Sqrt

@[expose] public section
namespace UniversalSiegelWindow1Plus1

def Rough (z m : ℕ) := ∀ p, p.Prime → p ∣ m → z ≤ p

open scoped Classical

def PrimeSquare (m : ℕ) := ∃ p : ℕ, p.Prime ∧ m = p^2

private theorem lower_prod (z : ℕ) (xs : List ℕ) (h : ∀ p ∈ xs, z ≤ p) :
    z^xs.length ≤ xs.prod := by
  induction xs with
  | nil => simp
  | cons a as ih =>
    rw [List.length_cons, pow_succ', List.prod_cons]
    exact Nat.mul_le_mul (h a (by simp)) (ih fun p hp => h p (by simp [hp]))

theorem rough_factorization {z N m : ℕ} (hz : 2 ≤ z) (cube : N < z^3)
    (zm : z ≤ m) (mn : m ≤ N) (hr : Rough z m) :
    m.Prime ∨ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ z ≤ p ∧ z ≤ q ∧ m = p*q := by
  have hm : m ≠ 0 := by omega
  have prod := Nat.prod_primeFactorsList hm
  have factors (p) (hp : p ∈ m.primeFactorsList) : p.Prime ∧ z ≤ p := by
    obtain ⟨pp,dvd⟩ := (Nat.mem_primeFactorsList hm).mp hp
    exact ⟨pp,hr p pp dvd⟩
  have len : m.primeFactorsList.length ≤ 2 := by
    by_contra! big
    have le := Nat.pow_le_pow_right (by omega : 0 < z) (show 3 ≤ m.primeFactorsList.length by omega)
    have bound := lower_prod z m.primeFactorsList fun p hp => (factors p hp).2
    omega
  cases eqn : m.primeFactorsList with
  | nil => simp [eqn] at prod; omega
  | cons p ps =>
    have fp := factors p (by simp [eqn])
    cases ps with
    | nil => simp [eqn] at prod; exact Or.inl (prod ▸ fp.1)
    | cons q qs =>
      have fq := factors q (by simp [eqn])
      cases qs with
      | nil =>
        exact Or.inr ⟨p,q,fp.1,fq.1,fp.2,fq.2,by simpa [eqn] using prod.symm⟩
      | cons t ts => simp [eqn] at len

/-- Count prime-square endpoints through N. The injective index is the base,
and only the bases 1,...,floor(sqrt N) need to be considered. -/
theorem prime_square_count (N : ℕ) :
    ((Finset.range (N+1)).filter PrimeSquare).card ≤ N.sqrt := by
  classical
  let bases := Finset.Icc 1 N.sqrt
  have sub : ((Finset.range (N+1)).filter PrimeSquare) ⊆
      bases.image (· ^ 2) := by
    intro m hm
    obtain ⟨mem, sq⟩ := Finset.mem_filter.mp hm
    obtain ⟨p,hp,rfl⟩ := sq
    have h := Finset.mem_range.mp mem
    exact Finset.mem_image.mpr ⟨p, Finset.mem_Icc.mpr
      ⟨hp.one_le, Nat.le_sqrt.mpr (by simpa [pow_two] using Nat.le_of_lt_succ h)⟩,rfl⟩
  exact (Finset.card_le_card sub).trans (Finset.card_image_le.trans (by simp [bases]))

namespace QuadraticValues

variable (x : QuadraticValues)

/-- Multiplicity is retained, even when the same split prime divides both endpoints. -/
noncomputable def splitCount (n : ℕ) : ℕ := by
  classical exact (n.primeFactorsList.filter fun p => decide (x.χ p = 1)).length

theorem splitCount_prime {p : ℕ} (hp : p.Prime) :
    x.splitCount p = (if x.χ p = 1 then 1 else 0) := by
  classical
  by_cases h : x.χ p = 1 <;> simp [splitCount, Nat.primeFactorsList_prime hp, h]

theorem splitCount_mul {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    x.splitCount (a*b) = x.splitCount a + x.splitCount b := by
  classical
  have eqn := (Nat.perm_primeFactorsList_mul ha hb).filter (fun p => decide (x.χ p = 1))
  simpa [splitCount] using eqn.length_eq

noncomputable def roughWeight (z n : ℕ) : ℝ := by
  classical exact if z ≤ n ∧ Rough z n then x.weight n else 0

theorem splitCount_endpoint {N z m : ℕ} (hz : 2 ≤ z) (cube : N < z^3)
    (zm : z ≤ m) (mn : m ≤ N) (rough : Rough z m) (ns : ¬PrimeSquare m)
    (unit : x.χ m ≠ 0) (survives : x.weight m ≠ 0) :
    x.splitCount m = (if x.χ m = 1 then 1 else 0) + (if m.Prime then 0 else 1) := by
  classical
  rcases rough_factorization hz cube zm mn rough with prime | ⟨p,q,hp,hq,_,_,rfl⟩
  · simp [x.splitCount_prime prime, prime]
  · have distinct : p ≠ q := by rintro rfl; exact ns ⟨p,hp,by ring⟩
    have comp : ¬(p*q).Prime := Nat.not_prime_mul hp.ne_one hq.ne_one
    rw [x.splitCount_mul hp.ne_zero hq.ne_zero, x.splitCount_prime hp,
      x.splitCount_prime hq, map_mul]
    rw [map_mul] at unit
    rcases x.signs p with sp | sp | sp <;> rcases x.signs q with sq | sq | sq <;>
      first | exact (survives (x.inert_times_inert hp hq distinct sp sq)).elim
            | solve | simp [sp,sq] at unit | norm_num [sp,sq,comp]

/-- Exact split-factor multiplicity is one plus the number of composite endpoints. -/
theorem parity_lock_multiplicity {N z a b : ℕ} (hz : 2 ≤ z) (cube : N < z^3)
    (total : a+b = N) (opp : x.χ a * x.χ b = -1)
    (na : ¬PrimeSquare a) (nb : ¬PrimeSquare b)
    (survives : 0 < x.roughWeight z a * x.roughWeight z b) :
    x.splitCount a + x.splitCount b =
      1 + (if a.Prime then 0 else 1) + (if b.Prime then 0 else 1) := by
  classical
  have h := ne_of_gt survives
  by_cases ra : z ≤ a ∧ Rough z a <;> by_cases rb : z ≤ b ∧ Rough z b <;>
    simp [roughWeight,ra,rb] at h
  obtain ⟨wa,wb⟩ := h
  have ua : x.χ a ≠ 0 := by intro ha; simp [ha] at opp
  have ub : x.χ b ≠ 0 := by intro hb; simp [hb] at opp
  rw [x.splitCount_endpoint hz cube ra.1 (by omega) ra.2 na ua wa,
    x.splitCount_endpoint hz cube rb.1 (by omega) rb.2 nb ub wb]
  have signsSum : (if x.χ a = 1 then 1 else 0) + (if x.χ b = 1 then 1 else 0) = (1:ℕ) := by
    rcases x.signs a with sa | sa | sa <;> rcases x.signs b with sb | sb | sb <;>
      first | solve | norm_num [sa,sb] at opp | norm_num [sa,sb]
  omega

theorem parity_lock_dichotomy {N z a b : ℕ} (hz : 2 ≤ z) (cube : N < z^3)
    (total : a+b = N) (opp : x.χ a * x.χ b = -1)
    (na : ¬PrimeSquare a) (nb : ¬PrimeSquare b)
    (survives : 0 < x.roughWeight z a * x.roughWeight z b) :
    (x.splitCount a + x.splitCount b = 1 ↔ a.Prime ∧ b.Prime) ∧
    (2 ≤ x.splitCount a + x.splitCount b ↔ ¬(a.Prime ∧ b.Prime)) ∧
    x.splitCount a + x.splitCount b ≤ 3 := by
  rw [x.parity_lock_multiplicity hz cube total opp na nb survives]
  by_cases pa : a.Prime <;> by_cases pb : b.Prime <;> simp [pa,pb]

end QuadraticValues
end UniversalSiegelWindow1Plus1
