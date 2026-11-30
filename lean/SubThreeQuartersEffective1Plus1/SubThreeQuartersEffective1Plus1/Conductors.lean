import SubThreeQuartersEffective1Plus1.PrimePairs
import Init.Data.Nat.Coprime
import Init.Data.Nat.Lcm

namespace SubThreeQuartersEffective1Plus1.Conductors

/-- Integer descriptions of squarefree and primitive quadratic conductor shapes. -/
def Squarefree (n : Nat) := ∀ p, Nat.Prime p → ¬ p^2 ∣ n
def QuadraticShape (r : Nat) := (¬ 16 ∣ r) ∧ ∀ p, Nat.Prime p → p ≠ 2 → ¬ p^2 ∣ r

/-- Largest p-power up to exponent e dividing n (used only for positive conductors). -/
def fullPower (n p : Nat) : Nat → Nat
  | 0 => 1
  | e+1 => if p^(e+1) ∣ n then p^(e+1) else fullPower n p e

def localPart (n p : Nat) :=
  if isPrime p && decide (p^3 ∣ n) then fullPower n p n else 1

/-- Product of full prime powers at primes whose cube divides n. -/
def cubefullPart (n : Nat) := localPart n 2 * ((List.range' 3 n).map (localPart n)).prod

private theorem two_power_dvd {n : Nat} (h : ¬ 16 ∣ n) (e : Nat) : fullPower n 2 e ∣ 8 := by
  induction e with
  | zero => exact Nat.one_dvd _
  | succ e ih =>
    simp only [fullPower]; split
    next he =>
      apply Nat.pow_dvd_pow 2 (n := 3)
      exact Nat.le_of_not_gt (fun h4 => h (Nat.dvd_trans (Nat.pow_dvd_pow 2 (m := 4) h4) he))
    next => exact ih

private theorem prime_coprime {a p : Nat} (hp : Nat.Prime p) (h : ¬ p ∣ a) : Nat.Coprime p a := by
  rcases hp.2 _ (Nat.gcd_dvd_left p a) with one | eq
  · exact one
  · exact False.elim (h (eq ▸ Nat.gcd_dvd_right p a))

private theorem primePower_side {p r b k : Nat} (hp : Nat.Prime p) (cop : Nat.Coprime r b)
    (dvd : p^k ∣ r*b) : p^k ∣ r ∨ p^k ∣ b := by
  by_cases pr : p ∣ r
  · have pb : ¬ p ∣ b := by
      intro pb
      have both := Nat.dvd_gcd pr pb
      rw [cop.gcd_eq_one] at both
      have := Nat.eq_one_of_dvd_one both
      have := hp.1
      omega
    exact .inl ((show Nat.Coprime (p^k) b from Nat.gcd_pow_left_of_gcd_eq_one
      (prime_coprime hp pb)).dvd_of_dvd_mul_right dvd)
  · exact .inr ((show Nat.Coprime (p^k) r from Nat.gcd_pow_left_of_gcd_eq_one
      (prime_coprime hp pr)).dvd_of_dvd_mul_left dvd)

private theorem product_one {xs : List Nat} {f : Nat → Nat}
    (h : ∀ p ∈ xs, f p = 1) : (xs.map f).prod = 1 := by
  induction xs with
  | nil => rfl
  | cons p xs ih =>
    simp only [List.map_cons,List.prod_cons]
    rw [h p (by simp), ih (fun i hi => h i (by simp [hi])),Nat.one_mul]

theorem divisor_cubefull {r b d : Nat} (qr : QuadraticShape r) (sb : Squarefree b)
    (cop : Nat.Coprime r b) (dvd : d ∣ r*b) : cubefullPart d ∣ 8 := by
  have two : Nat.Prime 2 := (isPrime_iff 2).mp (by decide)
  have no16 : ¬ 16 ∣ d := by
    intro h
    rcases primePower_side (k := 4) two cop (Nat.dvd_trans h dvd) with left | right
    · exact qr.1 left
    · exact sb 2 two (Nat.dvd_trans (Nat.pow_dvd_pow 2 (by decide : 2 ≤ 4)) right)
  have odd : ∀ p ∈ List.range' 3 d, localPart d p = 1 := by
    intro p mem
    have ge := (List.mem_range'_1.mp mem).1
    unfold localPart; split
    next h =>
      obtain ⟨hp,h3⟩ : Nat.Prime p ∧ p^3 ∣ d := by simpa using h
      have h2 := Nat.dvd_trans (Nat.pow_dvd_pow p (by decide : 2 ≤ 3)) (Nat.dvd_trans h3 dvd)
      rcases primePower_side hp cop h2 with hr | hb
      · exact False.elim (qr.2 p hp (by omega) hr)
      · exact False.elim (sb p hp hb)
    next => rfl
  rw [cubefullPart, product_one odd, Nat.mul_one]
  unfold localPart
  split
  · exact two_power_dvd no16 d
  · exact Nat.one_dvd _

/-- A primitive product character factors through the lcm of its two moduli.
This input and the angular divisibility are the only character-theoretic hypotheses. -/
theorem linear_conductors {r b psi product : Nat} (qr : QuadraticShape r) (sb : Squarefree b)
    (cop : Nat.Coprime r b) (angular : psi ∣ r*b) (twist : product ∣ r.lcm psi) :
    cubefullPart psi ∣ 8 ∧ cubefullPart product ∣ 8 ∧
      cubefullPart psi ≤ 72 ∧ cubefullPart product ≤ 72 := by
  have a := divisor_cubefull qr sb cop angular
  have d := divisor_cubefull qr sb cop (Nat.dvd_trans twist
    (Nat.lcm_dvd (Nat.dvd_mul_right r b) angular))
  have ha := Nat.le_of_dvd (by decide : 0 < 8) a
  have hd := Nat.le_of_dvd (by decide : 0 < 8) d
  exact ⟨a,d,by omega,by omega⟩

end SubThreeQuartersEffective1Plus1.Conductors
