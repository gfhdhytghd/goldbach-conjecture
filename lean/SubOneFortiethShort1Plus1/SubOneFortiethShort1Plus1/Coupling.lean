import SubOneFortiethShort1Plus1.Primes

namespace SubOneFortiethShort1Plus1

/-- Offsets of two summands in a target U < n ≤ U+H stay in the same
colour block when the small prime is H sites past its left boundary. -/
theorem same_block {T H p d : Nat} (ht : 0 < T) (hl : H ≤ p%T) (hd : d ≤ H) :
    (p-d)/T = p/T := by
  have hmod := Nat.mod_lt p ht
  have hdecomp := Nat.div_add_mod p T
  have heq : p-d = T*(p/T) + (p%T-d) := by omega
  rw [heq, Nat.mul_add_div ht, Nat.div_eq_of_lt (by omega : p%T-d < T), Nat.add_zero]

def redPrime (T H : Nat) (colour : Nat → Bool) (p : Nat) : Prop :=
  p.Prime ∧ H ≤ p%T ∧ colour (p/T) = true

def bluePrime (U T : Nat) (colour : Nat → Bool) (q : Nat) : Prop :=
  q.Prime ∧ colour ((U-q)/T) = false

theorem reflected_exclusion {U T H p q : Nat} (colour : Nat → Bool)
    (ht : 0 < T) (hr : redPrime T H colour p) (hb : bluePrime U T colour q)
    (hl : U < p+q) (hh : p+q ≤ U+H) : False := by
  have hblock := same_block ht hr.2.1 (show p+q-U ≤ H by omega)
  have hmod := Nat.mod_le p T
  have hx : p - (p+q-U) = U-q := by omega
  rw [hx] at hblock
  have := hr.2.2
  have hc := hb.2
  rw [hblock] at hc
  simp_all

/-- One stage of the unrestricted obstruction. Large primes above U+H
are untouched. The end collar catches every small partner p ≤ M. -/
def stagePrime (U M T H : Nat) (colour : Nat → Bool) (p : Nat) : Prop :=
  p.Prime ∧ (U+H < p ∨ (p+M ≤ U ∧ (p ≤ M ∨
    (2*p ≤ U ∧ redPrime T H colour p) ∨
    (U+2*H < 2*p ∧ bluePrime U T colour p))))

private theorem ordered_stage_exclusion {U M T H p q : Nat} (colour : Nat → Bool)
    (ht : 0 < T) (hpq : p ≤ q) (hp : stagePrime U M T H colour p)
    (hq : stagePrime U M T H colour q) (hl : U < p+q) (hu : p+q ≤ U+H) : False := by
  obtain ⟨_, wide | ⟨ep, ps⟩⟩ := hp
  · omega
  obtain ⟨_, wide | ⟨eq', qs⟩⟩ := hq
  · omega
  rcases ps with tiny | ⟨_, red⟩ | ⟨big, _⟩
  · omega
  · rcases qs with tiny | ⟨small, _⟩ | ⟨_, blue⟩
    · omega
    · omega
    · exact reflected_exclusion colour ht red blue hl hu
  · omega

theorem unrestricted_exclusion {U M T H p q : Nat} (colour : Nat → Bool)
    (ht : 0 < T) (hp : stagePrime U M T H colour p)
    (hq : stagePrime U M T H colour q) (hl : U < p+q) (hu : p+q ≤ U+H) : False := by
  by_cases h : p ≤ q
  · exact ordered_stage_exclusion colour ht h hp hq hl hu
  · exact ordered_stage_exclusion colour ht (by omega) hq hp (by omega) (by omega)

end SubOneFortiethShort1Plus1
