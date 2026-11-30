import SubQuarterLowLevelGamma01Plus1.Endpoint

namespace AM5
open TrackQ TrackQ.Dirichlet AI2

/-- The FULL high-divisor sum at r=2*h*s. Both the small and the large
complementary-prime regimes occur when the cutoff crosses a fourth root. -/
theorem signed_divisors {h s L : Nat} (hh : TrackQ.Prime h) (hs : TrackQ.Prime s)
    (oddH : h ≠ 2) (oddS : s ≠ 2) (diff : h ≠ s)
    (two : 2 < L) (range : h < L ∧ L ≤ 2*h ∧ L ≤ h*s)
    (loc : 2*s < L ∨ L ≤ s) : levelTail (2*(h*s)) L = 1 := by
  have p₂ : TrackQ.Prime 2 := by decide
  have hpos : 0 < h := by have := hh.1; omega
  have spos : 0 < s := by have := hs.1; omega
  have cop := hh.coprime hs diff
  have ch := p₂.coprime hh (Ne.symm oddH)
  have cs := p₂.coprime hs (Ne.symm oddS)
  have cm := ch.mul_right cs
  unfold levelTail
  rw [divisor_product (by decide : 0 < 2) (Nat.mul_pos hpos spos) cm,divisor_prime p₂]
  simp only [divisor_product hpos spos cop,divisor_prime hh,divisor_prime hs,Nat.one_mul,Nat.mul_one]
  simp only [moebius_multiplicative (by decide : 0 < 2) (Nat.mul_pos hpos spos) cm,
    moebius_multiplicative hpos spos cop,moebius_multiplicative (by decide : 0 < 2) hpos ch,
    moebius_multiplicative (by decide : 0 < 2) spos cs, moebius_prime hh,moebius_prime hs,
    moebius_prime p₂,moebius_one]
  rcases loc with small | big <;> obtain ⟨_,_,_⟩ := range <;> split <;> split <;>
    repeat' first | omega | split

/-- Opposite signs occur already among true prime multipliers. -/
theorem multiplier_signs {a : Nat} (pa : TrackQ.Prime a) (diff : a ≠ 3) :
    moebius a = -1 ∧ moebius (3*a) = 1 := by
  have p₃ : TrackQ.Prime 3 := by decide
  have pos := pa.1
  rw [moebius_multiplicative (by decide) (by omega) (p₃.coprime pa (Ne.symm diff)),
    moebius_prime pa,moebius_prime p₃]
  decide

end AM5
