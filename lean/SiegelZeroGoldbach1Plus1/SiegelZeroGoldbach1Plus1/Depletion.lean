import SiegelZeroGoldbach1Plus1.Factorization

namespace SiegelZeroGoldbach1Plus1

def Goldbach (n : Nat) : Prop := ∃ p q : Nat, Prime p ∧ Prime q ∧ n = p + q

/-- Only multiplicativity and the three real character values enter the local argument. -/
structure RealCharacterValues where
  chi : Nat → Int
  values : ∀ p, chi p = -1 ∨ chi p = 0 ∨ chi p = 1
  mul : ∀ a b, chi (a*b) = chi a * chi b

theorem negative_rough (x : RealCharacterValues) {N z m : Nat}
    (hz : 2 ≤ z) (cube : N < z^3) (lo : z ≤ m) (hi : m ≤ N)
    (rough : Rough z m) (neg : x.chi m = -1) :
    Prime m ∨ ∃ p q, Prime p ∧ Prime q ∧ z ≤ p ∧ z ≤ q ∧
      m = p*q ∧ x.chi p = 1 ∧ x.chi q = -1 := by
  rcases (rough_dichotomy hz cube lo hi).mp rough with prime | ⟨p,q,hp,hq,zp,pq,eq⟩
  · exact .inl prime
  · right
    have zq := Nat.le_trans zp pq
    rw [eq, x.mul] at neg
    rcases x.values p with pneg | pzero | ppos <;>
      rcases x.values q with qneg | qzero | qpos <;> simp [*] at neg
    · exact ⟨q,p,hq,hp,zq,zp,eq.trans (Nat.mul_comm ..),qpos,pneg⟩
    · exact ⟨p,q,hp,hq,zp,zq,eq,ppos,qneg⟩

/-- A negatively selected rough pair with no depleted prime divisor gives actual witnesses. -/
theorem rough_pair_to_goldbach (x : RealCharacterValues) {N z a b : Nat}
    (hz : 2 ≤ z) (cube : N < z^3) (sum : N = a+b) (za : z ≤ a) (zb : z ≤ b)
    (ra : Rough z a) (rb : Rough z b) (ca : x.chi a = -1) (cb : x.chi b = -1)
    (noSplit : ∀ p, Prime p → z ≤ p → x.chi p = 1 → ¬p ∣ a*b) : Goldbach N := by
  have endpoint {m : Nat} (hm : m ∣ a*b) (zm : z ≤ m) (mn : m ≤ N)
      (rm : Rough z m) (cm : x.chi m = -1) : Prime m := by
    rcases negative_rough x hz cube zm mn rm cm with prime | ⟨p,q,hp,_,zp,_,eq,split,_⟩
    · exact prime
    · exact (noSplit p hp zp split (Nat.dvd_trans (eq ▸ Nat.dvd_mul_right ..) hm)).elim
  exact ⟨a,b,endpoint (Nat.dvd_mul_right ..) za (by omega) ra ca,
    endpoint (Nat.dvd_mul_left ..) zb (by omega) rb cb, sum⟩

end SiegelZeroGoldbach1Plus1
