import Std

namespace Sub38PubSub370RoughChowla1Plus1

/-- Splitting a support modulus at every pair of nominal capacities. -/
def SplitsTwo (D d : Rat) : Prop :=
  ∀ R : Rat, 1 ≤ R → R ≤ D →
    ∃ j k : Nat, 0 < j ∧ 0 < k ∧ (j : Rat)*k = d ∧ (j : Rat) ≤ R ∧ (k : Rat)*R ≤ D

/-- Definition 2.1 of Polymath for i=1, in multiplication form. -/
def DenselyDivisible (y d : Rat) : Prop :=
  ∀ R : Rat, 1 ≤ R → R ≤ y*d →
    ∃ j k : Nat, (j : Rat)*k = d ∧ (j : Rat) ≤ R ∧ R ≤ y*j

theorem dense_of_splits {D d y : Rat} (hd : 1 ≤ d)
    (hD : D ≤ y*d) (hdD : d ≤ D) (h : SplitsTwo D d) (natD : ∃ n : Nat, d = n) :
    DenselyDivisible y d := by
  intro R hR hmax
  by_cases hr : R ≤ D
  · obtain ⟨j,k,hj,_,eq,le,cap⟩ := h R hR hr
    refine ⟨j,k,eq,le,?_⟩
    have pos : (0:Rat) < (k:Rat) := Rat.natCast_pos.mpr (by omega)
    apply Rat.le_of_mul_le_mul_right (c := (k:Rat)) _ pos
    calc R*k = (k:Rat)*R := Rat.mul_comm ..
         _ ≤ D := cap
         _ ≤ y*d := hD
         _ = (y*j)*k := by rw [← eq]; grind
  · obtain ⟨n,rfl⟩ := natD
    exact ⟨n,1,by simp,by grind,hmax⟩

def publishedLevel (a : Rat) := max (min ((12+5*a)/27) (1-a))
    (min ((12+5*a)/27) (9/17))

/-- Local size s and nominal support t occur with opposite signs in the
    dense-divisibility tolerance. The worst value in either spectral test is s=t. -/
theorem polymath_size_slack {a s t : Rat} (hst : s ≤ t) :
    27*(s-1/2)+15*(t-s)+5*(1/2-a) ≤ 27*(t-1/2)+5*(1/2-a) ∧
    34*(s-1/2)+14*(t-s) ≤ 34*(t-1/2) := by grind

theorem published_branches {a : Rat} :
    (a ≤ 15/32 → publishedLevel a = (12+5*a)/27) ∧
    (15/32 ≤ a → a ≤ 8/17 → publishedLevel a = 1-a) ∧
    (8/17 ≤ a → publishedLevel a = 9/17) := by
  unfold publishedLevel
  grind

def kappa : Rat := 7/32

/-- The closed exponent polytope of Lichtman's Proposition 5.2 at residue exponent 1. -/
def Disperses (n v₁ v₂ v₃ : Rat) : Prop :=
  0 ≤ v₁ ∧ 0 ≤ v₂ ∧ 0 ≤ v₃ ∧ v₁ ≤ n ∧ 2*n+v₂+2*v₃ ≤ 1 ∧
  kappa+n+v₁+5*v₂+2*v₃ ≤ 2 ∧
  2*kappa*(n+v₃-v₂)+n+v₁+5*v₂+2*v₃ ≤ 2

theorem raw_ceiling {n v₁ v₂ v₃ : Rat} (h : Disperses n v₁ v₂ v₃) :
    v₁+v₂+v₃ ≤ min (1-n) (153/256) := by
  unfold Disperses kappa at h
  grind

theorem raw_attainment {n t : Rat} (hn : 1/3 ≤ n) (ht : 1/2 ≤ t)
    (h : t ≤ min (1-n) (153/256)) : Disperses n n (2*t-1) (1-t-n) := by
  unfold Disperses kappa
  grind

def mixedLevel (b : Rat) := min ((1+b)/2) ((2-kappa-3*b)/2)

/-- The pinned prime occupies the second modulus slot. The other two slots
    are precisely the two factors of the quotient lower weight. -/
theorem pinned_split {n b t : Rat} (hn : 0 ≤ n) (hn' : n ≤ 1/3)
    (hb : 3/25 ≤ b) (hb' : b ≤ 1/5) (ht : 1/2+1/25 ≤ t) (hc : t ≤ mixedLevel b) :
    Disperses n n b (t-n-b) := by
  unfold Disperses kappa
  unfold mixedLevel kappa at hc
  grind

theorem greedy_floor {t : Rat} (ht : t < 249/448) :
    2*(2*t-1) < (2-2*t-kappa)/3 ∧
    2*(2*t-1) < (1-(1+kappa)*t)/(3/2-2*kappa) ∧
    3/25 < (2-2*t-kappa)/3 ∧ 3/25 < (1-(1+kappa)*t)/(3/2-2*kappa) := by
  unfold kappa
  grind

/-- Two large sieve primes cannot both enter the first bin of this LP split. -/
theorem unsupported_split {p q : Rat} (hp : 193/1000 < p) (hq : 193/1000 < q) :
    192/1000 < p ∧ 192/1000 < q ∧ 379/1000 < p+q := by grind

end Sub38PubSub370RoughChowla1Plus1
