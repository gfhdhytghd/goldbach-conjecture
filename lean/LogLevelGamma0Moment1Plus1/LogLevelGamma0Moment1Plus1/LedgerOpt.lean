import Std

namespace AN5.LedgerOpt

/-- Each inequality is the saving of an actual power-priced row. The last
disjunction records an empty omitted band at the geometric denominator cap. -/
def Paid (v r s b p m k : Rat) : Prop :=
  0 < b ∧ b ≤ 3/8 ∧ 0 < s ∧ 0 < r ∧ r < v ∧ 2*v < 1/2 ∧ r+s < p ∧ p < v/2 ∧
  0 ≤ m ∧ m ≤ 1/2-b ∧ m < 1/2-r ∧ 0 < k ∧
  k ≤ r/2 ∧ k ≤ v/4 ∧ k ≤ (v-r)/2 ∧ k ≤ (1/2-v)/4 ∧ k ≤ v/2-p ∧
  k ≤ b/2 ∧ (m = 1/2-b ∨ k ≤ 2*m-(1-v-b)/2)

theorem upper {v r s b p m k : Rat} (h : Paid v r s b p m k) :
    k ≤ b/2 ∧ k < 1/24 ∧ (p < b → k < b/2) := by grind [Paid]

def speedV (k : Rat) := 1/8+3*k
def keep (b k : Rat) := min ((1-speedV k)/4) (1/2-b)

theorem witness {b k : Rat} (hb : 0 < b ∧ b ≤ 3/8)
    (hk : 0 < k ∧ k < 1/24 ∧ k ≤ b/2) :
    Paid (speedV k) (2*k) ((1/24-k)/2) b (k+1/24) (keep b k) k := by
  unfold Paid keep speedV
  rw [Rat.min_def]
  split <;> (repeat' apply And.intro) <;> grind only

theorem gain_iff (b k : Rat) (hb : 0 < b ∧ b ≤ 3/8) :
    (∃ v r s p m, Paid v r s b p m k) ↔ 0 < k ∧ k < 1/24 ∧ k ≤ b/2 := by
  constructor
  · rintro ⟨_,_,_,_,_,h⟩
    have := upper h
    grind [Paid]
  · intro hk
    exact ⟨_,_,_,_,_,witness hb hk⟩

theorem high_rows {v r s b p m k x a z n : Rat} (h : Paid v r s b p m k)
    (box : b ≤ z ∧ z ≤ x ∧ v ≤ a ∧ 0 ≤ n ∧ n ≤ 1/2-z) :
    1-z/2 ≤ 1-k ∧ 1+min r (x-z)/2-(a+z)/2 ≤ 1-k ∧
    (m < n → 3/2-2*n-(a+z)/2 ≤ 1-k) ∧ (z ≤ p → 1+p-v/2 ≤ 1-k) := by
  rw [Rat.min_def]
  split <;> grind [Paid]

/-- Active equations of a proper-truncation vertex on a fixed-b slice.
Together with either active gain bound they have a unique solution. -/
theorem vertex {v r s b p m k : Rat}
    (active : s=0 ∧ p=r+s ∧ k=r/2 ∧ k=v/2-p ∧ k=2*m-(1-v-b)/2)
    (face : k=b/2 ∨ v=1/4) :
    (v=6*k ∧ r=2*k ∧ p=2*k ∧ m=(1-v-b+2*k)/4) ∧ (k=b/2 ∨ k=1/24) := by
  grind only

theorem vertices (v r s p m k : Rat) (b : Rat)
    (h : s=0 ∧ p=r+s ∧ k=r/2 ∧ k=v/2-p ∧ k=2*m-(1-v-b)/2) :
    (b=1/16 → k=b/2 → v=3/16 ∧ m=13/64 ∧ k=1/32) ∧
    (b=1/8 → v=1/4 → m=17/96 ∧ k=1/24) ∧
    (b=3/16 → v=1/4 → m=31/192 ∧ k=1/24) := by grind only

theorem benchmarks :
    Paid (7/32) (1/16) (1/192) (1/16) (7/96) (25/128) (1/32) ∧
    Paid (49/200) (2/25) (1/1200) (1/8) (49/600) (151/800) (1/25) ∧
    Paid (49/200) (2/25) (1/1200) (3/16) (49/600) (151/800) (1/25) := by
  unfold Paid
  decide +kernel

theorem beyond_sixteenth :
    ∃ v r s p m, Paid v r s (1/32) p m (1/64) := by
  exact (gain_iff _ _ (by decide +kernel)).mpr (by decide +kernel)

theorem moment_exponents :
    (3/2-(15/64+3/8)/2 : Rat)=153/128 ∧
    (4-15/64-3/8 : Rat)=217/64 ∧ (3-(3/8-15/64) : Rat)=183/64 := by decide +kernel

/-- Feasible point in the closure of the proper-cap slice together with its six
active faces. The min splits at beta=1/12. Coordinates are not rounded. -/
theorem primal_vertex {b : Rat} (hb : 0 < b ∧ b ≤ 3/8) :
    let k := min (b/2) (1/24)
    let v := 6*k
    let r := 2*k
    let s : Rat := 0
    let p := r
    let m := (1-v-b+2*k)/4
    0 < k ∧ 0 ≤ r ∧ r ≤ v ∧ 2*v ≤ 1/2 ∧ r+s ≤ p ∧ p ≤ v/2 ∧
    0 ≤ m ∧ m < 1/2-b ∧ m < 1/2-r ∧ k ≤ v/4 ∧ k ≤ (v-r)/2 ∧
    k ≤ (1/2-v)/4 ∧ k ≤ b/2 ∧ s=0 ∧ p=r+s ∧ k=r/2 ∧
    k=v/2-p ∧ k=2*m-(1-v-b)/2 ∧ (k=b/2 ∨ v=1/4) := by
  dsimp only
  rw [Rat.min_def]
  split <;> (repeat' apply And.intro) <;> grind only

theorem clean_iff {b k : Rat} (hb : 0 < b ∧ b ≤ 3/8) :
    (∃ v r s p m, Paid v r s b p m k ∧ p < b) ↔ 0 < k ∧ k < 1/24 ∧ k < b/2 := by
  constructor
  · rintro ⟨_,_,_,_,_,h,hp⟩
    have hu := upper h
    grind [Paid]
  · rintro ⟨hk,top,high⟩
    let h := min ((1/24-k)/2) ((b-2*k)/4)
    have gaps : 0 < h ∧ h ≤ (1/24-k)/2 ∧ h ≤ (b-2*k)/4 := by
      unfold h
      rw [Rat.min_def]
      split <;> grind only
    refine ⟨speedV k,2*k,h,2*k+2*h,keep b k,?_,by grind only⟩
    unfold Paid keep speedV
    rw [Rat.min_def]
    split <;> (repeat' apply And.intro) <;> grind only

end AN5.LedgerOpt
