import Sub55CenteredGoldbach1Plus1.Finite

namespace AJ3

def starts (x H : Nat) : List Nat := [x, x+H/3, x+2*(H/3), x+3*(H/3)]
def left (u h : Nat) := List.range' ((u+1)/2-h) (2*h+1)
def right (u h : Nat) := List.range' (u/2-h) ((u+1)/2+2*h-(u/2-h)+1)
def centered (N H p : Nat) := N ≤ 2*p+2*H ∧ 2*p ≤ N+2*H

theorem centered_iff_distance {N H p : Nat} :
    centered N H p ↔ ((2*(p:Int)-(N:Int)).natAbs ≤ 2*H) := by
  by_cases h : 0≤2*(p:Int)-(N:Int)
  · have eq := Int.ofNat_natAbs_of_nonneg h
    unfold centered
    omega
  · have eq := Int.ofNat_natAbs_of_nonpos (Int.le_of_lt (Int.lt_of_not_ge h))
    unfold centered
    omega

theorem cover {x H n : Nat} (hH : 12 ≤ H) (hn : x<n ∧ n≤x+H) :
    ∃ u ∈ starts x H, u<n ∧ n≤u+H/3 := by
  simp only [starts, List.mem_cons, List.not_mem_nil, or_false]
  by_cases a : n≤x+H/3
  · exact ⟨x,by simp,by omega⟩
  by_cases b : n≤x+2*(H/3)
  · exact ⟨_,.inr (.inl rfl),by omega⟩
  by_cases c : n≤x+3*(H/3)
  · exact ⟨_,.inr (.inr (.inl rfl)),by omega⟩
  exact ⟨_,.inr (.inr (.inr rfl)),by omega⟩

theorem reflect_center {u h H N p : Nat} (hu : 2*h ≤ u) (hh : 3*h ≤ H)
    (hn : u<N ∧ N≤u+h) (hp : p ∈ left u h) :
    p≤N ∧ N-p ∈ right u h ∧ centered N H p ∧ centered N H (N-p) ∧
    N≤2*p+3*h ∧ 2*p≤N+3*h := by
  simp only [left, right, List.mem_range'_1, centered] at *; omega

theorem window_lengths {u h : Nat} (hu : 2*h ≤ u) :
    (left u h).length = 2*h+1 ∧ (right u h).length = 3*h+1+u%2 := by
  simp [left, right]; omega

end AJ3
