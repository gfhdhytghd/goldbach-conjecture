import Sub120AlmostAllShort1Plus1.Prime

namespace Sub120AlmostAllShort1Plus1

/-- The smaller summand is distinguished by membership in (Y,2Y]. -/
def primeSummands (Y n : Nat) : List Nat :=
  (List.range' (Y+1) Y).filter (fun p => decide (p ≤ n ∧ Nat.Prime p ∧ Nat.Prime (n-p)))

theorem mem_primeSummands {p Y n : Nat} : p ∈ primeSummands Y n ↔
    Y < p ∧ p ≤ 2*Y ∧ ∃ r, Nat.Prime p ∧ Nat.Prime r ∧ p+r=n := by
  simp only [primeSummands,List.mem_filter,List.mem_range',Nat.one_mul,decide_eq_true_eq]
  constructor
  · rintro ⟨⟨i,hi,hp⟩,hn,hpp,hpr⟩
    exact ⟨by omega,by omega,n-p,hpp,hpr,by omega⟩
  · rintro ⟨hy,hyy,r,hp,hr,hs⟩
    exact ⟨⟨p-(Y+1),by omega,by omega⟩,by omega,hp,by simpa [show n-p=r by omega]⟩

theorem primeSummands_nodup (Y n : Nat) : (primeSummands Y n).Nodup :=
  List.Pairwise.filter _ (List.nodup_range' _)

def evenTargets (X h : Nat) : List Nat :=
  (List.range' (X+1) h).filter (fun n => n%2 == 0)

def moment (xs : List Nat) (f : Nat → Nat) : Nat := (xs.map f).sum
def rich (xs : List Nat) (f : Nat → Nat) (t : Nat) : Nat :=
  (xs.filter (fun n => decide (t ≤ f n))).length

private theorem double_product (K x : Nat) : 2*K*x ≤ x*x+K*K := by
  rcases Nat.le_total K x with h|h
  · obtain ⟨z,rfl⟩ := Nat.exists_eq_add_of_le h
    grind
  · obtain ⟨z,rfl⟩ := Nat.exists_eq_add_of_le h
    grind

theorem finite_moment_bound (xs : List Nat) (f : Nat → Nat) (K t : Nat) :
    2*K*moment xs f ≤ 2*K*t*xs.length + moment xs (fun n => f n*f n) + K*K*rich xs f t := by
  induction xs with
  | nil => simp [moment,rich]
  | cons n xs ih =>
    by_cases hit : t ≤ f n
    · have sq := double_product K (f n)
      simp [rich,moment,hit] at *
      grind
    · have lo := Nat.mul_le_mul_left (2*K) (show f n ≤ t by omega)
      simp [rich,moment,hit] at *
      grind

theorem positive_proportion {xs : List Nat} {f : Nat → Nat} {B t : Nat}
    (hb : 0 < B) (ht : 0 < t) (first : 2*t*xs.length ≤ moment xs f)
    (second : moment xs (fun n => f n*f n) ≤ B*xs.length*(t*t)) :
    xs.length ≤ B*rich xs f t := by
  have lower := Nat.mul_le_mul_left (2*(B*t)) first
  have upper := finite_moment_bound xs f (B*t) t
  have combined := Nat.le_trans lower upper
  have result : B*(t*t)*xs.length ≤ B*(t*t)*(B*rich xs f t) := by grind
  exact Nat.le_of_mul_le_mul_left result (Nat.mul_pos hb (Nat.mul_pos ht ht))

/-- Finite implication connecting the analytic moment estimates to actual prime pairs. -/
theorem binary_prime_multiplicity {X H Y B t : Nat} (hb : 0 < B) (ht : 0 < t)
    (first : 2*t*(evenTargets X H).length ≤
      moment (evenTargets X H) (fun n => (primeSummands Y n).length))
    (second : moment (evenTargets X H) (fun n => (primeSummands Y n).length^2) ≤
      B*(evenTargets X H).length*(t*t)) :
    (evenTargets X H).length ≤ B*rich (evenTargets X H) (fun n => (primeSummands Y n).length) t := by
  exact positive_proportion hb ht first (by simpa [Nat.pow_succ] using second)

/-- Two independently computed prime summands, both in (16,32]. -/
theorem example_202 : primeSummands 16 202 = [23,29] := by
  set_option maxRecDepth 8192 in decide +kernel

end Sub120AlmostAllShort1Plus1
