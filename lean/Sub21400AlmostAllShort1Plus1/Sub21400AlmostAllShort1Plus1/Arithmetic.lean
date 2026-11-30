import Std

namespace Nat

/-- A finite test for ordinary primality, with its unrestricted divisor characterization. -/
def Prime (p : Nat) : Prop := 2 ≤ p ∧ ∀ d : Fin p, d.val ∣ p → d.val = 1

instance (p : Nat) : Decidable (Prime p) :=
  inferInstanceAs (Decidable (2 ≤ p ∧ ∀ d : Fin p, d.val ∣ p → d.val = 1))

theorem prime_iff_divisors {p : Nat} :
    Prime p ↔ 2 ≤ p ∧ ∀ d, d ∣ p → d = 1 ∨ d = p := by
  constructor
  · rintro ⟨hp, hd⟩
    refine ⟨hp, fun d h => ?_⟩
    have := Nat.le_of_dvd (by omega : 0 < p) h
    by_cases lt : d < p
    · exact .inl (hd ⟨d, lt⟩ h)
    · exact .inr (by omega)
  · rintro ⟨hp, hd⟩
    refine ⟨hp, fun d h => ?_⟩
    have := d.isLt
    rcases hd d.val h with one | eq
    · exact one
    · omega

end Nat

namespace Sub21400AlmostAllShort1Plus1

def primeSummands (Y n : Nat) : List Nat :=
  (List.range' (Y+1) Y).filter fun p => decide (p.Prime ∧ (n-p).Prime)

def rY (Y n : Nat) : Nat := (primeSummands Y n).length

theorem primeSummands_spec {p Y n : Nat} :
    p ∈ primeSummands Y n ↔ Y < p ∧ p ≤ 2*Y ∧ p.Prime ∧ (n-p).Prime := by
  simp only [primeSummands, List.mem_filter, List.mem_range'_1, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨lo, hi⟩, hp, hq⟩
    exact ⟨by omega, by omega, hp, hq⟩
  · rintro ⟨lo, hi, hp, hq⟩
    exact ⟨⟨by omega, by omega⟩, hp, hq⟩

theorem primeSummands_distinct (Y n : Nat) : (primeSummands Y n).Nodup :=
  (List.nodup_range' _).filter _

def poorEven (X H Y threshold : Nat) : List Nat :=
  (List.range' (X+1) H).filter fun n => decide (n%2 = 0 ∧ rY Y n < threshold)

theorem outside_exceptions {X H Y threshold n : Nat} (left : X < n) (right : n ≤ X+H)
    (even : n%2 = 0) (good : n ∉ poorEven X H Y threshold) : threshold ≤ rY Y n := by
  simp [poorEven, List.mem_range'_1] at good
  omega

/-- Roughness expressed by the absence of any nonunit divisor below z. -/
def rough (z n : Nat) : Prop := ∀ d, d ∣ n → 1 < d → z ≤ d

theorem rough_below_square {z n : Nat} (hn : 2 ≤ n) (small : n < z*z)
    (h : rough z n) : n.Prime := by
  refine ⟨hn, fun d hd => ?_⟩
  by_cases one : d.val = 1
  · exact one
  · obtain ⟨v, hv⟩ := hd
    have dlt := d.isLt
    have dn : 1 < d.val := by
      by_cases h0 : d.val = 0
      · simp [h0] at hv; omega
      · omega
    have vn : 1 < v := by
      by_cases h0 : v = 0
      · simp [h0] at hv; omega
      · by_cases h1 : v = 1
        · simp [h1] at hv; omega
        · omega
    have zd := h d.val ⟨v, hv⟩ dn
    have zv := h v ⟨d.val, by simpa [Nat.mul_comm] using hv⟩ vn
    have bound := Nat.mul_le_mul zd zv
    omega

def principal (q n : Nat) : Int := if q.Coprime n then 1 else 0

theorem principal_mul (q u v : Nat) :
    principal q (u*v) = principal q u * principal q v := by
  grind [principal, Nat.coprime_mul_iff_right]

theorem principal_tuple (q : Nat) (xs : List Nat) :
    (xs.map (principal q)).prod = principal q xs.prod := by
  induction xs with
  | nil => simp [principal, Nat.Coprime]
  | cons x xs ih => simp [ih, principal_mul]

/-- Signed sums of all factor tuples of one integer commute with the imprimitive mask. -/
theorem masked_rows (q n : Nat) (rows : List (List Nat × Int))
    (same : ∀ row ∈ rows, row.1.prod = n) :
    (rows.map fun row => (row.1.map (principal q)).prod * row.2).sum =
      principal q n * (rows.map Prod.snd).sum := by
  induction rows with
  | nil => simp
  | cons row rows ih =>
    have ht := ih (fun v hv => same v (List.mem_cons_of_mem _ hv))
    have hh := same row (by simp)
    simp only [List.map_cons, List.sum_cons, Int.mul_add]
    rw [ht, principal_tuple, hh]

def total (xs : List Rat) : Rat := xs.sum
def energy (xs : List Rat) : Rat := (xs.map fun v => v*v).sum

private theorem dual (xs : List Rat) (d : Rat) :
    2*d*total xs ≤ energy xs + (xs.length : Rat)*d*d := by
  induction xs with
  | nil => simp [total, energy] <;> grind
  | cons v xs ih =>
    have sq : 0 ≤ (v-d)*(v-d) := by
      rcases (Rat.le_total (a := 0) (b := v-d)) with h | h
      · exact Rat.mul_nonneg h h
      · have hn : 0 ≤ -(v-d) := by grind
        have := Rat.mul_nonneg hn hn
        grind
    simp only [total, energy, List.map_cons, List.sum_cons, List.length_cons,
      Rat.natCast_add] at *
    grind

/-- Equal-length quarter samples whose signed masses differ force square energy. -/
theorem quarter_energy (early late : List Rat) (d : Rat) (pos : 0 ≤ d)
    (hlen : early.length = late.length)
    (gap : 2*(late.length : Rat)*d ≤ total late - total early) :
    2*(late.length : Rat)*d*d ≤ energy early + energy late := by
  have a := dual early (-d)
  have b := dual late d
  rw [hlen] at a
  have c := Rat.mul_le_mul_of_nonneg_right gap pos
  grind

end Sub21400AlmostAllShort1Plus1
