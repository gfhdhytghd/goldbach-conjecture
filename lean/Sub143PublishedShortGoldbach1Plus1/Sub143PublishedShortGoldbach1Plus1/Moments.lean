import Sub143PublishedShortGoldbach1Plus1.Primes

namespace Sub143PublishedShortGoldbach1Plus1

def summands (Y n : Nat) : List Nat :=
  (List.range' (Y+1) Y).filter fun p => decide (p ≤ n ∧ p.Prime ∧ (n-p).Prime)

theorem mem_summands {p Y n : Nat} :
    p ∈ summands Y n ↔ Y < p ∧ p ≤ 2*Y ∧ p ≤ n ∧ p.Prime ∧ (n-p).Prime := by
  simp only [summands, List.mem_filter, List.mem_range'_1, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨hp, hq⟩, h⟩
    exact ⟨by omega, by omega, h⟩
  · rintro ⟨hp, hq, h⟩
    exact ⟨⟨by omega, by omega⟩, h⟩

theorem distinct_summands (Y n : Nat) : (summands Y n).Nodup :=
  List.Pairwise.filter _ (List.nodup_range' (step := 1) (by decide))

def reps (Y n : Nat) := if n % 2 = 0 then (summands Y n).length else 0

theorem represented {Y n : Nat} (h : 0 < reps Y n) : goldbach n := by
  by_cases he : n % 2 = 0
  · simp [reps, he] at h
    obtain ⟨p, hp⟩ := List.length_pos_iff_exists_mem.mp h
    have hh := mem_summands.mp hp
    exact ⟨he, p, n-p, hh.2.2.2.1, hh.2.2.2.2, by omega⟩
  · simp [reps, he] at h

def mass (r : Nat → Nat) (xs : List Nat) := (xs.map r).sum
def energy (r : Nat → Nat) (xs : List Nat) := (xs.map fun n => r n * r n).sum
def rich (r : Nat → Nat) (D : Nat) (xs : List Nat) := xs.filter fun n => decide (D ≤ r n)

private theorem young (r K : Nat) : 2*K*r ≤ r*r + K*K := by
  by_cases h : r ≤ K
  · have h' : K = r + (K-r) := by omega
    rw [h']
    grind
  · have h' : r = K + (r-K) := by omega
    rw [h']
    grind

theorem truncated_moment (r : Nat → Nat) (K D : Nat) (xs : List Nat) :
    2*K*mass r xs ≤ 2*K*D*xs.length + energy r xs + K*K*(rich r D xs).length := by
  induction xs with
  | nil => simp [mass, energy, rich]
  | cons n xs ih =>
    by_cases h : D ≤ r n
    · have hy := young (r n) K
      simp only [mass, energy, List.map_cons, List.sum_cons, List.length_cons,
        rich, List.filter_cons, decide_eq_true_eq, h, ite_true,
        Nat.mul_add, Nat.mul_one] at *
      grind
    · have hy := Nat.mul_le_mul_left (2*K) (Nat.le_of_lt (Nat.lt_of_not_ge h))
      simp only [mass, energy, List.map_cons, List.sum_cons, List.length_cons,
        rich, List.filter_cons, decide_eq_true_eq, h, ite_false,
        Nat.mul_add, Nat.mul_one] at *
      grind

/-- Discrete second-moment bound, with an integer representation threshold. -/
theorem positive_proportion (r : Nat → Nat) (xs : List Nat) {B D : Nat}
    (hB : 0 < B) (hD : 0 < D) (h1 : 2*D*xs.length ≤ mass r xs)
    (h2 : energy r xs ≤ B*D*D*xs.length) :
    xs.length ≤ B * (rich r D xs).length := by
  have ht := truncated_moment r (B*D) D xs
  have hl := Nat.mul_le_mul_left (2*(B*D)) h1
  have hscaled : B*D*D * xs.length ≤ B*D*D * (B*(rich r D xs).length) := by
    grind
  exact Nat.le_of_mul_le_mul_left hscaled (Nat.mul_pos (Nat.mul_pos hB hD) hD)

def window (X H : Nat) := List.range' (X+1) H

theorem window_spec {n X H : Nat} : n ∈ window X H ↔ X < n ∧ n ≤ X+H := by
  simp only [window, List.mem_range'_1]
  omega

structure WindowMoments (start B : Nat) (width scale level : Nat → Nat) : Prop where
  const_pos : 0 < B
  width_pos : ∀ X, start ≤ X → 0 < width X
  level_pos : ∀ X, start ≤ X → 0 < level X
  first : ∀ X, start ≤ X →
    2*level X*width X ≤ mass (reps (scale X)) (window X (width X))
  second : ∀ X, start ≤ X →
    energy (reps (scale X)) (window X (width X)) ≤ B*level X*level X*width X

theorem every_window {start B : Nat} {width scale level : Nat → Nat}
    (h : WindowMoments start B width scale level) {X : Nat} (hX : start ≤ X) :
    let targets := rich (reps (scale X)) (level X) (window X (width X))
    targets.Nodup ∧ width X ≤ B * targets.length ∧
      ∀ n ∈ targets, X < n ∧ n ≤ X+width X ∧ goldbach n ∧ level X ≤ (summands (scale X) n).length := by
  dsimp only
  have hlen : (window X (width X)).length = width X := by simp [window]
  refine ⟨List.Pairwise.filter _ (List.nodup_range' (step := 1) (by decide)), ?_, ?_⟩
  · simpa only [hlen] using positive_proportion (reps (scale X)) (window X (width X))
      h.const_pos (h.level_pos X hX) (by simpa only [hlen] using h.first X hX) (by simpa only [hlen] using h.second X hX)
  · intro n hn
    obtain ⟨hw, hr⟩ := List.mem_filter.mp hn
    have hd : level X ≤ reps (scale X) n := of_decide_eq_true hr
    have hg := represented (Nat.lt_of_lt_of_le (h.level_pos X hX) hd)
    exact ⟨(window_spec.mp hw).1, (window_spec.mp hw).2, hg, by simpa [reps, hg.1] using hd⟩

theorem consecutive_gap {start B : Nat} {width scale level : Nat → Nat}
    (h : WindowMoments start B width scale level) {g g' : Nat}
    (hg : start ≤ g) (_hpair : goldbach g ∧ goldbach g' ∧ g < g')
    (next : ∀ n, g < n → goldbach n → g' ≤ n) : g' - g ≤ width g := by
  obtain ⟨_, hc, hall⟩ := every_window h hg
  have hpos := h.width_pos g hg
  have hne : rich (reps (scale g)) (level g) (window g (width g)) ≠ [] := by
    intro he
    simp [he] at hc
    omega
  obtain ⟨n, hn⟩ := List.exists_mem_of_ne_nil _ hne
  obtain ⟨hl, hr, hgold, _⟩ := hall n hn
  have := next n hl hgold
  omega

end Sub143PublishedShortGoldbach1Plus1
