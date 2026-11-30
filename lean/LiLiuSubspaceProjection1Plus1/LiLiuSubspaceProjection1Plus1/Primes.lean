import Std

/-- The ordinary divisor definition. Init/Std does not provide Nat.Prime. -/
def Nat.Prime (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ d, d ∣ p → d = 1 ∨ d = p

namespace Window

def PrimePower (n : Nat) := ∃ p j, Nat.Prime p ∧ 1 ≤ j ∧ n = p^j

def properCandidates (N : Nat) : List Nat :=
  (List.range (N.sqrt+1)).flatMap fun p => (List.range (N.log2+1)).map (p^·)

theorem properCandidates_length (N : Nat) :
    (properCandidates N).length = (N.sqrt+1)*(N.log2+1) := by
  have aux (l : List Nat) : (l.map (fun _ => N.log2+1)).sum = l.length*(N.log2+1) := by
    induction l with
    | nil => simp
    | cons a l ih => simp [ih, Nat.succ_mul, Nat.add_comm]
  simp [properCandidates, List.length_flatMap, aux]

theorem power_or_prime {n N : Nat} (hn : n ≤ N) (h : PrimePower n) :
    Nat.Prime n ∨ n ∈ properCandidates N := by
  obtain ⟨p,j,hp,hj,rfl⟩ := h
  by_cases h1 : j = 1
  · simpa [h1] using Or.inl (b := p ∈ properCandidates N) hp
  · right
    have p2 := hp.1
    have hpows := Nat.pow_le_pow_right (n := p) (by omega) (show 2 ≤ j by omega)
    have hs : p*p ≤ N := Nat.le_trans (by simpa [Nat.pow_succ] using hpows) hn
    have pos : N ≠ 0 := by have := Nat.pow_pos (by omega : 0 < p) (n := j); omega
    have jp := (Nat.le_log2 pos).2 (Nat.le_trans (Nat.pow_le_pow_left p2 j) hn)
    have sp := Nat.lt_succ_sqrt N
    change N < (N.sqrt+1)*(N.sqrt+1) at sp
    have ps : p ≤ N.sqrt := by
      apply Classical.byContradiction
      intro hbad
      have u : N.sqrt+1 ≤ p := by omega
      have := Nat.mul_le_mul u u
      omega
    simp only [properCandidates,List.mem_flatMap,List.mem_map,List.mem_range]
    exact ⟨p, by omega, j, by omega, rfl⟩

def Centered (N H p : Nat) := ((2*(p:Int) - (N:Int)).natAbs ≤ 2*H)

open Std Lean.Grind
attribute [local instance] Semiring.natCast

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

private theorem mass_bound (xs : List Nat) (m : Nat → R) (B : R)
    (h : ∀ i ∈ xs, m i ≤ B) : (xs.map m).sum ≤ (xs.length:R)*B := by
  induction xs with
  | nil => simp [Semiring.natCast_zero, Semiring.zero_mul, List.sum_nil]
  | cons a xs ih =>
    have h1 := h a (by simp)
    have h2 := ih (fun i hi => h i (by simp [hi]))
    simp only [List.length_cons,List.map_cons,List.sum_cons,Semiring.natCast_succ]
    grind

/-- Apply to the distinct first coordinates of all positive ordered-pair terms.
The support includes both powers and the actual coprimality filter of G(N). -/
theorem extract_centered_primes (N H : Nat) (xs : List Nat) (m : Nat → R) (B : R)
    (distinct : xs.Nodup) (hB : 0 ≤ B) (point : ∀ p ∈ xs, m p ≤ B)
    (support : ∀ p ∈ xs, p ≤ N ∧ Centered N H p ∧ Nat.Coprime p N ∧
        Nat.Coprime (N-p) N ∧ PrimePower p ∧ PrimePower (N-p))
    (large : ((2*((N.sqrt+1)*(N.log2+1)) : Nat):R)*B < (xs.map m).sum) :
    ∃ p q, Nat.Prime p ∧ Nat.Prime q ∧ p+q=N ∧ Centered N H p ∧
      Nat.Coprime p N ∧ Nat.Coprime q N := by
  apply Classical.byContradiction
  intro empty
  let bad := properCandidates N
  have incl : xs ⊆ bad ++ bad.map (N-·) := by
    intro p hp
    obtain ⟨hle,win,cp,cq,pp,pq⟩ := support p hp
    rcases power_or_prime hle pp with pp | bp
    · rcases power_or_prime (Nat.sub_le N p) pq with pq | bq
      · exact (empty ⟨p,N-p,pp,pq,by omega,win,cp,cq⟩).elim
      · exact List.mem_append_right _ (List.mem_map.mpr ⟨N-p,bq,by omega⟩)
    · exact List.mem_append_left _ bp
  have card := distinct.length_le_of_subset incl
  simp only [List.length_append,List.length_map,bad,properCandidates_length] at card
  have nle : xs.length ≤ 2*((N.sqrt+1)*(N.log2+1)) := by omega
  have cost := OrderedRing.mul_le_mul_of_nonneg_right
    (OrderedRing.natCast_le_natCast_of_le (R := R) _ _ nle) hB
  have := mass_bound xs m B point
  grind

def trialPrime (n : Nat) : Bool :=
  decide (2≤n) && ((List.range (n.sqrt+1)).all fun d => d<2 || n%d != 0)

theorem prime_of_trial {p : Nat} (h : trialPrime p=true) : Nat.Prime p := by
  have h2 : 2≤p := by simpa [trialPrime] using (Bool.and_eq_true_iff.mp h).1
  have all := List.all_eq_true.mp (Bool.and_eq_true_iff.mp h).2
  have big {d : Nat} (h2d : 2≤d) (dv : d ∣ p) : p.sqrt<d := by
    by_cases small : d≤p.sqrt
    · have bad := all d (List.mem_range.mpr (by omega))
      simp [show ¬d<2 by omega,Nat.mod_eq_zero_of_dvd dv] at bad
    · omega
  refine ⟨h2,?_⟩
  rintro d ⟨k,eq⟩
  by_cases h1 : d=1
  · exact .inl h1
  by_cases h1k : k=1
  · right; simpa [h1k] using eq.symm
  have dp : 2≤d := by cases d <;> simp_all <;> omega
  have kp : 2≤k := by cases k <;> simp_all <;> omega
  have dl := big dp ⟨k,eq⟩
  have kl := big kp ⟨d,eq.trans (Nat.mul_comm d k)⟩
  have bound := Nat.mul_le_mul (show p.sqrt.succ≤d by omega) (show p.sqrt.succ≤k by omega)
  have := Nat.lt_succ_sqrt p
  omega

end Window
