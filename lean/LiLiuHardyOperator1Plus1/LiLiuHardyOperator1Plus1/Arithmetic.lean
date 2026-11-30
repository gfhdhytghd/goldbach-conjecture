import Std

/-- The ordinary divisor definition. Init/Std does not provide Nat.Prime. -/
def Nat.Prime (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ d, d ∣ p → d = 1 ∨ d = p

namespace LiLiu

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

theorem prime_dividing_target {p q N : Nat} (pp : Nat.Prime p) (pq : Nat.Prime q)
    (hs : p+q=N) (hd : p ∣ N) : p=q ∧ N=2*p := by
  subst N
  have dv : p ∣ q := (Nat.dvd_add_right (Nat.dvd_refl p)).mp hd
  rcases pq.2 p dv with h | h
  · have := pp.1; omega
  · omega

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

/-- A same-residue pair on the central support is on the exact diagonal. -/
theorem central_difference {n m N : Nat} (hN : 0<N) (hn : 3*n≤2*N)
    (hm : 3*m≤2*N) : n%N=m%N ↔ n=m := by
  rw [Nat.mod_eq_of_lt (by omega : n<N), Nat.mod_eq_of_lt (by omega : m<N)]

theorem central_sum {n m N : Nat} (hN : 0<N) (h1 : N≤3*n) (_h2 : N≤3*m)
    (h3 : 3*n≤2*N) (h4 : 3*m≤2*N) : N ∣ n+m ↔ n+m=N := by
  constructor
  · rintro ⟨k,h⟩
    cases k with
    | zero => simp at h; omega
    | succ k =>
      cases k with
      | zero => simpa using h
      | succ k => simp only [Nat.mul_succ] at h; omega
  · rintro h; rw [h]; exact Nat.dvd_refl N

/-- Neither translation orientation nor a positive sum period enters the open triangle. -/
theorem open_triangle {x y n m N k : Nat} (h : x+y<N) (a : n≤x) (b : m≤y) (hk : 1≤k) :
    m≠n+k*N ∧ n≠m+k*N ∧ n+m≠k*N := by
  have : N≤k*N := by simpa using Nat.mul_le_mul_right N hk
  omega

/-- A nonzero off-diagonal entry survives a zero compression. -/
theorem compression_not_annihilation (b : Int) (h : b≠0) :
    (0:Int)*1+b*0=0 ∧ (b*1+(0:Int)*0)≠0 := by simp [h]

def pairProjection (N n m : Nat) (c : R) : R :=
  (if n%N=m%N then c else 0) - (if N ∣ n+m then c else 0)

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem central_projection {N n m : Nat} (hN : 0<N) (hn : N≤3*n) (hm : N≤3*m)
    (hn' : 3*n≤2*N) (hm' : 3*m≤2*N) (c : R) :
    pairProjection N n m c = (if n=m then c else 0) - (if n+m=N then c else 0) := by
  simp only [pairProjection,central_difference hN hn' hm',central_sum hN hn hm hn' hm']

theorem diagonal_cancellation (xs : List Nat) (diagonal residual : Nat → R) :
    (xs.map (fun n => diagonal n + residual n)).sum - (xs.map diagonal).sum =
      (xs.map residual).sum := by
  induction xs with
  | nil => simp [List.sum_nil, AddCommGroup.sub_self]
  | cons a xs ih => simp only [List.map_cons,List.sum_cons]; grind

theorem quadratic_bridge {P D K G cS : R} (proj : P=D-G) (model : K= -cS) :
    G=cS-(P-D-K) := by grind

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

theorem boundary_prime_pair :
    Nat.Prime 19 ∧ Nat.Prime 32749 ∧ 19+32749=32768 ∧ Nat.Coprime 19 32768 ∧
    Nat.Coprime 32749 32768 :=
  ⟨prime_of_trial (by decide +kernel),prime_of_trial (by decide +kernel),by decide +kernel⟩

theorem modulus_factorization : 33646=2*16823 ∧ Nat.Prime 16823 :=
  ⟨rfl,prime_of_trial (by decide +kernel)⟩

end LiLiu
