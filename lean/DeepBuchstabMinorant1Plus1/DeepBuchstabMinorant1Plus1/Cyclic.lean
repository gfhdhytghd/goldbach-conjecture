import DeepBuchstabMinorant1Plus1.Bessel
import DeepBuchstabMinorant1Plus1.Packet

namespace DeepBuchstabMinorant1Plus1.Cyclic
open Std Lean.Grind Bessel
attribute [local instance] Semiring.natCast

variable {K : Type} [Field K]

/-- A cyclic table lists the distinct roots of unity at its frequencies.
The two hypotheses below imply orthogonality by geometric summation. -/
structure Roots (k : Nat) (K : Type) [Field K] where
  phase : Nat → K
  unit : ∀ i, i < k → phase i ≠ 0
  period : ∀ i, i < k → (phase i)^k = 1
  distinct : ∀ i j, i < k → j < k → phase i = phase j → i = j

private theorem join_sum (xs ys : List Nat) (f : Nat → K) :
    total (xs++ys) f = total xs f + total ys f := by
  induction xs with
  | nil => simp [total_nil]; grind
  | cons i xs ih => simp only [List.cons_append,total_cons,ih]; grind

private theorem geometric (u : K) (n : Nat) :
    (u-1)*total (List.range n) (fun j => u^j) = u^n-1 := by
  induction n with
  | zero => simp [total,Semiring.pow_zero]; grind
  | succ n ih =>
    rw [List.range_succ,join_sum,total_cons,total_nil,Semiring.pow_succ]
    grind

private theorem ones (xs : List Nat) : total xs (fun _ => (1:K)) = (xs.length:K) := by
  induction xs with
  | nil => simp [total,Semiring.natCast_zero]
  | cons i xs ih =>
    simp only [total_cons, ih, List.length_cons,Semiring.natCast_succ]
    grind

theorem orthogonal {k : Nat} (roots : Roots k K) {i v : Nat} (hi : i < k) (hv : v < k) :
    total (List.range k) (fun j => (roots.phase i)^j * (roots.phase v)⁻¹^j) =
      if i=v then (k:K) else 0 := by
  have rewriteTerms := total_congr (s := List.range k)
      (f := fun j => (roots.phase i)^j*(roots.phase v)⁻¹^j)
      (g := fun j => (roots.phase i*(roots.phase v)⁻¹)^j)
      (fun j _ => (CommSemiring.mul_pow _ _ j).symm)
  rw [rewriteTerms]
  have cancel := Field.mul_inv_cancel (roots.unit v hv)
  by_cases eq : i=v
  · subst i
    simp [cancel,Semiring.one_pow,ones]
  · simp only [eq,↓reduceIte]
    have order : (roots.phase i*(roots.phase v)⁻¹)^k=1 := by
      rw [CommSemiring.mul_pow,← Field.inv_pow,roots.period i hi,roots.period v hv,Field.inv_one]
      grind
    have nontrivial : roots.phase i*(roots.phase v)⁻¹-1 ≠ 0 := by
      intro zero
      apply eq
      apply roots.distinct i v hi hv
      have factor := congrArg (fun x : K => x*roots.phase v) zero
      grind
    have h := geometric (roots.phase i*(roots.phase v)⁻¹) k
    rw [order] at h
    exact (Field.of_mul_eq_zero (show _ * _ = (0:K) by rw [h]; grind)).resolve_left nontrivial

abbrev Modes (K : Type) := List (Nat × K)

def wave (phase : Nat → K) (ms : Modes K) (j : Nat) : K :=
  (ms.map fun (i,a) => a*(phase i)^j).sum

private theorem wave_cons (phase : Nat → K) (ms : Modes K) (i j : Nat) (a : K) :
    wave phase ((i,a)::ms) j = a*(phase i)^j + wave phase ms j := by
  simp [wave]

def forward {k : Nat} (roots : Roots k K) (v : Nat) (f : Nat → K) : K :=
  total (List.range k) (fun j => f j*(roots.phase v)⁻¹^j)

private theorem forward_cons {k : Nat} (r : Roots k K) (ms : Modes K) (i v : Nat) (a : K)
    (hi : i < k) (hv : v < k) :
    forward r v (wave r.phase ((i,a)::ms)) =
      (if i=v then a*(k:K) else 0) + forward r v (wave r.phase ms) := by
  unfold forward
  have decompose : total (List.range k) (fun j =>
      wave r.phase ((i,a)::ms) j*(r.phase v)⁻¹^j) =
      total (List.range k) (fun j => a*((r.phase i)^j*(r.phase v)⁻¹^j) +
        wave r.phase ms j*(r.phase v)⁻¹^j) := by
    apply total_congr
    intro j _
    simp [wave]
    grind
  rw [decompose,total_add,total_mul,orthogonal r hi hv]
  by_cases h : i=v <;> simp [h] <;> grind

/-- Ordinary forward Fourier analysis of a spectrum with an arbitrary mask,
including repeated modes such as the two real-part terms at frequency zero. -/
theorem forward_filtered {k : Nat} (r : Roots k K) (ms : Modes K) (keep : Nat → Bool)
    (inside : ∀ m ∈ ms, m.1 < k) {v : Nat} (hv : v < k) :
    forward r v (wave r.phase (ms.filter fun m => keep m.1)) =
      if keep v then forward r v (wave r.phase ms) else 0 := by
  induction ms with
  | nil =>
    have z : forward r v (wave r.phase [])=0 := by
      simp only [forward,wave,List.map_nil,List.sum_nil,Semiring.zero_mul,total_zero]
    cases q : keep v <;> simp [z]
  | cons m ms ih =>
    rcases m with ⟨i,a⟩
    have hi := inside (i,a) (by simp)
    have ht := ih (fun m hm => inside m (by simp [hm]))
    by_cases ki : keep i = true
    · simp [ki]
      rw [forward_cons r _ i v a hi hv,ht,forward_cons r _ i v a hi hv]
      by_cases e : i=v
      · subst i; simp [ki]
      · cases keep v <;> simp [e] <;> grind
    · simp [ki]
      rw [ht,forward_cons r _ i v a hi hv]
      by_cases e : i=v
      · subst i; simp [ki]
      · cases keep v <;> simp [e] <;> grind

def reflected (k i : Nat) := if i=0 then 0 else k-i

def keepBit (xs : List Bool) (k : Nat) := (xs[min k (2*xs.length-k)]?).getD false

private theorem keep_pair (xs : List Bool) {i : Nat} (hi : i < xs.length) :
    keepBit xs i = (xs[i]?).getD false ∧
    keepBit xs (reflected (2*xs.length) i) = (xs[i]?).getD false := by
  unfold keepBit reflected
  have lower : i ≤ 2*xs.length-i := by omega
  simp only [Nat.min_eq_left lower]
  by_cases h : i=0
  · subst i; simp
  · simp only [h,↓reduceIte]
    rw [show 2*xs.length-(2*xs.length-i)=i by omega,Nat.min_eq_right lower]
    simp

/-- The real-part polynomial has a pair of modes at i and -i. The factor
2 removes denominators and the zero-mode atom supplies the constant. -/
def atoms (d : Nat) : Modes K :=
  let xs := (Packet.words (2*d)).1
  (0,4*(2:K)^d) :: (List.range xs.length).flatMap fun i =>
    let a : K := if (xs[i]?).getD false then 1 else -1
    [(i,a),(reflected (2*xs.length) i,a)]

private theorem atoms_inside (d : Nat) : ∀ m ∈ atoms (K := K) d,
    m.1 < 2*((Packet.words (2*d)).1.length) := by
  intro m hm
  let xs := (Packet.words (2*d)).1
  change m ∈ (0,4*(2:K)^d)::(List.range xs.length).flatMap _ at hm
  have len : 0 < xs.length := by
    change 0 < (Packet.words (2*d)).1.length
    rw [(Packet.word_lengths _).1]
    exact Nat.pow_pos (by decide)
  rcases List.mem_cons.mp hm with eq | group
  · subst m; change 0 < 2*xs.length; omega
  · obtain ⟨i,hi,contains⟩ := List.mem_flatMap.mp group
    have small := List.mem_range.mp hi
    simp only [List.mem_cons,List.not_mem_nil,or_false] at contains
    rcases contains with eq | eq <;> subst m
    · change i < 2*xs.length; omega
    · change reflected (2*xs.length) i < 2*xs.length
      unfold reflected; split <;> omega

theorem packet_transform (d : Nat) (r : Roots (2*(Packet.words (2*d)).1.length) K)
    {v : Nat} (hv : v < 2*(Packet.words (2*d)).1.length) :
    let keep := keepBit (Packet.words (2*d)).1
    forward r v (wave r.phase ((atoms d).filter fun m => keep m.1)) =
      if keep v then forward r v (wave r.phase (atoms d)) else 0 :=
  forward_filtered _ _ _ (atoms_inside d) hv


private theorem read_word (xs : List Bool) :
    (List.range xs.length).map (fun i => (xs[i]?).getD false) = xs := by
  apply List.ext_getElem
  · simp
  · intro i h₁ h₂
    simp [List.getElem?_eq_getElem h₂]

private theorem count_word (xs : List Bool) :
    (xs.map fun b => if b then (2:K) else 0).sum = 2*(Packet.positiveCount xs:K) := by
  induction xs with
  | nil => simp [Packet.positiveCount,Semiring.natCast_zero]; grind
  | cons b xs ih =>
    cases b <;> simp [Packet.positiveCount,Semiring.natCast_succ] at * <;> grind

private theorem first_positive (d : Nat) : ((Packet.words d).1[0]?).getD false = true := by
  induction d with
  | zero => decide
  | succ d ih =>
    have pos : 0 < (Packet.words d).1.length := by
      rw [(Packet.word_lengths _).1]
      exact Nat.pow_pos (by decide)
    simpa only [Packet.words,List.getElem?_append_left pos] using ih

private def atomPair (xs : List Bool) (i : Nat) : Modes K :=
  let a : K := if (xs[i]?).getD false then 1 else -1
  [(i,a),(reflected (2*xs.length) i,a)]

private theorem wave_append (phase : Nat → K) (a b : Modes K) (j : Nat) :
    wave phase (a++b) j = wave phase a j+wave phase b j := by
  induction a with
  | nil => simp [wave]; grind
  | cons m ms ih =>
    simp only [List.cons_append,wave,List.map_cons,List.sum_cons] at *
    grind

private theorem peak_pairs (xs : List Bool) (phase : Nat → K) (is : List Nat)
    (mem : ∀ i ∈ is, i < xs.length) :
    wave phase ((is.flatMap (atomPair xs)).filter fun m => keepBit xs m.1) 0 =
      (is.map (fun i => if (xs[i]?).getD false then (2:K) else 0)).sum := by
  induction is with
  | nil => simp [wave]
  | cons i is ih =>
    have ⟨kp,kn⟩ := keep_pair xs (mem i (by simp))
    have tail := ih (fun t ht => mem t (by simp [ht]))
    rw [List.flatMap_cons,List.filter_append,wave_append,tail]
    cases bit : (xs[i]?).getD false <;>
      simp [atomPair,wave,kp,kn,bit,Semiring.pow_zero] <;> grind

/-- The Fourier projection of the explicit signed spectrum has value
4D plus twice the positive count (in the normalization with denominator 2D). -/
theorem packet_peak (d : Nat) (phase : Nat → K) :
    let xs := (Packet.words (2*d)).1
    wave phase ((atoms d).filter fun m => keepBit xs m.1) 0 =
      4*(2:K)^d + 2*(Packet.positiveCount xs:K) := by
  let xs := (Packet.words (2*d)).1
  have len : 0 < xs.length := by
    change 0 < (Packet.words (2*d)).1.length
    rw [(Packet.word_lengths _).1]
    exact Nat.pow_pos (by decide)
  have head : keepBit xs 0 = true := (keep_pair xs len).1.trans (first_positive (2*d))
  change wave phase (((0,4*(2:K)^d)::(List.range xs.length).flatMap (atomPair xs)).filter
    (fun m => keepBit xs m.1)) 0 = 4*(2:K)^d + 2*(Packet.positiveCount xs:K)
  simp only [List.filter_cons,head,↓reduceIte,wave_cons,Semiring.pow_zero,Semiring.mul_one]
  rw [peak_pairs xs phase _ (fun _ hi => List.mem_range.mp hi)]
  have take := congrArg (fun ys : List Bool => (ys.map (fun b => if b then (2:K) else 0)).sum)
    (read_word xs)
  simp only [List.map_map,Function.comp_def] at take
  rw [take,count_word]

/-- Replicating a short-cycle signal on blocks lifts its frequency mask to
the larger cycle. The small transform is evaluated at the powered root. -/
theorem block_mask (k b : Nat) (f g : Nat → K) (w : K) (keep : Bool)
    (small : total (List.range k) (fun j => g j*(w^b)^j) =
      if keep then total (List.range k) (fun j => f j*(w^b)^j) else 0) :
    total (List.range k) (fun j => total (List.range b) (fun t => g j*w^(j*b+t))) =
      if keep then total (List.range k) (fun j => total (List.range b) (fun t => f j*w^(j*b+t))) else 0 := by
  unfold total at *
  rw [Packet.block_dft,Packet.block_dft,small]
  cases keep <;> simp <;> grind

def projected (d : Nat) (phase : Nat → K) : Nat → K :=
  wave phase ((atoms d).filter fun m => keepBit (Packet.words (2*d)).1 m.1)

/-- Numerator after convolving the projected block-constant signal with a
constant short input. All normalizations are stated in packet_energy. -/
def packetRow (d h n : Nat) (phase : Nat → K) (ε : K) : K :=
  total (List.range h) fun u => ε*projected d phase ((n-u)/(2*h))

private theorem constant_total (xs : List Nat) (v : K) :
    total xs (fun _ => v) = (xs.length:K)*v := by
  induction xs with
  | nil => simp [Semiring.natCast_zero]; grind
  | cons i xs ih => simp only [total_cons,ih,List.length_cons,Semiring.natCast_succ]; grind

/-- Clearing the normalization 2D gives an identity for the actual
frequency-filtered signal. For h target rows it equals
(2D)^2 times the energy in the normalized physical inputs. -/
theorem packet_energy (d h : Nat) (phase : Nat → K) (ε : K) :
    total (List.range' h h) (fun n => (packetRow d h n phase ε)^2) =
      (2:K)^(2*d)*ε^2*(h:K)^3*((2:K)^d+5)^2 := by
  let D := (2:K)^d
  let p := Packet.positiveCount (Packet.words (2*d)).1
  have count := congrArg (fun u : Nat => (u:K)) (Packet.packet_count d)
  change ((2*p:Nat):K) = ((((2^d:Nat)*(2^d:Nat)+2^d):Nat):K) at count
  simp only [Semiring.natCast_mul,Semiring.natCast_add,Semiring.natCast_pow] at count
  have peak := packet_peak d phase
  change projected d phase 0 = 4*D+2*(p:K) at peak
  have rows : ∀ n ∈ List.range' h h, packetRow d h n phase ε = (h:K)*ε*(4*D+2*(p:K)) := by
    intro n hn
    have hn' := List.mem_range'_1.mp hn
    have idx (u : Nat) : (n-u)/(2*h)=0 := Nat.div_eq_of_lt (by omega)
    simp only [packetRow,idx,peak,constant_total,List.length_range]
    grind
  rw [total_congr (fun n hn => congrArg (fun y : K => y^2) (rows n hn)),
      constant_total,List.length_range',show 2*d=d+d by omega,Semiring.pow_add]
  dsimp only [D]
  grind

end DeepBuchstabMinorant1Plus1.Cyclic
