prelude
import ModularGroupAndUndisplacedMoment1Plus1.Input.Foundation.SmoothDelta

namespace Dispersion
open Std Lean.Grind TrackQ TrackQ.Dirichlet
attribute [local instance] Semiring.natCast Ring.intCast

variable {R : Type} [Field R] [LE R]

def shiftSize (a b N : Nat) := (a+b-N)+(N-(a+b))

/-- Physical geometric side. The two occurrences of w and the full sampled delta
kernel stay inside the modulus sum. Use f = Lambda, Type I or Type II. -/
def physical (D : DeltaProfile R) (l : PrimeLog R) (w f : Nat → R) (N q : Nat) : R :=
  sum (N+1) fun a => sum (N+1) fun b =>
    (f a * vonMangoldt l.L b * w a * w b) * deltaAt D N q (shiftSize a b N)

theorem delta_representation [IsCharP R 0] (D : DeltaProfile R) (l : PrimeLog R) (w : Nat → R)
    (N : Nat) (hn : normal D N ≠ 0) :
    sum (N+1) (physical D l w (vonMangoldt l.L) N) = representation l w N := by
  unfold physical representation
  rw [sum_swap]
  apply sum_congr
  intro a ha
  rw [sum_swap]
  apply Eq.trans _ ((sum_pick (by omega : N-a < N+1) (fun b => term l w a b)))
  apply sum_congr
  intro b hb
  rw [sum_scale, smooth_delta D (by dsimp [shiftSize]; omega) hn]
  have he : shiftSize a b N = 0 ↔ b = N-a := by dsimp [shiftSize]; omega
  simp only [he]
  unfold term
  split <;> grind

def typeII (l : PrimeLog R) (U V : Nat) : Nat → R :=
  conv (high U muR) (conv (high V (vonMangoldt l.L)) (fun _ => 1))

def typeI (l : PrimeLog R) (U V : Nat) (n : Nat) : R :=
  low V (vonMangoldt l.L) n + conv (low U muR) l.L n -
    conv (conv (low U muR) (low V (vonMangoldt l.L))) (fun _ => 1) n

theorem split_lambda (l : PrimeLog R) (U V n : Nat) :
    vonMangoldt l.L n = typeI l U V n + typeII l U V n := by
  cases n with
  | zero =>
    simp [typeI,typeII,conv,divisorSum,sum,vonMangoldt,low]; grind
  | succ n => exact vaughan_identity l.toAdditiveLog U V (n+1) (by omega)

theorem physical_vaughan (D : DeltaProfile R) (l : PrimeLog R) (w : Nat → R) (U V N q : Nat) :
    physical D l w (vonMangoldt l.L) N q =
    physical D l w (typeI l U V) N q + physical D l w (typeII l U V) N q := by
  unfold physical
  rw [← sum_add]
  apply sum_congr
  intro a _
  rw [← sum_add]
  apply sum_congr
  intro b _
  have h := split_lambda l U V a
  grind

/-- Tag zero is the small-modulus range. Tags 1 through B are the critical blocks.
Indices where the smooth kernel vanishes can be assigned to the small range. -/
def block (N : Nat) (tag : Nat → Nat) (j : Nat) (f : Nat → R) : R :=
  sum (N+1) fun q => if tag q = j then f q else 0

omit [LE R] in
theorem partition_moduli (B N : Nat) (tag : Nat → Nat) (ht : ∀ q ≤ N, tag q ≤ B) (f : Nat → R) :
    sum (N+1) f = block N tag 0 f + sum B (fun i => block N tag (i+1) f) := by
  have ht' : sum (B+1) (fun j => block N tag j f) = sum (N+1) f := by
    unfold block
    rw [sum_swap]
    apply sum_congr
    intro q hq
    have e := sum_single (B+1) (tag q) (f q)
    rw [ite_eq_left (by have := ht q (by omega); omega : tag q < B+1)] at e
    apply Eq.trans _ e
    apply sum_congr
    intro j _
    simp only [eq_comm (a := tag q) (b := j)]
  rw [← ht', Nat.add_comm B 1, sum_append]
  simp only [sum, AddCommMonoid.zero_add, Nat.add_comm 1]

omit [LE R] in
theorem block_congr (N : Nat) (tag : Nat → Nat) (j : Nat) {f g : Nat → R}
    (h : ∀ q ≤ N, f q = g q) : block N tag j f = block N tag j g := by
  apply sum_congr
  intro q hq
  rw [h q (by omega)]

omit [LE R] in
theorem block_add (N : Nat) (tag : Nat → Nat) (j : Nat) (f g : Nat → R) :
    block N tag j (fun q => f q + g q) = block N tag j f + block N tag j g := by
  unfold block
  rw [← sum_add]
  apply sum_congr
  intro q _
  split <;> grind

omit [LE R] in
theorem block_sub (N : Nat) (tag : Nat → Nat) (j : Nat) (f g : Nat → R) :
    block N tag j (fun q => f q - g q) = block N tag j f - block N tag j g := by
  unfold block
  rw [← sum_sub]
  apply sum_congr
  intro q _
  split <;> grind

/-- The complete physical Type II geometric sum minus its pole. This is the
finite arithmetic evaluation of S_J + E_J - P_J, with all moduli included. -/
def centeredII (D : DeltaProfile R) (l : PrimeLog R) (w pole : Nat → R)
    (U V N : Nat) (tag : Nat → Nat) (j : Nat) : R :=
  block N tag j (fun q => physical D l w (typeII l U V) N q - pole q)

theorem master_identity [IsCharP R 0] (D : DeltaProfile R) (l : PrimeLog R) (w pole : Nat → R)
    (U V B N : Nat) (tag : Nat → Nat) (ht : ∀ q ≤ N, tag q ≤ B) (hn : normal D N ≠ 0) :
    representation l w N =
      sum (N+1) pole +
      block N tag 0 (fun q => physical D l w (vonMangoldt l.L) N q - pole q) +
      sum B (fun i => block N tag (i+1) (physical D l w (typeI l U V) N)) +
      sum B (fun i => centeredII D l w pole U V N tag (i+1)) := by
  let f := physical D l w (vonMangoldt l.L) N
  let g := physical D l w (typeI l U V) N
  let t := physical D l w (typeII l U V) N
  have splitBlock (j : Nat) : block N tag j (fun q => f q - pole q) =
      block N tag j g + block N tag j (fun q => t q - pole q) := by
    rw [← block_add]
    apply block_congr
    intro q _
    have hh : f q = g q + t q := physical_vaughan ..
    grind
  have hh := partition_moduli B N tag ht (fun q => f q - pole q)
  rw [sum_sub] at hh
  have hc := sum_congr (n := B) (fun i _ => splitBlock (i+1))
  rw [sum_add] at hc
  rw [hc] at hh
  have he : sum (N+1) f = representation l w N := delta_representation D l w N hn
  change _ = _ + block N tag 0 (fun q => f q - pole q) + sum B (fun i => block N tag (i+1) g) +
    sum B (fun i => block N tag (i+1) (fun q => t q - pole q))
  grind

end Dispersion
