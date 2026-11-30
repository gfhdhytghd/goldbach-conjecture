import UnconditionalSub916Centered1Plus1.Finite

namespace Sub916
open Std Lean.Grind
attribute [local instance] Semiring.natCast

variable {K : Type} [Field K]

/-- Sparse physical convolution. Both inputs and the output are indexed by ordinary integers
in the application. A Fourier grid larger than the largest sum has no wraparound. -/
def convolve (xs ys : List Nat) (a b : Nat → K) (n : Nat) : K :=
  sumOn xs fun i => sumOn ys fun j => if i+j=n then a i*b j else 0

theorem test_convolution (xs ys ns : List Nat) (a b f : Nat → K) (nd : ns.Nodup)
    (covers : ∀ i ∈ xs, ∀ j ∈ ys, i+j ∈ ns) :
    sumOn ns (fun n => convolve xs ys a b n*f n) =
      sumOn xs (fun i => sumOn ys (fun j => a i*b j*f (i+j))) := by
  have expand (n : Nat) : convolve xs ys a b n * f n =
      sumOn xs (fun i => sumOn ys (fun j => if i+j=n then a i*b j*f n else 0)) := by
    unfold convolve
    rw [CommSemiring.mul_comm, ← smul]
    apply scongr; intro i _
    rw [← smul]
    apply scongr; intro j _
    by_cases eq : i+j=n <;> simp [eq] <;> grind
  simp only [expand]
  rw [sswap]
  apply scongr; intro i hi
  rw [sswap]
  apply scongr; intro j hj
  exact (spoint ns nd (i+j) (fun n => a i*b j*f n)).trans (ite_eq_left (covers i hi j hj))

def component (xs : List Nat) (a f : Nat → K) := sumOn xs (fun i => a i * f i)
def spectrum (xs : List Nat) (a c s : Nat → K) := (component xs a c)^2+(component xs a s)^2

theorem component_conv (xs ys ns : List Nat) (a b c s : Nat → K) (nd : ns.Nodup)
    (covers : ∀ i ∈ xs, ∀ j ∈ ys, i+j ∈ ns)
    (ca : ∀ i ∈ xs, ∀ j ∈ ys, c (i+j)=c i*c j-s i*s j)
    (sa : ∀ i ∈ xs, ∀ j ∈ ys, s (i+j)=s i*c j+c i*s j) :
    spectrum ns (convolve xs ys a b) c s = spectrum xs a c s*spectrum ys b c s := by
  have sep (u v : Nat → K) :
      sumOn xs (fun i => sumOn ys (fun j => (a i*u i)*(b j*v j))) =
        component xs a u*component ys b v := by
    simp only [smul]
    unfold component
    rw [CommSemiring.mul_comm, ← smul]
    apply scongr; intros; grind
  have minus (f g : Nat → K) (ws : List Nat) :
      sumOn ws (fun i => f i-g i) = sumOn ws f-sumOn ws g := by
    induction ws <;> simp [*] <;> grind
  have re : component ns (convolve xs ys a b) c =
      component xs a c * component ys b c - component xs a s * component ys b s := by
    unfold component at ⊢; rw [test_convolution xs ys ns a b c nd covers]
    change _ = component xs a c * component ys b c - component xs a s * component ys b s
    rw [← sep, ← sep, ← minus]
    apply scongr; intro i hi; rw [← minus]; apply scongr; intro j hj
    rw [ca i hi j hj]; grind
  have im : component ns (convolve xs ys a b) s =
      component xs a s * component ys b c + component xs a c * component ys b s := by
    unfold component at ⊢; rw [test_convolution xs ys ns a b s nd covers]
    change _ = component xs a s * component ys b c + component xs a c * component ys b s
    rw [← sep, ← sep, ← sadd]
    apply scongr; intro i hi; rw [← sadd]; apply scongr; intro j hj
    rw [sa i hi j hj]; grind
  unfold spectrum; rw [re, im]; grind

/-- Real and imaginary parts of a finite character table. Orthogonality is a condition
on the phases only. It is independent of the sequences and of the convolution. -/
def orthogonal (rows sites : List Nat) (v : Nat → K) (c s : Nat → Nat → K) :=
  ∀ i ∈ sites, ∀ j ∈ sites,
    sumOn rows (fun r => v r*(c r i*c r j+s r i*s r j)) = if i=j then 1 else 0

theorem parseval (rows sites : List Nat) (nd : sites.Nodup) (v a : Nat → K)
    (c s : Nat → Nat → K) (orth : orthogonal rows sites v c s) :
    sumOn rows (fun r => v r*spectrum sites a (c r) (s r)) = sumOn sites (fun i => (a i)^2) := by
  have square (r : Nat) (u : Nat → Nat → K) : (component sites a (u r))^2 =
      sumOn sites (fun i => sumOn sites (fun j => (a i*u r i)*(a j*u r j))) := by
    simp only [smul]
    rw [Semiring.pow_succ, Semiring.pow_succ, Semiring.pow_zero, Semiring.one_mul]
    unfold component
    rw [← smul]; apply scongr; intros; grind
  have expansion (r : Nat) :
      v r*spectrum sites a (c r) (s r) =
      sumOn sites (fun i => sumOn sites (fun j => a i*a j*(v r*(c r i*c r j+s r i*s r j)))) := by
    unfold spectrum; rw [square, square, ← sadd, ← smul]
    apply scongr; intro i _; rw [← sadd, ← smul]; apply scongr; intros; grind
  simp only [expansion]
  rw [sswap]
  apply scongr; intro i hi; rw [sswap]
  calc
    _ = sumOn sites (fun j => if i=j then (a j)^2 else 0) := by
      apply scongr; intro j hj; rw [smul, orth i hi j hj]
      by_cases h : i=j <;> simp [h] <;> grind
    _ = _ := (spoint sites nd i _).trans (ite_eq_left hi)

variable [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]

theorem convolution_energy (rows xs ys ns : List Nat) (xd : xs.Nodup) (nd : ns.Nodup)
    (covers : ∀ i ∈ xs, ∀ j ∈ ys, i+j ∈ ns) (v a e : Nat → K) (c s : Nat → Nat → K)
    (hv : ∀ r ∈ rows, 0 ≤ v r) (ox : orthogonal rows xs v c s) (on : orthogonal rows ns v c s)
    (ca : ∀ r ∈ rows, ∀ i ∈ xs, ∀ j ∈ ys, c r (i+j)=c r i*c r j-s r i*s r j)
    (sa : ∀ r ∈ rows, ∀ i ∈ xs, ∀ j ∈ ys, s r (i+j)=s r i*c r j+c r i*s r j)
    (B : K) (sup : ∀ r ∈ rows, spectrum ys e (c r) (s r) ≤ B^2) :
    sumOn ns (fun n => (convolve xs ys a e n)^2) ≤ B^2*sumOn xs (fun i => (a i)^2) := by
  rw [← parseval rows ns nd v _ c s on, ← parseval rows xs xd v _ c s ox, ← smul]
  apply sle; intro r hr
  rw [component_conv xs ys ns a e _ _ nd covers (ca r hr) (sa r hr)]
  have pos : 0 ≤ spectrum xs a (c r) (s r) := by
    unfold spectrum
    have := OrderedRing.sq_nonneg (a := component xs a (c r))
    have := OrderedRing.sq_nonneg (a := component xs a (s r)); grind
  have := OrderedRing.mul_le_mul_of_nonneg_left (sup r hr) (OrderedRing.mul_nonneg (hv r hr) pos)
  grind

end Sub916
