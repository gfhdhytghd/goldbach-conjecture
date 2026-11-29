import CharacterQuotientExceptional1Plus1.Residues

namespace CharacterQuotientExceptional1Plus1
open Lean.Grind
attribute [local instance] Semiring.natCast

variable {F : Type} [Field F] {q : Nat}

/-- Scalar data shared by complex conjugation and other unitary realizations. -/
structure Conjugation (F : Type) [Field F] where
  adj : F → F
  zero : adj 0 = 0
  one : adj 1 = 1
  add : ∀ x y, adj (x+y) = adj x + adj y
  mul : ∀ x y, adj (x*y) = adj x * adj y
  twice : ∀ x, adj (adj x) = x

/-- The primitive exponential on Z/qZ, specified by its kernel.
No summation or orthogonality property is part of these data. -/
structure Phase (q : Nat) (J : Conjugation F) where
  positive : 0 < q
  e : Int → F
  add : ∀ a b, e (a+b) = e a * e b
  kernel : ∀ k, e k = 1 ↔ (q : Int) ∣ k
  adj : ∀ k, J.adj (e k) = e (-k)

private theorem geometric (J : Conjugation F) (E : Phase q J) (k : Int) (n : Nat) :
    (E.e k - 1) * sum n (fun j => E.e ((j : Int)*k)) = E.e ((n : Int)*k) - 1 := by
  induction n with
  | zero =>
    have h := (E.kernel 0).mpr (Int.dvd_zero _)
    simp [sum,h,Semiring.mul_zero]; grind only
  | succ n ih =>
    simp only [sum,Int.natCast_succ,Int.add_mul,Int.one_mul,E.add]
    grind only

theorem phase_orthogonal (J : Conjugation F) (E : Phase q J) (k : Int) :
    sum q (fun n => E.e ((n : Int)*k)) = if (q : Int) ∣ k then (q : F) else 0 := by
  by_cases h : (q : Int) ∣ k
  · have eqn (n : Nat) : E.e ((n : Int)*k) = 1 := (E.kernel _).mpr (Int.dvd_trans h (Int.dvd_mul_left n k))
    simp only [eqn,sum_const,Semiring.mul_one,ite_eq_left h]
  · have g := geometric J E k q
    have endpt := (E.kernel _).mpr (Int.dvd_mul_right (q : Int) k)
    have ne : E.e k - 1 ≠ 0 := by
      have := mt (E.kernel k).mp h
      grind only
    have inv := Field.mul_inv_cancel ne
    rw [endpt] at g
    rw [ite_eq_right h]
    have := congrArg (fun x : F => x * (E.e k - 1)⁻¹) g
    grind only

/-- Periodic pullback of a unitary character of the units of Z/qZ, zero on nonunits. -/
structure Character (q : Nat) (J : Conjugation F) where
  val : Int → F
  periodic : ∀ {a b}, Cong q a b → val a = val b
  one : val 1 = 1
  mul : ∀ a b, val (a*b) = val a * val b
  off : ∀ {a}, ¬ UnitAt q a → val a = 0
  unitary : ∀ {a}, UnitAt q a → val a * J.adj (val a) = 1

namespace Character
variable {J : Conjugation F}

@[ext] theorem ext {X Y : Character q J} (h : ∀ a, X.val a = Y.val a) : X = Y := by
  cases X; cases Y; congr; exact funext h

def principal (q : Nat) (J : Conjugation F) : Character q J where
  val a := if UnitAt q a then 1 else 0
  periodic h := by simp only [unitAt_congr h]
  one := by simp [UnitAt]
  mul a b := by simp only [unitAt_mul]; split <;> split <;> split <;> grind
  off h := ite_eq_right h
  unitary h := by simp [h,J.one,Semiring.mul_one]

def product (X Y : Character q J) : Character q J where
  val a := X.val a * Y.val a
  periodic h := by rw [X.periodic h,Y.periodic h]
  one := by rw [X.one,Y.one,Semiring.one_mul]
  mul a b := by rw [X.mul,Y.mul]; grind only
  off h := by rw [X.off h,Semiring.zero_mul]
  unitary h := by rw [J.mul]; have := X.unitary h; have := Y.unitary h; grind only

def bar (X : Character q J) : Character q J where
  val a := J.adj (X.val a)
  periodic h := congrArg J.adj (X.periodic h)
  one := by rw [X.one,J.one]
  mul a b := by rw [X.mul,J.mul]
  off h := by rw [X.off h,J.zero]
  unitary h := by rw [J.twice,CommSemiring.mul_comm,X.unitary h]

theorem product_eq_principal_iff (X Y : Character q J) :
    X.product Y = principal q J ↔ Y = X.bar := by
  constructor
  · intro h
    apply ext
    intro a
    have m := congrArg (fun Z : Character q J => Z.val a) h
    by_cases u : UnitAt q a
    · change X.val a * Y.val a = (if UnitAt q a then 1 else 0) at m
      rw [ite_eq_left u] at m
      have xx := X.unitary u
      change Y.val a = J.adj (X.val a)
      calc
        _ = (X.val a * J.adj (X.val a)) * Y.val a := by rw [xx,Semiring.one_mul]
        _ = (X.val a * Y.val a) * J.adj (X.val a) := by grind only
        _ = _ := by rw [m,Semiring.one_mul]
    · rw [Y.off u,X.bar.off u]
  · rintro rfl
    apply ext
    intro a
    change X.val a * J.adj (X.val a) = if UnitAt q a then 1 else 0
    by_cases u : UnitAt q a
    · simpa [u] using X.unitary u
    · rw [X.off u,Semiring.zero_mul,ite_eq_right u]

end Character

variable {J : Conjugation F}

def gauss (E : Phase q J) (X : Character q J) (k : Int) : F :=
  sum q (fun a => X.val a * E.e ((a : Int)*k))

def totient (q : Nat) := sum (R := Nat) q (fun a => if a.Coprime q then 1 else 0)

private theorem adj_sum (f : Nat → F) (n : Nat) :
    J.adj (sum n f) = sum n (fun i => J.adj (f i)) := by
  induction n <;> simp [sum,J.zero,J.add, *]

private theorem gram_kernel (E : Phase q J) (X Y : Character q J) (a b : Nat) :
    sum q (fun n => (X.val a * E.e ((a : Int)*(-n : Int))) *
      J.adj (Y.val b * E.e ((b : Int)*(-n : Int)))) =
    if Cong q b a then (q : F)*(X.val a * J.adj (Y.val b)) else 0 := by
  calc
    _ = sum q (fun n => (X.val a * J.adj (Y.val b)) * E.e ((n : Int)*(b-a : Int))) := by
      apply sum_congr
      intro n _
      rw [J.mul,E.adj]
      have e : E.e ((n : Int)*(b-a : Int)) =
          E.e ((a : Int)*(-n : Int)) * E.e (-((b : Int)*(-n : Int))) := by
        rw [← E.add]; congr 1; grind only
      rw [e]; grind only
    _ = _ := by simp only [sum_scale,phase_orthogonal,cong_iff]; split <;> grind only

theorem gauss_parseval (E : Phase q J) (X Y : Character q J) :
    sum q (fun n => gauss E X (-(n : Int)) * J.adj (gauss E Y (-(n : Int)))) =
      (q : F) * sum q (fun a => X.val a * J.adj (Y.val a)) := by
  calc
    _ = sum q (fun n => sum q (fun a => sum q (fun b =>
          (X.val a * E.e ((a : Int)*(-n : Int))) * J.adj (Y.val b * E.e ((b : Int)*(-n : Int)))))) := by
      apply sum_congr
      intro n _
      simp only [gauss,adj_sum,sum_scale,sum_scale_right]
    _ = sum q (fun a => sum q (fun b => sum q (fun n =>
          (X.val a * E.e ((a : Int)*(-n : Int))) * J.adj (Y.val b * E.e ((b : Int)*(-n : Int)))))) := by
      rw [sum_swap]; apply sum_congr; intro a _; apply sum_swap
    _ = _ := by
      rw [← sum_scale]
      apply sum_congr
      intro a ha
      simp only [gram_kernel]
      calc
        _ = sum q (fun b => if b = a then (q : F) * (X.val a * J.adj (Y.val b)) else 0) :=
          sum_congr fun b hb => by simp only [cong_small hb ha]
        _ = _ := sum_pick ha _

private theorem character_mass (hq : 0 < q) (X Y : Character q J) :
    ∀ [Decidable (X = Y)], sum q (fun a => X.val a * J.adj (Y.val a)) =
        if X = Y then (totient q : F) else 0 := by
  intro _
  by_cases h : X = Y
  · subst Y
    rw [ite_eq_left rfl]
    let m := fun a : Nat => if a.Coprime q then 1 else 0
    have hm (n : Nat) : ((sum n m : Nat) : F) = sum n (fun a => if a.Coprime q then 1 else 0) := by
      induction n with
      | zero => simp [sum,Semiring.natCast_zero]
      | succ n ih =>
        rw [sum,sum,Semiring.natCast_add,ih]; congr 1
        dsimp [m]; split <;> simp [Semiring.natCast_one,Semiring.natCast_zero]
    rw [show (totient q : F) = _ from hm q]
    apply sum_congr
    intro a _
    by_cases u : UnitAt q a
    · exact (X.unitary u).trans (ite_eq_left u).symm
    · rw [X.off u,Semiring.zero_mul,ite_eq_right (show ¬ a.Coprime q from u)]
  · rw [ite_eq_right h]
    obtain ⟨u,hu⟩ : ∃ u, X.val u ≠ Y.val u := by
      exact Classical.byContradiction (fun no => h (Character.ext (fun u =>
        Classical.byContradiction (fun ne => no ⟨u,ne⟩))))
    have unit : UnitAt q u := Classical.byContradiction fun nu => hu ((X.off nu).trans (Y.off nu).symm)
    let Z := X.product Y.bar
    have ne : Z.val u - 1 ≠ 0 := by
      intro e
      have one : X.val u * J.adj (Y.val u) = 1 := by change X.val u * J.adj (Y.val u) - 1 = 0 at e; grind only
      have yy := Y.unitary unit
      apply hu
      calc
        _ = X.val u * (Y.val u * J.adj (Y.val u)) := by rw [yy,Semiring.mul_one]
        _ = (X.val u * J.adj (Y.val u)) * Y.val u := by grind only
        _ = _ := by rw [one,Semiring.one_mul]
    have shift := sum_unit_permutation hq unit Z.val Z.periodic
    simp only [Z.mul,sum_scale] at shift
    have cancel : (Z.val u - 1) * sum q (fun a => Z.val a) = 0 := by grind only
    have inv := Field.mul_inv_cancel ne
    have mul := congrArg (fun z : F => z * (Z.val u - 1)⁻¹) cancel
    change sum q (fun a => Z.val a) = 0
    grind only

/-- Z/qZ represented by 0,...,q-1. -/
abbrev ZMod (q : Nat) := Fin q

private theorem fin_sum (f : Nat → F) (q : Nat) :
    ((List.finRange q).map (fun n => f n.val)).sum = sum q f := by
  letI : Std.Associative (α := F) (· + ·) := ⟨Semiring.add_assoc⟩
  letI : Std.LawfulLeftIdentity (α := F) (· + ·) 0 := { left_id := fun x => by grind }
  induction q with
  | zero => simp [sum]
  | succ q ih =>
    rw [List.finRange_succ_last,List.map_append,List.sum_append,List.map_map]
    change ((List.finRange q).map (fun n => f n.val)).sum + (f q + 0) = _
    rw [ih,Semiring.add_zero]; rfl

/-- Complete-period Hermitian Gram matrix. This includes imprimitive characters. -/
theorem gauss_orthogonality (E : Phase q J) (X Y : Character q J) [Decidable (X = Y)] :
    ((List.finRange q).map (fun n : ZMod q =>
      gauss E X (-(n.val : Int)) * J.adj (gauss E Y (-(n.val : Int))))).sum =
       if X = Y then (q : F)*(totient q : F) else 0 := by
  rw [fin_sum (fun n => gauss E X (-(n : Int)) * J.adj (gauss E Y (-(n : Int)))) q,gauss_parseval,character_mass E.positive]
  split <;> grind only

/-- Two possibly different moduli and an arbitrary window. The inner factor
is its finite Fourier coefficient at the difference of two frequencies. -/
theorem weighted_gauss_cross {r : Nat} (E : Phase q J) (E' : Phase r J)
    (X : Character q J) (Y : Character r J) (w : Nat → F) (length : Nat) :
    sum length (fun n => w n * gauss E X (-(n : Int)) * J.adj (gauss E' Y (-(n : Int)))) =
      sum q (fun a => sum r (fun b => (X.val a * J.adj (Y.val b)) *
        sum length (fun n => w n * E.e ((a : Int)*(-n : Int)) * E'.e (-((b : Int)*(-n : Int)))))) := by
  calc
    _ = sum length (fun n => sum q (fun a => sum r (fun b =>
      (X.val a * J.adj (Y.val b)) * (w n * E.e ((a : Int)*(-n : Int)) *
        E'.e (-((b : Int)*(-n : Int))))))) := by
      apply sum_congr
      intro n _
      simp only [gauss,adj_sum,J.mul,E'.adj]
      calc
        _ = sum q (fun a => sum r (fun b =>
            (w n * (X.val a * E.e ((a : Int)*(-n : Int)))) *
              (J.adj (Y.val b) * E'.e (-((b : Int)*(-n : Int)))))) := by
          simp only [sum_scale,sum_scale_right]
        _ = _ := by
          apply sum_congr; intro a _
          apply sum_congr; intro b _
          grind only
    _ = _ := by
      rw [sum_swap]
      apply sum_congr; intro a _
      rw [sum_swap]
      apply sum_congr; intro b _
      rw [sum_scale]

/-- Exact energy of finitely many major-arc kernels. The scalar profile v may
depend on the summation integer separately in every slot. -/
theorem weighted_major_energy (slots length : Nat) (m : Nat → Nat)
    (ph : ∀ j, Phase (m j) J) (chi : ∀ j, Character (m j) J)
    (v : Nat → Nat → F) (w : Nat → F) :
    sum length (fun n => let z := sum slots (fun j => v j n * gauss (ph j) (chi j) (-(n : Int)))
      w n * z * J.adj z) =
    sum slots (fun j => sum slots (fun k =>
      sum (m j) (fun a => sum (m k) (fun b => ((chi j).val a * J.adj ((chi k).val b)) *
        sum length (fun n => (w n * v j n * J.adj (v k n)) *
          (ph j).e ((a : Int)*(-n : Int)) * (ph k).e (-((b : Int)*(-n : Int)))))))) := by
  let g := fun j (n : Nat) => gauss (ph j) (chi j) (-(n : Int))
  calc
    _ = sum length (fun n => sum slots (fun j => sum slots (fun k =>
        (w n * v j n * J.adj (v k n)) * g j n * J.adj (g k n)))) := by
      apply sum_congr
      intro n _
      change w n * sum slots (fun j => v j n * g j n) *
        J.adj (sum slots (fun j => v j n * g j n)) = _
      rw [adj_sum]
      simp only [J.mul]
      calc
        _ = sum slots (fun j => sum slots (fun k =>
          (w n * (v j n * g j n)) * (J.adj (v k n) * J.adj (g k n)))) := by
          simp only [sum_scale,sum_scale_right]
        _ = _ := by
          apply sum_congr; intro j _
          apply sum_congr; intro k _
          grind only
    _ = _ := by
      rw [sum_swap]
      apply sum_congr; intro j _
      rw [sum_swap]
      apply sum_congr; intro k _
      exact weighted_gauss_cross (ph j) (ph k) (chi j) (chi k)
        (fun n => w n * v j n * J.adj (v k n)) length

end CharacterQuotientExceptional1Plus1
