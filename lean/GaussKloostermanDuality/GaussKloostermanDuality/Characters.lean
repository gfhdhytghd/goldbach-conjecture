import GaussKloostermanDuality.RamanujanSums
import GaussKloostermanDuality.Fourier

namespace TrackQ
open Lean.Grind
attribute [local instance] Semiring.natCast Ring.intCast

structure DirichletChar (q : Nat) (R : Type) [CommRing R] where
  val : Int → R
  periodic : ∀ {x y}, Cong q x y → val x = val y
  one : val 1 = 1
  mul : ∀ a b, val (a*b) = val a * val b
  off : ∀ {a}, ¬ UnitAt q a → val a = 0

variable {R : Type} [CommRing R] {q : Nat}

namespace DirichletChar

@[ext] theorem ext {X Y : DirichletChar q R} (h : ∀ a, X.val a = Y.val a) : X = Y := by
  cases X; cases Y; congr; exact funext h

def principal (q : Nat) : DirichletChar q R where
  val a := if UnitAt q a then 1 else 0
  periodic h := by simp only [unitAt_congr h]
  one := by simp [UnitAt]
  mul a b := by simp only [unitAt_mul]; split <;> split <;> split <;> grind
  off h := ite_eq_right h

def product (X Y : DirichletChar q R) : DirichletChar q R where
  val a := X.val a * Y.val a
  one := by rw [X.one,Y.one,Semiring.one_mul]
  periodic h := by rw [X.periodic h,Y.periodic h]
  mul a b := by rw [X.mul,Y.mul]; grind
  off h := by rw [X.off h,Semiring.zero_mul]

def induce (X : DirichletChar q R) (Q : Nat) (hd : q ∣ Q) : DirichletChar Q R where
  val a := if UnitAt Q a then X.val a else 0
  periodic h := by simp only [unitAt_congr h,X.periodic (h.reduce hd)]
  one := by simp [UnitAt,X.one]
  mul a b := by simp only [unitAt_mul,X.mul]; split <;> split <;> split <;> grind
  off h := ite_eq_right h

def tensor {m n} (X : DirichletChar m R) (Y : DirichletChar n R) : DirichletChar (m*n) R where
  val a := X.val a * Y.val a
  periodic h := by rw [X.periodic (h.reduce (Nat.dvd_mul_right ..)),Y.periodic (h.reduce (Nat.dvd_mul_left ..))]
  one := by rw [X.one,Y.one,Semiring.one_mul]
  mul a b := by rw [X.mul,Y.mul]; grind
  off h := by
    rename_i a
    by_cases hx : UnitAt m a
    · rw [Y.off (fun hy => h (unitAt_product.mpr ⟨hx,hy⟩)), Semiring.mul_zero]
    · rw [X.off hx,Semiring.zero_mul]

theorem value_inverse (X : DirichletChar q R) {a} (ha : UnitAt q a) :
    X.val a * X.val (inverse q a) = 1 := by
  rw [← X.mul,X.periodic (inverse_spec ha),X.one]

noncomputable def bar (X : DirichletChar q R) : DirichletChar q R where
  val a := if UnitAt q a then X.val (inverse q a) else 0
  periodic := by
    intro a b h
    by_cases ha : UnitAt q a
    · simp only [ha,(unitAt_congr h).mp ha,ite_true]
      apply X.periodic
      apply inverse_unique ((unitAt_congr h).mp ha)
      exact (Cong.mul (q := q) h.symm (show Cong q (inverse q a) (inverse q a) from rfl)).trans (inverse_spec ha)
    · have hb := mt (unitAt_congr h).mpr ha
      simp [ha,hb]
  one := by
    have h : UnitAt q 1 := by simp [UnitAt]
    simp only [h,ite_true]
    exact (X.periodic (inverse_unique h (b := 1) (by simp [Cong])).symm).trans X.one
  mul a b := by
    simp only [unitAt_mul]
    by_cases ha : UnitAt q a <;> by_cases hb : UnitAt q b <;> simp [ha,hb,Semiring.mul_zero,Semiring.zero_mul]
    rw [← X.mul]
    apply X.periodic
    apply Eq.symm
    apply inverse_unique (unitAt_mul.mpr ⟨ha,hb⟩)
    have h := (inverse_spec ha).mul (inverse_spec hb)
    simp only [Int.one_mul] at h
    have hh : a*b*(inverse q a*inverse q b) = a*inverse q a*(b*inverse q b) := by grind
    rwa [hh]
  off h := ite_eq_right h

theorem value_bar (X : DirichletChar q R) {a} (ha : UnitAt q a) :
    X.val a * X.bar.val a = 1 := by simpa only [bar,ha,ite_true] using X.value_inverse ha

theorem bar_induce (X : DirichletChar q R) {Q} (hd : q ∣ Q) :
    (X.induce Q hd).bar = X.bar.induce Q hd := by
  apply ext
  intro a
  by_cases h : UnitAt Q a
  · have hi : UnitAt Q (inverse Q a) := (unitAt_mul.mp ((unitAt_congr (inverse_spec h)).mpr (by simp [UnitAt]))).2
    have hh := (inverse_spec h).reduce hd
    have ha := unitAt_of_inverse hh
    simp only [induce,bar,h,hi,ha,ite_true]
    exact X.periodic (inverse_unique ha hh)
  · simp [induce,bar,h]

theorem induce_tensor {m n} (X : DirichletChar m R) :
    X.induce (m*n) (Nat.dvd_mul_right ..) = X.tensor (principal n) := by
  apply ext
  intro a
  by_cases hm : UnitAt m a <;> by_cases hn : UnitAt n a <;>
    simp [induce,tensor,principal,unitAt_product,Semiring.mul_one,Semiring.mul_zero,X.off, *]

end DirichletChar

/-- The coefficient vanishes off the units by the Dirichlet character law. -/
def gauss (E : AdditivePhase q R) (X : DirichletChar q R) (k : Int) := fourier E X.val k
def tau (E : AdditivePhase q R) (X : DirichletChar q R) := gauss E X 1

theorem gauss_unit_sum (E : AdditivePhase q R) (X : DirichletChar q R) (k : Int) :
    gauss E X k = sum q (fun a => if a.Coprime q then X.val a * E.e (a*k) else 0) := by
  apply sum_congr
  intro a _
  by_cases ha : UnitAt q a
  · exact (ite_eq_left ha).symm
  · rw [X.off ha,Semiring.zero_mul]; simp

theorem gauss_principal (E : AdditivePhase q R) (k : Int) :
    gauss E (.principal q) k = ramanujan E k := by
  apply sum_congr
  intro a _
  change (if a.Coprime q then 1 else 0) * _ = _
  split <;> grind

theorem tau_principal (E : AdditivePhase q R) : tau E (.principal q) = muR q :=
  (gauss_principal E 1).trans (ramanujan_one E)

end TrackQ
