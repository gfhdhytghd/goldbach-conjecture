import KuznetsovKloosterman1Plus1.Foundation.CyclotomicTrace

/-! Integral cyclic group ring modulo the annihilator of the primitive trace.
An element is stored as its trace against every translate. Equality is pointwise. -/
namespace TrackQ.Cyclotomic
open Lean.Grind

inductive Operator where
  | translate (a : Int)
  | scale (c : Int) (p : Operator)
  | add (p s : Operator)
  | compose (p s : Operator)

def Operator.act : Operator → (Int → Int) → Int → Int
  | .translate a, f, i => f (i+a)
  | .scale c p, f, i => c*p.act f i
  | .add p s, f, i => p.act f i + s.act f i
  | .compose p s, f, i => p.act (s.act f) i

private theorem act_translate (p : Operator) (a : Int) (f : Int → Int) :
    p.act (fun i => f (i+a)) = fun i => p.act f (i+a) := by
  induction p generalizing f with
  | translate b => funext i; simp [Operator.act,Int.add_right_comm]
  | scale c p ih => simp [Operator.act,ih]
  | add p s ih ih' => simp [Operator.act,ih,ih']
  | compose p s ih ih' => simp only [Operator.act]; rw [ih',ih]

private theorem act_scale (p : Operator) (c : Int) (f : Int → Int) :
    p.act (fun i => c*f i) = fun i => c*p.act f i := by
  induction p generalizing f with
  | translate => rfl
  | scale z p ih => funext i; simp [Operator.act,ih,Int.mul_left_comm]
  | add p s ih ih' => funext i; simp [Operator.act,ih,ih',Int.mul_add]
  | compose p s ih ih' => simp only [Operator.act]; rw [ih',ih]

private theorem act_add (p : Operator) (f g : Int → Int) :
    p.act (fun i => f i + g i) = fun i => p.act f i + p.act g i := by
  induction p generalizing f g with
  | translate => rfl
  | scale c p ih => funext i; simp [Operator.act,ih,Int.mul_add]
  | add p s ih ih' => funext i; simp only [Operator.act,ih,ih']; omega
  | compose p s ih ih' => simp only [Operator.act]; rw [ih',ih]

private theorem act_comm (p s : Operator) (f : Int → Int) : p.act (s.act f) = s.act (p.act f) := by
  induction p generalizing f with
  | translate a => exact (act_translate s a f).symm
  | scale c p ih => simp only [Operator.act]; rw [act_scale, ← ih]
  | add p r ih ih' => simp only [Operator.act]; rw [act_add, ← ih, ← ih']
  | compose p r ih ih' => simp only [Operator.act]; rw [ih',ih]

def Integers (q : Nat) := {v : Int → Int // ∃ p : Operator, p.act (ramInt q) = v}

noncomputable section
variable {q : Nat}
private def repr (x : Integers q) := x.property.choose
private theorem repr_eq (x : Integers q) : (repr x).act (ramInt q) = x.val := x.property.choose_spec

private def mkOp (p : Operator) : Integers q := ⟨p.act (ramInt q),p,rfl⟩
private def plus (x y : Integers q) : Integers q :=
  ⟨fun i => x.val i + y.val i, .add (repr x) (repr y), by simp [Operator.act,repr_eq]⟩
private def scalar (c : Int) (x : Integers q) : Integers q :=
  ⟨fun i => c*x.val i, .scale c (repr x), by simp [Operator.act,repr_eq]⟩
private def times (x y : Integers q) : Integers q :=
  ⟨(repr x).act y.val, .compose (repr x) (repr y), by simp [Operator.act,repr_eq]⟩
private def integer (c : Int) : Integers q := mkOp (.scale c (.translate 0))
private def pow (x : Integers q) : Nat → Integers q
  | 0 => integer 1
  | n+1 => times (pow x n) x

private theorem times_eq {x : Integers q} (y : Integers q) {p : Operator} (h : p.act (ramInt q) = x.val) :
    (times x y).val = p.act y.val := by
  change (repr x).act y.val = _
  rw [← repr_eq y, act_comm, repr_eq x, ← h, ← act_comm]

private theorem times_comm (x y : Integers q) : times x y = times y x := by
  apply Subtype.ext
  change (repr x).act y.val = (repr y).act x.val
  rw [← repr_eq y,act_comm,repr_eq x]

private theorem times_assoc (x y z : Integers q) : times (times x y) z = times x (times y z) := by
  apply Subtype.ext
  rw [times_eq z (p := .compose (repr x) (repr y)) (by simp [Operator.act,repr_eq,times])]
  rfl

private theorem times_scalar (c : Int) (x : Integers q) : times (integer c) x = scalar c x := by
  apply Subtype.ext
  rw [times_eq x (p := .scale c (.translate 0)) rfl]
  funext i; simp [Operator.act,scalar]

private theorem scalar_one (x : Integers q) : times (integer 1) x = x := by
  rw [times_scalar]; apply Subtype.ext; funext i; simp [scalar]

private theorem scalar_zero (x : Integers q) : times (integer 0) x = integer 0 := by
  rw [times_scalar]; apply Subtype.ext; funext i; simp [scalar,integer,mkOp,Operator.act]

private theorem distribute (x y z : Integers q) : times x (plus y z) = plus (times x y) (times x z) :=
  Subtype.ext (act_add (repr x) y.val z.val)

instance : CommRing (Integers q) where
  add := plus
  neg := scalar (-1)
  sub x y := plus x (scalar (-1) y)
  mul := times
  natCast := ⟨fun n => integer n⟩
  intCast := ⟨integer⟩
  ofNat := fun n => ⟨integer n⟩
  npow := ⟨pow⟩
  nsmul := ⟨fun n x => times (integer n) x⟩
  zsmul := ⟨fun z x => times (integer z) x⟩
  mul_comm := times_comm
  mul_assoc := times_assoc
  mul_one x := (times_comm x _).trans (scalar_one x)
  one_mul := scalar_one
  zero_mul := scalar_zero
  mul_zero x := (times_comm x _).trans (scalar_zero x)
  left_distrib := distribute
  right_distrib x y z := by
    change times (plus x y) z = plus (times x z) (times y z)
    rw [times_comm (plus x y),distribute,times_comm z x,times_comm z y]
  add_zero x := by
    change plus x (integer 0) = x
    apply Subtype.ext; funext i; simp [plus,integer,mkOp,Operator.act]
  add_comm x y := Subtype.ext (funext fun i => Int.add_comm (x.val i) (y.val i))
  add_assoc x y z := Subtype.ext (funext fun i => Int.add_assoc (x.val i) (y.val i) (z.val i))
  neg_add_cancel x := by
    change plus (scalar (-1) x) x = integer 0
    apply Subtype.ext; funext i; simp [plus,scalar,integer,mkOp,Operator.act]; omega
  sub_eq_add_neg _ _ := rfl
  ofNat_succ n := by
    change integer _ = plus (integer _) (integer _)
    apply Subtype.ext; funext i; simp [plus,integer,mkOp,Operator.act,Int.add_mul]
  intCast_neg z := by
    change integer (-z) = scalar (-1) (integer z)
    apply Subtype.ext; funext i; simp [scalar,integer,mkOp,Operator.act]; grind
  neg_zsmul z x := by
    change times (integer (-z)) x = scalar (-1) (times (integer z) x)
    rw [times_scalar,times_scalar]; apply Subtype.ext; funext i; simp [scalar]; grind
  pow_zero _ := rfl
  pow_succ _ _ := rfl

private theorem sum_at (n) (f : Nat → Integers q) (i : Int) :
    (sum n f).val i = sum n (fun j => (f j).val i) := by
  induction n with
  | zero => change 0 * _ = 0; simp
  | succ n ih => exact congrArg (· + (f n).val i) ih

def phase (q : Nat) (hq : 0 < q) : AdditivePhase q (Integers q) where
  positive := hq
  e a := mkOp (.translate a)
  periodic h := Subtype.ext (funext fun i => ramInt_periodic hq ((show Cong q i i from rfl).add h))
  zero := by
    change mkOp (.translate 0) = integer 1
    apply Subtype.ext; funext i; simp [integer,mkOp,Operator.act]
  add a b := by
    apply Subtype.ext
    change _ = (times (mkOp (.translate a)) (mkOp (.translate b))).val
    rw [times_eq (mkOp (.translate b)) (p := .translate a) rfl]
    funext i; simp [mkOp,Operator.act,Int.add_assoc]
  orthogonal b d h k := by
    apply Subtype.ext
    funext i
    rw [sum_at]
    change sum d (fun j => ramInt q (i+b*(j : Int)*k)) = _
    rw [trace_subgroup hq h]
    split
    · change _ = (integer (q := q) d).val i
      simp [integer,mkOp,Operator.act]
    · change _ = (integer (q := q) 0).val i
      simp [integer,mkOp,Operator.act]

attribute [local instance] Ring.intCast Semiring.natCast

theorem integer_trace (q : Nat) (z i : Int) :
    (z : Integers q).val i = z * ramInt q i := by
  change z * ramInt q (i+0) = _
  rw [Int.add_zero]

/-- The scalar embedding into the concrete trace ring has characteristic zero. -/
theorem integer_injective {q : Nat} (hq : 0 < q) {x y : Int}
    (h : (x : Integers q) = (y : Integers q)) : x = y := by
  have he := congrArg (fun z : Integers q => z.val 0) h
  change x*ramInt q (0+0) = y*ramInt q (0+0) at he
  rw [Int.add_zero, ← phi_eq_ramInt hq] at he
  exact Int.eq_of_mul_eq_mul_right (by have := phi_pos hq; omega) he

theorem nontrivial {q : Nat} (hq : 0 < q) : (0 : Integers q) ≠ 1 :=
  fun he => by have := integer_injective hq (x := 0) (y := 1) he; omega

/-- The concrete phase has exact order q. -/
theorem faithful {q : Nat} (hq : 0 < q) {k : Int} :
    (phase q hq).e k = 1 ↔ (q : Int) ∣ k := by
  let E := phase q hq
  constructor
  · intro he
    change E.e k = 1 at he
    have h (j : Nat) : E.e ((j : Int)*k) = 1 := by
      induction j with
      | zero => simpa only [Int.natCast_zero,Int.zero_mul] using E.zero
      | succ j ih => rw [Int.natCast_succ,Int.add_mul,Int.one_mul,E.add,ih,he,Semiring.one_mul]
    by_cases hk : (q : Int) ∣ k
    · exact hk
    · have ho := E.full k
      simp only [h, sum_const, Semiring.mul_one, ite_eq_right hk] at ho
      have := integer_injective hq (x := q) (y := 0) ho
      omega
  · intro h
    exact (E.periodic (cong_iff.mpr (by simpa using h) : Cong q k 0)).trans E.zero

theorem exists_faithful_phase (q : Nat) (hq : 0 < q) :
    ∃ E : AdditivePhase q (Integers q), (0 : Integers q) ≠ 1 ∧
      ∀ k : Int, E.e k = 1 ↔ (q : Int) ∣ k :=
  ⟨phase q hq,nontrivial hq,fun _ => faithful hq⟩

end
end TrackQ.Cyclotomic
