import MixedTermFordGRH.NaturalLog

/-! The rational Cauchy completion gives a concrete carrier for the real-valued
certificates. Its order, field laws and least-upper-bound property are proved
here, so the concrete certificate has no typeclass premises. -/
namespace MixedTermFordGRH.Completion
open Std Lean.Grind

private theorem abs_le {x e : Rat} : x.abs ≤ e ↔ -e ≤ x ∧ x ≤ e := by
  by_cases h : 0 ≤ x
  · rw [Rat.abs_of_nonneg h]; grind
  · rw [Rat.abs_of_nonpos (by grind)]; grind

private theorem abs_add (a b : Rat) : (a+b).abs ≤ a.abs+b.abs := by
  have := (abs_le (x := a)).mp Rat.le_refl
  have := (abs_le (x := b)).mp Rat.le_refl
  apply abs_le.mpr; grind

private theorem abs_mul (a b : Rat) : (a*b).abs = a.abs*b.abs := by
  by_cases ha : 0 ≤ a <;> by_cases hb : 0 ≤ b
  · rw [Rat.abs_of_nonneg (Rat.mul_nonneg ha hb),Rat.abs_of_nonneg ha,Rat.abs_of_nonneg hb]
  · have h := Rat.mul_nonneg ha (show 0 ≤ -b by grind)
    rw [Rat.abs_of_nonpos (show a*b ≤ 0 by grind),Rat.abs_of_nonneg ha,Rat.abs_of_nonpos (by grind)]; grind
  · have h := Rat.mul_nonneg (show 0 ≤ -a by grind) hb
    rw [Rat.abs_of_nonpos (show a*b ≤ 0 by grind),Rat.abs_of_nonpos (by grind),Rat.abs_of_nonneg hb]; grind
  · have h := Rat.mul_nonneg (show 0 ≤ -a by grind) (show 0 ≤ -b by grind)
    rw [Rat.abs_of_nonneg (show 0 ≤ a*b by grind),Rat.abs_of_nonpos (by grind),Rat.abs_of_nonpos (by grind)]; grind

abbrev Seq := Nat → Rat
def Near (f g : Seq) := ∀ e : Rat, 0 < e → ∃ M : Nat, ∀ i, M ≤ i → ∀ j, M ≤ j →
  (f i-g j).abs ≤ e
def Below (f g : Seq) := ∃ e : Rat, 0 < e ∧ ∃ M : Nat, ∀ i, M ≤ i → f i+e ≤ g i

structure Regular where
  atN : Seq
  regular : Near atN atN

private theorem near_sym {f g : Seq} (h : Near f g) : Near g f := by
  intro e ep
  obtain ⟨M,hm⟩ := h _ ep
  exact ⟨M,fun i hi j hj => Rat.abs_sub_comm (x := g i) (y := f j) ▸ hm j hj i hi⟩

private theorem near_trans {f g k : Seq} (h : Near f g) (t : Near g k) : Near f k := by
  intro e ep
  obtain ⟨M,hm⟩ := h (e/2) (by grind)
  obtain ⟨N,hn⟩ := t (e/2) (by grind)
  refine ⟨max M N,fun i hi j hj => abs_le.mpr ?_⟩
  have := abs_le.mp (hm i (by omega) i (by omega))
  have := abs_le.mp (hn i (by omega) j (by omega))
  grind

private theorem near_const (r : Rat) : Near (fun _ => r) (fun _ => r) :=
  fun e ep => ⟨0,fun _ _ _ _ => abs_le.mpr (by grind)⟩

private theorem near_add {f g a b : Seq} (h : Near f g) (k : Near a b) :
    Near (fun i => f i+a i) (fun i => g i+b i) := by
  intro e ep
  obtain ⟨M,hm⟩ := h (e/2) (by grind)
  obtain ⟨N,hn⟩ := k (e/2) (by grind)
  refine ⟨max M N,fun i hi j hj => abs_le.mpr ?_⟩
  have := abs_le.mp (hm i (by omega) j (by omega))
  have := abs_le.mp (hn i (by omega) j (by omega))
  grind

private theorem near_neg {f g : Seq} (h : Near f g) :
    Near (fun i => -f i) (fun i => -g i) := by
  intro e ep
  obtain ⟨M,hm⟩ := h e ep
  exact ⟨M,fun i hi j hj => abs_le.mpr (by have := abs_le.mp (hm i hi j hj); grind)⟩

private theorem bounded {f g : Seq} (h : Near f g) :
    ∃ B : Rat, 0 < B ∧ ∃ M : Nat, ∀ i, M ≤ i → (f i).abs ≤ B := by
  obtain ⟨M,hm⟩ := h 1 (by decide)
  have nn := Rat.abs_nonneg (x := g M)
  refine ⟨(g M).abs+1,by grind,M,fun i hi => abs_le.mpr ?_⟩
  have := abs_le.mp (hm i hi M (by omega))
  have := (abs_le (x := g M)).mp Rat.le_refl
  grind

private theorem near_mul {f g a b : Seq} (h : Near f g) (k : Near a b) :
    Near (fun i => f i*a i) (fun i => g i*b i) := by
  intro e ep
  obtain ⟨B,bp,M,hm⟩ := bounded h
  obtain ⟨C,cp,N,hn⟩ := bounded (near_sym k)
  let d := e/(B+C)
  have dp : 0 < d := Log.div_positive ep (by grind)
  have ed : d*(B+C)=e := Log.div_times (by grind)
  obtain ⟨J,hj⟩ := h d dp
  obtain ⟨K,hk⟩ := k d dp
  refine ⟨max (max M N) (max J K),fun i hi j h' => ?_⟩
  have u := Rat.mul_le_mul_of_nonneg_left (hk i (by omega) j (by omega)) (Rat.abs_nonneg (x := f i))
  have v := Rat.mul_le_mul_of_nonneg_right (hm i (by omega)) (Rat.le_of_lt dp)
  have w := Rat.mul_le_mul_of_nonneg_right (hj i (by omega) j (by omega)) (Rat.abs_nonneg (x := b j))
  have t := Rat.mul_le_mul_of_nonneg_left (hn j (by omega)) (Rat.le_of_lt dp)
  have form : f i*a i-g j*b j = f i*(a i-b j)+(f i-g j)*b j := by grind only
  rw [form]
  have le := abs_add (f i*(a i-b j)) ((f i-g j)*b j)
  rw [abs_mul,abs_mul] at le
  grind only

private def constant (r : Rat) : Regular := ⟨fun _ => r,near_const r⟩
private def plus (x y : Regular) : Regular := ⟨_,near_add x.regular y.regular⟩
private def times (x y : Regular) : Regular := ⟨_,near_mul x.regular y.regular⟩
private def minus (x : Regular) : Regular := ⟨_,near_neg x.regular⟩

private theorem below_congr {f g a b : Seq} (h : Near f g) (k : Near a b) :
    Below f a → Below g b := by
  rintro ⟨e,ep,M,hm⟩
  obtain ⟨J,hj⟩ := h (e/3) (by grind)
  obtain ⟨K,hk⟩ := k (e/3) (by grind)
  refine ⟨e/3,by grind,max M (max J K),fun i hi => ?_⟩
  have := abs_le.mp (hj i (by omega) i (by omega))
  have := abs_le.mp (hk i (by omega) i (by omega))
  have := hm i (by omega)
  grind

private theorem compare_reg (f g : Regular) :
    Below f.atN g.atN ∨ Near f.atN g.atN ∨ Below g.atN f.atN := by
  by_cases h : Near f.atN g.atN
  · exact Or.inr (Or.inl h)
  have bad : ∃ e : Rat, 0 < e ∧ ∀ M : Nat, ∃ i, M ≤ i ∧ ∃ j, M ≤ j ∧ e < (f.atN i-g.atN j).abs := by
    apply Classical.byContradiction; intro no
    apply h; intro e ep
    apply Classical.byContradiction; intro na
    apply no; refine ⟨e,ep,fun M => ?_⟩
    apply Classical.byContradiction; intro n
    exact na ⟨M,fun i hi j hj => by
      apply Classical.byContradiction; intro f'
      exact n ⟨i,hi,j,hj,by grind⟩⟩
  obtain ⟨e,ep,he⟩ := bad
  obtain ⟨I,hi⟩ := f.regular (e/4) (by grind)
  obtain ⟨J,hj⟩ := g.regular (e/4) (by grind)
  obtain ⟨i,pi,j,pj,gt⟩ := he (max I J)
  have dis : ¬(-e ≤ f.atN i-g.atN j ∧ f.atN i-g.atN j ≤ e) :=
    fun v => Std.not_le_of_gt gt (abs_le.mpr v)
  by_cases less : f.atN i+e < g.atN j
  · left; refine ⟨e/2,by grind,max I J,fun n hn => ?_⟩
    have := abs_le.mp (hi n (by omega) i (by omega))
    have := abs_le.mp (hj n (by omega) j (by omega))
    grind
  · right; right; refine ⟨e/2,by grind,max I J,fun n hn => ?_⟩
    have := abs_le.mp (hi n (by omega) i (by omega))
    have := abs_le.mp (hj n (by omega) j (by omega))
    grind

instance regSetoid : Setoid Regular where
  r a b := Near a.atN b.atN
  iseqv := ⟨Regular.regular,near_sym,near_trans⟩

def Real := Quotient regSetoid
private def mk (x : Regular) : Real := Quotient.mk _ x
def rational (r : Rat) : Real := mk (constant r)

private theorem coords {x y : Regular} (e : ∀ i, x.atN i = y.atN i) : mk x = mk y := by
  have ep : x.atN = y.atN := funext e
  apply Quotient.sound
  change Near x.atN y.atN
  rw [ep]; exact y.regular

instance : Add Real := ⟨fun x y => Quotient.liftOn₂ x y (fun a b => mk (plus a b))
  (fun _ _ _ _ ha hb => Quotient.sound (near_add ha hb))⟩
instance : Mul Real := ⟨fun x y => Quotient.liftOn₂ x y (fun a b => mk (times a b))
  (fun _ _ _ _ ha hb => Quotient.sound (near_mul ha hb))⟩
instance : Neg Real := ⟨fun x => Quotient.liftOn x (fun a => mk (minus a))
  (fun _ _ h => Quotient.sound (near_neg h))⟩
instance : Sub Real := ⟨fun x y => x + -y⟩
instance : NatCast Real := ⟨fun n => rational (n : Rat)⟩
instance (n : Nat) : OfNat Real n := ⟨rational (n : Rat)⟩
instance : IntCast Real := ⟨fun n => rational (n : Rat)⟩
instance : SMul Nat Real := ⟨fun n x => (n : Real)*x⟩
instance : SMul Int Real := ⟨fun n x => (n : Real)*x⟩
private def npow (a : Real) : Nat → Real
  | 0 => 1
  | n+1 => npow a n * a
instance : HPow Real Nat Real := ⟨npow⟩

private theorem point1 (x : Real) (P : Real → Prop) (h : ∀ a, P (mk a)) : P x :=
  Quotient.inductionOn x h

instance : CommRing Real where
  add_zero a := point1 a (fun t => t+0=t) (fun x => coords (fun i => Rat.add_zero (x.atN i)))
  add_comm a b := point1 a (fun t => t+b=b+t) (fun x => point1 b (fun t => mk x+t=t+mk x) (fun y => coords (fun i => Rat.add_comm (x.atN i) (y.atN i))))
  add_assoc a b c := by
    induction a using Quotient.inductionOn with | _ a
    induction b using Quotient.inductionOn with | _ b
    induction c using Quotient.inductionOn with | _ c
    exact coords (fun i => Rat.add_assoc (a.atN i) (b.atN i) (c.atN i))
  mul_assoc a b c := by
    induction a using Quotient.inductionOn with | _ a
    induction b using Quotient.inductionOn with | _ b
    induction c using Quotient.inductionOn with | _ c
    exact coords (fun i => Rat.mul_assoc (a.atN i) (b.atN i) (c.atN i))
  mul_comm a b := by
    induction a using Quotient.inductionOn with | _ a
    induction b using Quotient.inductionOn with | _ b
    exact coords (fun i => Rat.mul_comm (a.atN i) (b.atN i))
  mul_one a := point1 a (fun t => t*1=t) (fun x => coords (fun i => Rat.mul_one (x.atN i)))
  zero_mul a := point1 a (fun t => 0*t=0) (fun x => coords (fun i => Rat.zero_mul (x.atN i)))
  one_mul a := point1 a (fun t => 1*t=t) (fun x => coords (fun i => Rat.one_mul (x.atN i)))
  mul_zero a := point1 a (fun t => t*0=0) (fun x => coords (fun i => Rat.mul_zero (x.atN i)))
  right_distrib a b c := by
    induction a using Quotient.inductionOn with | _ a
    induction b using Quotient.inductionOn with | _ b
    induction c using Quotient.inductionOn with | _ c
    exact coords (fun i => Rat.add_mul (a.atN i) (b.atN i) (c.atN i))
  left_distrib a b c := by
    induction a using Quotient.inductionOn with | _ a
    induction b using Quotient.inductionOn with | _ b
    induction c using Quotient.inductionOn with | _ c
    exact coords (fun i => Rat.mul_add (a.atN i) (b.atN i) (c.atN i))
  neg_add_cancel a := point1 a (fun t => -t+t=0) (fun x => coords (fun i => Rat.neg_add_cancel (x.atN i)))
  sub_eq_add_neg _ _ := rfl
  pow_zero _ := rfl
  pow_succ _ _ := rfl
  ofNat_succ n := coords (fun _ => Rat.natCast_add n 1)
  intCast_neg i := coords (fun _ => Rat.intCast_neg i)
  neg_zsmul i a := by
    induction a using Quotient.inductionOn with | _ a
    apply coords; intro n; change ((-i : Int) : Rat)*a.atN n = -((i : Rat)*a.atN n)
    rw [Rat.intCast_neg]; grind
  zsmul_natCast_eq_nsmul n a := by
    induction a using Quotient.inductionOn with | _ a
    apply coords; intro i; change ((n : Int) : Rat)*a.atN i = (n : Rat)*a.atN i
    rfl

instance : LT Real := ⟨fun x y => Quotient.liftOn₂ x y (fun a b => Below a.atN b.atN)
  (fun _ _ _ _ h k => propext ⟨below_congr h k,below_congr (near_sym h) (near_sym k)⟩)⟩
instance : LE Real := ⟨fun x y => x < y ∨ x = y⟩

private theorem irref (x : Real) : ¬x < x := by
  induction x using Quotient.inductionOn with | _ a
  rintro ⟨e,ep,M,hM⟩
  have := hM M (by omega); grind

private theorem trans_strict {x y z : Real} : x < y → y < z → x < z := by
  induction x using Quotient.inductionOn with | _ x
  induction y using Quotient.inductionOn with | _ y
  induction z using Quotient.inductionOn with | _ z
  rintro ⟨e,ep,I,hi⟩ ⟨d,dp,J,hj⟩
  exact ⟨e,ep,max I J,fun n hn => by have := hi n (by omega); have := hj n (by omega); grind⟩

private theorem trichotomy (x y : Real) : x < y ∨ x = y ∨ y < x := by
  induction x using Quotient.inductionOn with | _ x
  induction y using Quotient.inductionOn with | _ y
  rcases compare_reg x y with h|h|h
  · exact Or.inl h
  · exact Or.inr (Or.inl (Quotient.sound h))
  · exact Or.inr (Or.inr h)

instance : IsLinearOrder Real where
  le_refl _ := Or.inr rfl
  le_trans _ _ _ := by
    rintro (h|rfl) (k|rfl)
    · exact Or.inl (trans_strict h k)
    · exact Or.inl h
    · exact Or.inl k
    · exact Or.inr rfl
  le_antisymm x y := by
    rintro (h|rfl) (k|e)
    · exact False.elim (irref x (trans_strict h k))
    · exact e.symm
    · rfl
    · rfl
  le_total x y := by
    rcases trichotomy x y with h|h|h
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr h)
    · exact Or.inr (Or.inl h)

instance : LawfulOrderLT Real where
  lt_iff x y := by
    change x < y ↔ (x < y ∨ x = y) ∧ ¬(y < x ∨ y = x)
    constructor
    · intro h; refine ⟨Or.inl h,?_⟩
      rintro (k|rfl)
      · exact irref x (trans_strict h k)
      · exact irref _ h
    · rintro ⟨h,k⟩; exact h.elim id (fun e => False.elim (k (Or.inr e.symm)))

private theorem strict_translate (x y c : Real) : x+c < y+c ↔ x < y := by
  induction x using Quotient.inductionOn with | _ x
  induction y using Quotient.inductionOn with | _ y
  induction c using Quotient.inductionOn with | _ c
  constructor <;> rintro ⟨e,ep,M,hm⟩ <;> refine ⟨e,ep,M,fun i hi => ?_⟩
  · have h := hm i hi
    change x.atN i+c.atN i+e ≤ y.atN i+c.atN i at h
    grind
  · have h := hm i hi
    change x.atN i+c.atN i+e ≤ y.atN i+c.atN i
    grind

private theorem strict_times {x y c : Real} : x < y → 0 < c → x*c < y*c := by
  induction x using Quotient.inductionOn with | _ x
  induction y using Quotient.inductionOn with | _ y
  induction c using Quotient.inductionOn with | _ c
  rintro ⟨e,ep,I,hi⟩ ⟨d,dp,J,hj⟩
  refine ⟨e*d,Rat.mul_pos ep dp,max I J,fun n hn => ?_⟩
  have h := hi n (by omega)
  have k := hj n (by omega)
  change 0+d ≤ c.atN n at k
  have := Rat.mul_le_mul_of_nonneg_left (show d ≤ c.atN n by grind) (Rat.le_of_lt ep)
  have := Rat.mul_le_mul_of_nonneg_right (show e ≤ y.atN n-x.atN n by grind)
    (show 0 ≤ c.atN n by grind)
  change x.atN n*c.atN n+e*d ≤ y.atN n*c.atN n
  grind

instance : OrderedRing Real where
  add_le_left_iff {a b} c := by
    change (a < b ∨ a = b) ↔ (a+c < b+c ∨ a+c=b+c)
    rw [strict_translate]; constructor <;> rintro (h|e)
    · exact Or.inl h
    · exact Or.inr (congrArg (·+c) e)
    · exact Or.inl h
    · exact Or.inr (by have := congrArg (·-c) e; grind only)
  zero_lt_one := ⟨1,by decide,0,fun _ _ => (by grind : (0:Rat)+1 ≤ 1)⟩
  mul_lt_mul_of_pos_right := strict_times
  mul_lt_mul_of_pos_left {a b c} h k := by
    rw [CommRing.mul_comm c a,CommRing.mul_comm c b]
    exact strict_times h k

private theorem separated (f : Regular) (hn : mk f ≠ 0) :
    ∃ d : Rat, 0 < d ∧ ∃ M : Nat, ∀ i, M ≤ i → d ≤ (f.atN i).abs := by
  rcases trichotomy (mk f) 0 with neg|e|pos
  · obtain ⟨d,dp,M,hm⟩ := neg
    exact ⟨d,dp,M,fun i hi => by
      have k : f.atN i+d ≤ 0 := hm i hi
      rw [Rat.abs_of_nonpos (by grind)]; grind⟩
  · exact False.elim (hn e)
  · obtain ⟨d,dp,M,hm⟩ := pos
    exact ⟨d,dp,M,fun i hi => by
      have k : 0+d ≤ f.atN i := hm i hi
      rw [Rat.abs_of_nonneg (by grind)]; grind⟩

private theorem has_inverse (a : Real) (hn : a ≠ 0) : ∃ b, a*b = 1 := by
  induction a using Quotient.inductionOn with | _ f
  obtain ⟨d,dp,M,hm⟩ := separated f hn
  let reg : Regular := ⟨fun i => (f.atN i)⁻¹,by
    intro e ep
    obtain ⟨N,hN⟩ := f.regular (e*(d*d)) (Rat.mul_pos ep (Rat.mul_pos dp dp))
    refine ⟨max M N,fun i hi j hj => ?_⟩
    let x := f.atN i
    let y := f.atN j
    have bx : d ≤ x.abs := hm i (by omega)
    have by' : d ≤ y.abs := hm j (by omega)
    have nx : x ≠ 0 := fun z => by rw [z,Rat.abs_zero] at bx; grind
    have ny : y ≠ 0 := fun z => by rw [z,Rat.abs_zero] at by'; grind
    have px := Rat.abs_pos_iff.mpr nx
    have py := Rat.abs_pos_iff.mpr ny
    have invx := Rat.mul_inv_cancel x nx
    have invy := Rat.mul_inv_cancel y ny
    have eq : (x⁻¹-y⁻¹)*(x*y) = y-x := calc
      _ = (x*x⁻¹)*y - (y*y⁻¹)*x := by grind only
      _ = _ := by rw [invx,invy]; grind only
    have cmp : (x⁻¹-y⁻¹).abs*(x.abs*y.abs) = (x-y).abs := by
      have t := congrArg Rat.abs eq
      rwa [abs_mul,abs_mul,Rat.abs_sub_comm (x := y)] at t
    have h₁ := Rat.mul_le_mul_of_nonneg_right bx (Rat.le_of_lt dp)
    have h₂ := Rat.mul_le_mul_of_nonneg_left by' (Rat.le_of_lt px)
    have h₃ := Rat.mul_le_mul_of_nonneg_left (show d*d ≤ x.abs*y.abs by grind only) (Rat.le_of_lt ep)
    have h₄ : (x-y).abs ≤ e*(d*d) := hN i (by omega) j (by omega)
    exact Log.mul_cancel_le (Rat.mul_pos px py) (by rw [cmp]; grind only)⟩
  refine ⟨mk reg,Quotient.sound ?_⟩
  intro e ep
  refine ⟨M,fun i hi _ _ => ?_⟩
  have b := hm i hi
  have hn : f.atN i ≠ 0 := fun z => by rw [z,Rat.abs_zero] at b; grind
  change (f.atN i*(f.atN i)⁻¹-1).abs ≤ e
  rw [Rat.mul_inv_cancel _ hn]; apply abs_le.mpr; grind

private noncomputable def inverse (x : Real) : Real := by
  classical
  exact if h : x = 0 then 0 else Classical.choose (has_inverse x h)
private theorem inv_z : inverse 0 = 0 := by classical simp [inverse]
private theorem inv_cancel {x : Real} (hn : x ≠ 0) : x*inverse x = 1 := by
  classical
  simpa [inverse,hn] using Classical.choose_spec (has_inverse x hn)

private theorem inverse_inverse (a : Real) : inverse (inverse a) = a := by
  by_cases e : a = 0
  · rw [e,inv_z,inv_z]
  · have h := inv_cancel e
    have hn : inverse a ≠ 0 := by
      intro z; rw [z,Semiring.mul_zero] at h
      exact Preorder.ne_of_lt (OrderedRing.zero_lt_one (R := Real)) h
    have t := inv_cancel hn
    calc
      inverse (inverse a) = (a*inverse a)*inverse (inverse a) := by rw [h,Semiring.one_mul]
      _ = a := by rw [Semiring.mul_assoc,t,Semiring.mul_one]

noncomputable instance : Inv Real := ⟨inverse⟩
noncomputable instance : Div Real := ⟨fun a b => a*b⁻¹⟩
private noncomputable def zpow (a : Real) : Int → Real
  | .ofNat n => a^n
  | .negSucc n => (a^(n+1))⁻¹
noncomputable instance : HPow Real Int Real := ⟨zpow⟩

noncomputable instance : Field Real where
  div_eq_mul_inv _ _ := rfl
  zero_ne_one := Preorder.ne_of_lt (OrderedRing.zero_lt_one (R := Real))
  inv_zero := inv_z
  mul_inv_cancel := inv_cancel
  zpow_zero _ := rfl
  zpow_succ _ _ := rfl
  zpow_neg a i := by
    cases i with
    | ofNat n =>
      cases n with
      | zero =>
        change (1 : Real) = inverse 1
        have h := inv_cancel (Ne.symm (Preorder.ne_of_lt (OrderedRing.zero_lt_one (R := Real))))
        simpa only [Semiring.one_mul] using h.symm
      | succ n => rfl
    | negSucc n => exact (inverse_inverse _).symm


private theorem rat_le {a b : Rat} (h : a ≤ b) : rational a ≤ rational b := by
  by_cases eq : a = b
  · exact Or.inr (congrArg rational eq)
  · exact Or.inl ⟨b-a,by grind,0,fun _ _ => show a+(b-a) ≤ b by grind⟩

private theorem bounds (x : Real) : ∃ a b : Rat, rational a < x ∧ x < rational b := by
  induction x using Quotient.inductionOn with | _ x
  obtain ⟨B,_,M,hm⟩ := bounded x.regular
  exact ⟨-B-1,B+1,⟨1,by decide,M,fun i hi => show -B-1+1 ≤ x.atN i by
    have := abs_le.mp (hm i hi); grind⟩,
    ⟨1,by decide,M,fun i hi => show x.atN i+1 ≤ B+1 by have := abs_le.mp (hm i hi); grind⟩⟩

private theorem arch (a : Rat) : ∃ n : Nat, a ≤ (n : Rat) := by
  have h : a.ceil ≤ (a.ceil.toNat : Int) := by omega
  exact ⟨a.ceil.toNat,Rat.le_trans Rat.le_ceil (Rat.intCast_le_intCast.mpr h)⟩

private def mesh (n : Nat) : Rat := 1/((n:Rat)+1)

private theorem mesh_pos (n : Nat) : 0 < mesh n :=
  Log.div_positive (by decide) (by have := Rat.natCast_nonneg (a := n); grind)

private theorem mesh_small {e : Rat} (ep : 0 < e) : ∃ N, ∀ i, N ≤ i → mesh i ≤ e := by
  obtain ⟨N,hn⟩ := arch (1/e)
  refine ⟨N,fun i hi => ?_⟩
  have hc : (N:Rat) ≤ i := Rat.natCast_le_natCast.mpr hi
  have ip : 0 < (i:Rat)+1 := by have := Rat.natCast_nonneg (a := i); grind
  have h := Rat.mul_le_mul_of_nonneg_right (show 1/e ≤ (i:Rat)+1 by grind) (Rat.le_of_lt ep)
  apply Log.mul_cancel_le (c := (i:Rat)+1) ip
  rw [mesh,Log.div_times ip,Log.div_times ep] at * <;> grind

private theorem mesh_cell (P : Rat → Prop) (down : ∀ {x y}, x ≤ y → P y → P x)
    {a b : Rat} (ha : P a) (hb : ¬ P b) {d : Rat} (hd : 0 < d) :
    ∃ l, P l ∧ ¬P (l+d) := by
  obtain ⟨n,hn⟩ := arch ((b-a)/d)
  have gap := Rat.mul_le_mul_of_nonneg_right hn (Rat.le_of_lt hd)
  rw [Log.div_times hd] at gap
  apply Classical.byContradiction
  intro none
  have step (v : Rat) (h : P v) : P (v+d) := Classical.byContradiction (fun no => none ⟨v,h,no⟩)
  have every (i : Nat) : P (a+(i:Rat)*d) := by
    induction i with
    | zero => change P (a+0*d); simpa only [Rat.zero_mul,Rat.add_zero] using ha
    | succ i ih =>
      have eq : a+((i+1 : Nat):Rat)*d = (a+(i:Rat)*d)+d := by rw [Rat.natCast_add]; grind
      exact eq ▸ step _ ih
  exact hb (down (show b ≤ a+(n:Rat)*d by grind) (every n))

private theorem representatives_separated (x y : Regular) (h : mk x < mk y) :
    ∃ e : Rat, 0 < e ∧ ∃ M : Nat, ∀ i, M ≤ i →
      mk x < rational (y.atN i-e) ∧ rational (x.atN i+e) < mk y := by
  obtain ⟨d,dp,J,hj⟩ := h
  obtain ⟨K,hk⟩ := x.regular (d/4) (by grind)
  obtain ⟨L,hl⟩ := y.regular (d/4) (by grind)
  let M := max J (max K L)
  refine ⟨d/4,by grind,M,fun i hi => ?_⟩
  have gap := hj i (by dsimp [M] at hi; omega)
  constructor <;> refine ⟨d/4,by grind,M,fun n hn => ?_⟩
  · have u := abs_le.mp (hk n (by dsimp [M] at hn; omega) i (by dsimp [M] at hi; omega))
    change x.atN n+d/4 ≤ y.atN i-d/4
    grind
  · have u := abs_le.mp (hl n (by dsimp [M] at hn; omega) i (by dsimp [M] at hi; omega))
    change x.atN i+d/4+d/4 ≤ y.atN n
    grind

instance : DedekindComplete Real where
  lub P inhabited boundedAbove := by
    classical
    obtain ⟨x,hx⟩ := inhabited
    obtain ⟨B,hB⟩ := boundedAbove
    let D := fun q : Rat => ∃ y, P y ∧ rational q < y
    have down {q r : Rat} (h : q ≤ r) : D r → D q := by
      rintro ⟨y,hy,lt⟩
      exact ⟨y,hy,Std.lt_of_le_of_lt (rat_le h) lt⟩
    obtain ⟨a,_,ha,_⟩ := bounds x
    obtain ⟨_,b,_,hb⟩ := bounds B
    have da : D a := ⟨_,hx,ha⟩
    have db : ¬D b := by
      rintro ⟨y,hy,lt⟩
      exact Std.not_lt_of_ge (hB _ hy) (trans_strict hb lt)
    have cell (i : Nat) := mesh_cell D down da db (mesh_pos i)
    let l : Seq := fun i => Classical.choose (cell i)
    have spec (i : Nat) : D (l i) ∧ ¬D (l i+mesh i) := Classical.choose_spec (cell i)
    have sep (i j : Nat) : l i < l j+mesh j := by
      apply Classical.byContradiction
      intro hn
      exact (spec j).2 (down (by grind) (spec i).1)
    let s : Regular := ⟨l,by
      intro e ep
      obtain ⟨M,hm⟩ := mesh_small ep
      refine ⟨M,fun i hi j hj => abs_le.mpr ?_⟩
      have := sep i j; have := sep j i
      have := hm i hi; have := hm j hj
      grind only⟩
    refine ⟨mk s,?_,?_⟩
    · intro y hy
      induction y using Quotient.inductionOn with | _ y
      apply Classical.byContradiction; intro notLe
      have h : mk s < mk y := LinearOrder.lt_of_not_le notLe
      obtain ⟨e,ep,M,hm⟩ := representatives_separated s y h
      obtain ⟨J,hj⟩ := mesh_small ep
      let i := max M J
      have test := (hm i (Nat.le_max_left ..)).2
      have v := hj i (Nat.le_max_right ..)
      have eq : s.atN i = l i := rfl
      rw [eq] at test
      exact (spec i).2 ⟨mk y,hy,Std.lt_of_le_of_lt (rat_le (by grind)) test⟩
    · intro y hy
      induction y using Quotient.inductionOn with | _ y
      apply Classical.byContradiction; intro notLe
      have h : mk y < mk s := LinearOrder.lt_of_not_le notLe
      obtain ⟨e,ep,M,hm⟩ := representatives_separated y s h
      have test := (hm M (by omega)).1
      have eq : s.atN M = l M := rfl
      rw [eq] at test
      obtain ⟨v,hv,above⟩ := (spec M).1
      exact Std.not_lt_of_ge (hy v hv) (trans_strict test (Std.lt_of_le_of_lt (rat_le (by grind)) above))

end MixedTermFordGRH.Completion
