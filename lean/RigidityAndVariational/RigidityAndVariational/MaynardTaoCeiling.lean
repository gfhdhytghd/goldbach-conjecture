import RigidityAndVariational.FiberSquares
import RigidityAndVariational.RitzLDLChecks
import RigidityAndVariational.RitzBasis

/-! Part A and the Type-II Schur equivalence are in the imported fiber module.
Here the Rayleigh supremum of the full (19) pencil is constructed as a cut. -/
namespace TrackL.Ritz
open Data

def mass (v : Vec) := form 91 massEntry v
def energy (v : Vec) := form 91 energyEntry v
def quotient (v : Vec) := energy v / mass v

/-- Every nonzero degree-12 polynomial has positive mass. -/
theorem mass_positive {v : Vec} (hv : ∃ i < 91, v i ≠ 0) : 0 < mass v := by
  have someCoord : ∃ i < 91, coords v i ≠ 0 := by
    apply Classical.byContradiction
    intro h
    obtain ⟨i,hi,hv'⟩ := hv
    apply hv'
    rw [← reconstruct v hi]
    unfold synth lin
    have he := sum_congr (n := 91) (f := fun k => basisCoefficient i k * coords v k)
      (g := fun _ => 0) (fun k hk => by
        have hz : coords v k = 0 := Classical.byContradiction (fun hn => h ⟨k,hk,hn⟩)
        simp [hz])
    simp only [he,sum_zero,Rat.div_def,Rat.zero_mul]
  obtain ⟨i,hi,hn⟩ := someCoord
  have non k (hk : k < 91) := Rat.mul_nonneg
    (Rat.le_of_lt (diagonal_certificate ⟨k,hk⟩).1) (rat_sq_nonneg (coords v k))
  have pos : 0 < (coords v i)^2 := by
    apply Rat.lt_of_le_of_ne (rat_sq_nonneg _)
    intro h
    have hh : coords v i * coords v i = 0 := by
      simpa only [Rat.pow_succ,Rat.pow_zero,Rat.one_mul] using h.symm
    exact (Rat.mul_eq_zero.mp hh).elim hn hn
  have p := Rat.mul_pos (diagonal_certificate ⟨i,hi⟩).1 pos
  have hs := component_le_sum (f := fun k => beta k * (coords v k)^2) non hi
  rw [← mass_gram] at hs
  apply (Rat.mul_pos_iff_of_pos_left (by decide +kernel : 0 < (scale : Rat))).mp
  exact Std.lt_of_lt_of_le p hs

private theorem sum_split (m n : Nat) (f : Vec) :
    sum (m+n) f = sum m f + sum n (fun i => f (m+i)) := by
  induction n with
  | zero => simp [sum,Rat.add_zero]
  | succ n ih =>
    change sum (m+n) f + f (m+n) = sum m f + (sum n _ + f (m+n))
    rw [ih,Rat.add_assoc]

def energyBlock (start width : Nat) (x : Vec) :=
  (sum width fun i => alpha (start+i) * (x (start+i))^2) +
  2*(sum (width-1) fun i => gamma (start+i) * x (start+i) * x (start+i+1))

/-- Exact exchange decomposition on arbitrary coordinates. The other 66
coordinates do not enter either block of the energy form. -/
theorem two_exchange_blocks (x : Vec) :
    (scale : Rat)*energy (synth x) = energyBlock 0 13 x + energyBlock 13 12 x := by
  rw [energy,energy_gram]
  let D := fun i => alpha i*(x i)^2
  let E := fun i => gamma i*x i*x (i+1)
  have hd : (sum 91 fun k => alpha k*coords (synth x) k^2) = sum 25 D := by
    apply Eq.trans (b := sum 91 D)
    · exact sum_congr fun i hi => by dsimp [D]; rw [analyze_synth x hi]
    · apply sum_extend _ (by decide)
      intro i hi _
      have h : energyDiag.length ≤ i := hi
      simp [D,alpha,zval,List.getD_eq_getElem?_getD,List.getElem?_eq_none h]
  have he : (sum 90 fun k => gamma k*coords (synth x) k*coords (synth x) (k+1)) = sum 24 E := by
    apply Eq.trans (b := sum 90 E)
    · exact sum_congr fun i hi => by dsimp [E]; rw [analyze_synth x (by omega),analyze_synth x (by omega)]
    · apply sum_extend _ (by decide)
      intro i hi _
      have h : energyOff.length ≤ i := hi
      simp [E,gamma,zval,List.getD_eq_getElem?_getD,List.getElem?_eq_none h]
  rw [hd,he,sum_split 13 12 D,sum_split 13 11 E]
  have edge : sum 13 E = sum 12 E := by
    change sum 12 E + E 12 = sum 12 E
    simp [E,sector_boundary.1,Rat.add_zero]
  rw [edge]
  simp only [energyBlock,Nat.zero_add]
  exact (show ∀ a b c d : Rat, a+b+2*(c+d)=(a+2*c)+(b+2*d) by intro a b c d; grind) _ _ _ _

/-- At the inner endpoint the exact scaled gap is the sum of the LDLᵀ squares.
The two exchange sectors have sizes 13 and 12. Beyond them the mass is diagonal
and all entries of the energy matrix vanish. -/
theorem ldl_congruence (v : Vec) :
    (scale : Rat)*(inner*mass v - energy v) =
      (sum 90 fun i => pivot i * (coords v i + subdiag i*coords v (i+1))^2) +
        pivot 90 * (coords v 90)^2 := by
  let x := coords v
  have shift : (sum 91 fun i => previous i*(x i)^2) =
      sum 90 (fun i => pivot i*subdiag i^2*(x (i+1))^2) := by
    rw [sum_head 90]
    simp only [previous,Rat.zero_mul,Rat.zero_add]
  have diag : inner*(sum 91 fun k => beta k*(x k)^2) - (sum 91 fun k => alpha k*(x k)^2) =
      (sum 91 fun i => pivot i*(x i)^2) + (sum 90 fun i => pivot i*subdiag i^2*(x (i+1))^2) := by
    rw [← shift,← sum_add,← sum_scale,← sum_sub]
    apply sum_congr
    intro i hi
    have h := (diagonal_certificate ⟨i,hi⟩).2.2
    change inner*(beta i*x i^2) - alpha i*x i^2 = pivot i*x i^2 + previous i*x i^2
    rw [← Rat.add_mul,← h]
    grind
  have edge : (sum 90 fun i => pivot i*subdiag i*x i*x (i+1)) =
      -1*(sum 90 fun i => gamma i*x i*x (i+1)) := by
    rw [← sum_scale]
    apply sum_congr
    intro k hk
    have hh : pivot k*subdiag k = -gamma k := off_diagonal_certificate ⟨k,hk⟩
    rw [hh]; grind
  have H : (scale : Rat)*(inner*mass v - energy v) =
      inner*(sum 91 fun i => beta i*(x i)^2) -
      ((sum 91 fun i => alpha i*(x i)^2) + 2*(sum 90 fun i => gamma i*x i*x (i+1))) := by
    rw [show (scale : Rat)*(inner*mass v-energy v) = inner*((scale : Rat)*mass v)-(scale : Rat)*energy v by grind,
        mass,energy,mass_gram,energy_gram]
  change _ = (sum 90 fun i => pivot i*(x i+subdiag i*x (i+1))^2) + pivot 90*(x 90)^2
  rw [H,bidiagonal_squares,edge,← diag]
  exact (show ∀ a b c : Rat, a-(b+2*c)=a-b+2*(-1*c) by intro a b c; grind) _ _ _

theorem uniform_gap (v : Vec) : energy v ≤ inner*mass v := by
  have nz : 0 < (scale : Rat) := by decide +kernel
  have h := ldl_congruence v
  have non (i : Nat) (hi : i < 91) (z : Rat) : 0 ≤ pivot i * z^2 :=
    Rat.mul_nonneg (Rat.le_of_lt (diagonal_certificate ⟨i,hi⟩).2.1) (rat_sq_nonneg _)
  have bound := Rat.add_nonneg (sum_nonneg (n := 90) (fun i hi =>
    non i (by omega) (coords v i+subdiag i*coords v (i+1)))) (non 90 (by decide) (coords v 90))
  rw [← h] at bound
  apply (Rat.le_iff_sub_nonneg _ _).2
  apply Rat.le_of_mul_le_mul_left (c := (scale : Rat)) _ nz
  simpa only [Rat.mul_zero] using bound

theorem ritz_quotient_upper (v : Vec) (hv : 0 < mass v) : quotient v ≤ inner := by
  apply Rat.le_of_mul_le_mul_right (c := mass v) _ hv
  rw [quotient,Rat.div_mul_cancel (Rat.ne_of_gt hv)]
  exact uniform_gap v

theorem lower_test_vector : 0 < mass testVector ∧ lower ≤ quotient testVector := by
  have ns : 0 < (scale : Rat) := by decide +kernel
  have hB : 0 < (testMassZ : Rat) := Rat.intCast_pos.mpr test_integer_certificate.1
  rw [← test_forms.1] at hB
  have hm : 0 < mass testVector := (Rat.mul_pos_iff_of_pos_left ns).mp hB
  refine ⟨hm,?_⟩
  let num : Rat := 785386182008103349201439
  let den : Rat := 566683977944357425643520
  have hd : 0 < den := by decide +kernel
  have hi := Rat.intCast_le_intCast.mpr test_integer_certificate.2
  simp only [Rat.intCast_mul] at hi
  change num*(testMassZ : Rat) ≤ den*(testEnergyZ : Rat) at hi
  rw [← test_forms.1, ← test_forms.2] at hi
  have hcancel : num*mass testVector ≤ den*energy testVector := by
    apply Rat.le_of_mul_le_mul_left (c := (scale : Rat)) _ ns
    rw [Lean.Grind.CommSemiring.mul_left_comm (scale : Rat) num,
        Lean.Grind.CommSemiring.mul_left_comm (scale : Rat) den]
    exact hi
  apply Rat.le_of_mul_le_mul_right (c := mass testVector) _ hm
  rw [quotient,Rat.div_mul_cancel (Rat.ne_of_gt hm)]
  apply Rat.le_of_mul_le_mul_left (c := den) _ hd
  change den*((num/den)*mass testVector) ≤ _
  rw [← Rat.mul_assoc,Rat.mul_comm den,Rat.div_mul_cancel (Rat.ne_of_gt hd)]
  exact hcancel

/-- Located numerical comparison below needs only the ordinary open lower cut
of a bounded, inhabited set of rational Rayleigh quotients. -/
structure Cut where
  mem : Rat → Prop
  down : ∀ {p q}, p < q → mem q → mem p
  rounded : ∀ {p}, mem p → ∃ q, p < q ∧ mem q
  inhabited : ∃ p, mem p
  bounded : ∃ p, ¬ mem p

instance : LE Cut := ⟨fun a b => ∀ q, a.mem q → b.mem q⟩
instance : LT Cut := ⟨fun a b => ∃ q, ¬ a.mem q ∧ b.mem q⟩

private theorem between {p r : Rat} (h : p < r) : ∃ q, p < q ∧ q < r := by
  exact ⟨(p+r)/2, by grind, by grind⟩

def rational (r : Rat) : Cut where
  mem := (· < r)
  down := by intro p q h₁ h₂; grind
  rounded := between
  inhabited := ⟨r-1,by grind⟩
  bounded := ⟨r,Rat.lt_irrefl⟩

/-- The actual supremum, represented by all rationals strictly below some score. -/
def lambda12 : Cut where
  mem q := ∃ v, 0 < mass v ∧ q < quotient v
  down := by rintro p q hp ⟨v,hv,hq⟩; exact ⟨v,hv,by grind⟩
  rounded := by
    rintro q ⟨v,hv,hq⟩
    obtain ⟨p,hp,hp'⟩ := between hq
    exact ⟨p,hp,v,hv,hp'⟩
  inhabited := ⟨quotient testVector-1,testVector,lower_test_vector.1,by grind⟩
  bounded := ⟨inner,by rintro ⟨v,hv,h⟩; have := ritz_quotient_upper v hv; grind⟩

theorem lambda12_is_supremum :
    (∀ v, 0 < mass v → rational (quotient v) ≤ lambda12) ∧
    (∀ s : Cut, (∀ v, 0 < mass v → rational (quotient v) ≤ s) → lambda12 ≤ s) := by
  constructor
  · intro v hv q hq
    exact ⟨v,hv,hq⟩
  · rintro s hs q ⟨v,hv,hq⟩
    exact hs v hv q hq

/-- The upper inequality is strict even at the supremum: inner is a uniform
rational upper bound strictly below the published upper endpoint. -/
theorem degree12_rational_bracket : rational lower ≤ lambda12 ∧ lambda12 < rational upper := by
  constructor
  · intro q hq
    change q < lower at hq
    exact ⟨testVector,lower_test_vector.1,by have := lower_test_vector.2; grind⟩
  · refine ⟨inner,?_,strict_margin.2⟩
    rintro ⟨v,hv,h⟩
    have := ritz_quotient_upper v hv
    grind

end TrackL.Ritz
