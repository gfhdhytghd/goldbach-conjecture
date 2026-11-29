import GaussKloostermanDuality.InducedGauss
import GaussKloostermanDuality.NonUnitLift
import GaussKloostermanDuality.Squarefree

namespace TrackQ
open Lean.Grind
attribute [local instance] Semiring.natCast Ring.intCast
variable {R : Type}

section Ring
variable [CommRing R]

private theorem unit_at_divisor {Q d a} (hd : d ∣ Q) (h : UnitAt Q a) : UnitAt d a :=
  Nat.Coprime.coprime_dvd_right hd h

theorem DirichletChar.induce_trans {d m Q} (X : DirichletChar d R) (hd : d ∣ m) (hm : m ∣ Q) :
    (X.induce m hd).induce Q hm = X.induce Q (Nat.dvd_trans hd hm) := by
  apply DirichletChar.ext
  intro a
  by_cases h : UnitAt Q a
  · simp [induce,h,unit_at_divisor hm h]
  · simp [induce,h]

private theorem induce_product {m Q} (X Y : DirichletChar m R) (hd : m ∣ Q) :
    (X.induce Q hd).product (Y.induce Q hd) = (X.product Y).induce Q hd := by
  apply DirichletChar.ext
  intro a
  by_cases h : UnitAt Q a <;> simp [DirichletChar.induce,DirichletChar.product,h,Semiring.zero_mul]

private theorem induce_principal {m Q} (hd : m ∣ Q) :
    (DirichletChar.principal m (R := R)).induce Q hd = .principal Q := by
  apply DirichletChar.ext
  intro a
  by_cases h : UnitAt Q a
  · simp [DirichletChar.induce,DirichletChar.principal,h,unit_at_divisor hd h]
  · simp [DirichletChar.induce,DirichletChar.principal,h]

private theorem bar_principal (q) : (DirichletChar.principal q (R := R)).bar = .principal q := by
  apply DirichletChar.ext
  intro a
  by_cases h : UnitAt q a
  · have hi := (unitAt_mul.mp ((unitAt_congr (inverse_spec h)).mpr (by simp [UnitAt]))).2
    simp [DirichletChar.bar,DirichletChar.principal,h,hi]
  · simp [DirichletChar.bar,DirichletChar.principal,h]

private theorem principal_product {q} (X : DirichletChar q R) :
    (DirichletChar.principal q).product X = X := by
  apply DirichletChar.ext
  intro a
  by_cases h : UnitAt q a <;> simp [DirichletChar.principal,DirichletChar.product,h,X.off,Semiring.one_mul,Semiring.zero_mul]

theorem gauss_coprime_induce {m n} (E : AdditivePhase (m*n) R) (X : DirichletChar m R)
    (hc : m.Coprime n) (k : Int) : gauss E (X.induce (m*n) (Nat.dvd_mul_right ..)) k =
      X.val n * gauss (E.restrict n m (Nat.mul_comm ..)) X k *
        ramanujan (E.restrict m n rfl) k := by
  rw [X.induce_tensor,gauss_crt _ _ _ hc,gauss_principal]
  have hm : UnitAt n m := hc
  simp [DirichletChar.principal,hm,Semiring.mul_one]

/-- The endpoint B_i in (F13), defined at its actual conductor. -/
noncomputable def conductorEndpoint {d m} (E : AdditivePhase m R) (X : DirichletChar d R) (hd : d ∣ m) :=
  muR (m/d) * X.bar.val (m/d : Nat) * tau (E.restrict (m/d) d (Nat.div_mul_cancel hd)) X.bar

theorem tau_conductor {d m} (E : AdditivePhase m R) (X : DirichletChar d R) (hd : d ∣ m) :
    tau E (X.induce m hd).bar = conductorEndpoint E X hd := by
  obtain ⟨r,rfl⟩ := hd
  have hpos := Nat.pos_of_mul_pos_right E.positive
  rw [X.bar_induce,tau_induced]
  simp only [conductorEndpoint,Nat.mul_div_cancel_left _ hpos]

/-- Both bad-modulus obstructions already kill an individual endpoint at any d dividing m. -/
theorem bad_conductor_endpoint {d m ℓ} (E : AdditivePhase (m*ℓ) R) (X : DirichletChar d R)
    (hd : d ∣ m) (bad : ¬ Squarefree ℓ ∨ ¬ m.Coprime ℓ) :
    tau E (X.induce (m*ℓ) (Nat.dvd_trans hd (Nat.dvd_mul_right ..))).bar = 0 := by
  have hm := Nat.pos_of_mul_pos_right E.positive
  have hℓ := Nat.pos_of_mul_pos_left E.positive
  have hdpos := Nat.pos_of_dvd_of_pos hd hm
  let t := m/d
  have hdt : d*t = m := Nat.mul_div_cancel' hd
  have ht : 0 < t := Nat.pos_of_mul_pos_left (hdt ▸ hm : 0 < d*t)
  have hratio : m*ℓ/d = t*ℓ := by
    calc
      m*ℓ/d = (d*(t*ℓ))/d := by rw [← Nat.mul_assoc,hdt]
      _ = _ := Nat.mul_div_cancel_left _ hdpos
  rw [tau_conductor]
  unfold conductorEndpoint
  simp only [hratio]
  suffices H : moebius (t*ℓ) = 0 ∨ ¬ UnitAt d ((t*ℓ : Nat) : Int) by
    rcases H with hz | hu
    · simp [muR,hz,Ring.intCast_zero,Semiring.zero_mul]
    · rw [X.bar.off hu,Semiring.mul_zero,Semiring.zero_mul]
  rcases bad with hs | hc
  · exact .inl (moebius_not_squarefree (Nat.mul_pos ht hℓ) (fun h => hs fun p hp hpp =>
      h p hp (Nat.dvd_trans hpp (Nat.dvd_mul_left ..))))
  · have hpos := Nat.gcd_pos_of_pos_left ℓ hm
    change m.gcd ℓ ≠ 1 at hc
    obtain ⟨p,hp,hpg⟩ := exists_prime_factor (by omega : 2 ≤ m.gcd ℓ)
    have hpm := Nat.dvd_trans hpg (Nat.gcd_dvd_left ..)
    have hpℓ := Nat.dvd_trans hpg (Nat.gcd_dvd_right ..)
    by_cases hpd : p ∣ d
    · exact .inr (Nat.not_coprime_of_dvd_of_dvd hp.1
        (Nat.dvd_trans hpℓ (Nat.dvd_mul_left ..)) hpd)
    · have hpt := (hp.coprime_of_not_dvd hpd).dvd_of_dvd_mul_left (hdt ▸ hpm)
      exact .inl (moebius_square_factor hp (Nat.mul_pos ht hℓ) (Nat.mul_dvd_mul hpt hpℓ))

theorem squarefree_factors {m n} (h : Squarefree (m*n)) : Squarefree n ∧ m.Coprime n := by
  refine ⟨fun p hp hd => h p hp (Nat.dvd_trans hd (Nat.dvd_mul_left ..)),?_⟩
  apply Nat.gcd_eq_one_iff.mpr
  intro d hm hn
  by_cases hd : 2 ≤ d
  · obtain ⟨p,hp,hpd⟩ := exists_prime_factor hd
    exact False.elim (h p hp (Nat.mul_dvd_mul (Nat.dvd_trans hpd hm) (Nat.dvd_trans hpd hn)))
  · by_cases hz : d = 0
    · have he : m = 0 := by simpa [hz] using hm
      exact False.elim (h 2 (by decide) (by simp [he]))
    · omega

/-- The unnormalized coefficient consists of the three original finite transforms. -/
noncomputable def gaussNumerator {q} (E : AdditivePhase q R) (X Y : DirichletChar q R) (N : Int) : R :=
  tau E X.bar * tau E Y.bar * gauss E (X.product Y) (-N)

theorem principal_numerator {q} (E : AdditivePhase q R) (N : Int) :
    gaussNumerator E (.principal q) (.principal q) N =
      ((moebius q * moebius q * ramInt q (-N) : Int) : R) := by
  simp only [gaussNumerator,bar_principal,tau_principal,principal_product,gauss_principal,
    kluyver_integer,muR,Ring.intCast_mul]

end Ring

/-- Evaluate the original numerator in the concrete cyclotomic ring. Its integer scalar
is recovered by dividing the trace at zero by the trace of the identity, φ(q). -/
noncomputable def principalCoefficientRat (q : Nat) (hq : 0 < q) (N : Int) : Rat :=
  let P := gaussNumerator (Cyclotomic.phase q hq) (.principal q) (.principal q) N
  (P.val 0 : Rat) / (phi q : Rat) / (phi q : Rat)^2

theorem principalCoefficientRat_eq {q} (hq : 0 < q) (N : Int) :
    principalCoefficientRat q hq N =
      (moebius q : Rat)^2 * (ramInt q (-N) : Rat) / (phi q : Rat)^2 := by
  unfold principalCoefficientRat
  simp only [principal_numerator,Cyclotomic.integer_trace, ← phi_eq_ramInt hq]
  have hφ : (phi q : Rat) ≠ 0 := by
    intro h
    have he : (phi q : Rat) = ((0 : Int) : Rat) := h
    have := Rat.intCast_inj.mp he
    have := phi_pos hq
    omega
  have hi := Rat.mul_inv_cancel _ hφ
  simp only [Rat.intCast_mul,Rat.div_def,Rat.pow_succ,Rat.pow_zero]
  grind

/-- Original principal/principal coefficient at conductor 1 and ambient modulus 3. -/
theorem coefficient_512_1_3 : principalCoefficientRat (1*3) (by decide) 512 = (-1/4 : Rat) := by
  rw [principalCoefficientRat_eq]
  decide +kernel

section Field
variable [Field R]

/-- The three original Gauss factors with Track F's totient normalization. -/
noncomputable def coefficient {q} (E : AdditivePhase q R) (X Y : DirichletChar q R) (N : Int) : R :=
  gaussNumerator E X Y N / (phi q : R)^2

private theorem extend_coefficient {m n} (E : AdditivePhase (m*n) R) (X Y : DirichletChar m R)
    (hc : m.Coprime n) (hs : Squarefree n) (N : Int) :
    coefficient E (X.induce (m*n) (Nat.dvd_mul_right ..)) (Y.induce (m*n) (Nat.dvd_mul_right ..)) N =
      ramanujan (E.restrict m n rfl) (-N) / (phi n : R)^2 *
      coefficient (E.restrict n m (Nat.mul_comm ..)) X Y N := by
  have hm := Nat.pos_of_mul_pos_right E.positive
  have hn := Nat.pos_of_mul_pos_left E.positive
  have hx := X.value_bar (show UnitAt m n from hc.symm)
  have hy := Y.value_bar (show UnitAt m n from hc.symm)
  have hμ := congrArg (Int.cast (R := R)) (moebius_squarefree hn hs)
  simp only [Ring.intCast_mul,Ring.intCast_one] at hμ
  unfold coefficient gaussNumerator
  rw [X.bar_induce,Y.bar_induce,tau_induced,tau_induced,induce_product,gauss_coprime_induce _ _ hc,
    phi_mul hm hn hc]
  simp only [DirichletChar.product,muR,Ring.intCast_mul,Field.div_eq_mul_inv,
    Semiring.pow_succ,Semiring.pow_zero,Semiring.one_mul,Field.inv_mul]
  grind

/-- The common modulus m can be any positive common multiple, in particular lcm(d₁,d₂). -/
theorem trackF_F13 {d₁ d₂ m ℓ} (E : AdditivePhase (m*ℓ) R)
    (X : DirichletChar d₁ R) (Y : DirichletChar d₂ R) (hx : d₁ ∣ m) (hy : d₂ ∣ m)
    (hc : m.Coprime ℓ) (hs : Squarefree ℓ) (N : Int) :
    let A := E.restrict ℓ m (Nat.mul_comm ..)
    let ξ := (X.induce m hx).product (Y.induce m hy)
    coefficient E (X.induce (m*ℓ) (Nat.dvd_trans hx (Nat.dvd_mul_right ..)))
      (Y.induce (m*ℓ) (Nat.dvd_trans hy (Nat.dvd_mul_right ..))) N =
      ramanujan (E.restrict m ℓ rfl) (-N) / (phi ℓ : R)^2 *
      (conductorEndpoint A X hx * conductorEndpoint A Y hy / (phi m : R)^2) * gauss A ξ (-N) := by
  dsimp only
  rw [← X.induce_trans hx (Nat.dvd_mul_right m ℓ),← Y.induce_trans hy (Nat.dvd_mul_right m ℓ),extend_coefficient _ _ _ hc hs]
  unfold coefficient gaussNumerator
  rw [tau_conductor,tau_conductor]
  simp only [Field.div_eq_mul_inv]
  grind

theorem trackF_F13_vanishing {d₁ d₂ m ℓ} (E : AdditivePhase (m*ℓ) R)
    (X : DirichletChar d₁ R) (Y : DirichletChar d₂ R) (hx : d₁ ∣ m) (hy : d₂ ∣ m)
    (bad : ¬ Squarefree ℓ ∨ ¬ m.Coprime ℓ) (N : Int) :
    coefficient E (X.induce (m*ℓ) (Nat.dvd_trans hx (Nat.dvd_mul_right ..)))
      (Y.induce (m*ℓ) (Nat.dvd_trans hy (Nat.dvd_mul_right ..))) N = 0 := by
  simp only [coefficient,gaussNumerator,bad_conductor_endpoint E X hx bad,Semiring.zero_mul,Field.div_eq_mul_inv]

theorem trackF_principal_vanishing {q} (E : AdditivePhase q R) (Y : DirichletChar q R)
    (hs : ¬ Squarefree q) (N : Int) : coefficient E (.principal q) Y N = 0 := by
  simp only [coefficient,gaussNumerator,bar_principal,tau_principal,muR,moebius_not_squarefree E.positive hs,
    Ring.intCast_zero,Semiring.zero_mul,Field.div_eq_mul_inv]

/-- F4, derived from the original coefficient with its principal endpoint. -/
theorem trackF_F4 {d ℓ} (E : AdditivePhase (d*ℓ) R) (X : DirichletChar d R)
    (hp : Primitive X) (hs : Squarefree (d*ℓ)) (N : Int) :
    coefficient E (.principal (d*ℓ)) (X.induce (d*ℓ) (Nat.dvd_mul_right ..)) N =
      muR d * (d : R) * X.bar.val N / (phi d : R)^2 *
      (ramanujan (E.restrict d ℓ rfl) (-N) / (phi ℓ : R)^2) := by
  obtain ⟨hℓ,hc⟩ := squarefree_factors hs
  let A := E.restrict ℓ d (Nat.mul_comm ..)
  have hx := primitive_tau_product A X hp
  have hsign := X.value_bar (a := -1) (by simp [UnitAt])
  rw [← induce_principal (m := d) (Nat.dvd_mul_right d ℓ),
    extend_coefficient _ _ _ hc hℓ]
  unfold coefficient gaussNumerator
  rw [bar_principal,tau_principal,principal_product,primitive_gauss_twist _ X hp]
  have he : X.bar.val (-N) = X.bar.val (-1) * X.bar.val N := by rw [← X.bar.mul,Int.neg_one_mul]
  rw [he]
  dsimp only [A] at hx
  simp only [Field.div_eq_mul_inv]
  grind

end Field
end TrackQ
