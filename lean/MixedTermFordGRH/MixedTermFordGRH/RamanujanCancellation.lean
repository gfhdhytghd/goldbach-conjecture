import MixedTermFordGRH.MixedArithmetic

namespace MixedTermFordGRH

def CopMult (f : Nat → Rat) := ∀ a b, 0 < a → 0 < b → Nat.Coprime a b → f (a*b) = f a*f b

noncomputable def convMu (g : Nat → Rat) (q : Nat) :=
  total (divisors q) (fun b => g b * mu (q/b))

private theorem conv_mul {g : Nat → Rat} (hg : CopMult g) : CopMult (convMu g) := by
  intro x y px py hc
  unfold convMu
  rw [divisor_product_sum hc px py, Rat.mul_comm, ← total_scale]
  apply total_congr
  intro a ha
  have ad := (mem_divisors px).mp ha
  have ap := Nat.pos_of_dvd_of_pos ad px
  simp only [Rat.mul_comm (total _ _) (g a * mu (x/a))]
  rw [← total_scale]
  apply total_congr
  intro b hb
  have bd := (mem_divisors py).mp hb
  have bp := Nat.pos_of_dvd_of_pos bd py
  have ca := Nat.Coprime.coprime_dvd_left ad (Nat.Coprime.coprime_dvd_right bd hc)
  have xd := Nat.div_dvd_of_dvd ad
  have yd := Nat.div_dvd_of_dvd bd
  have cb := Nat.Coprime.coprime_dvd_left xd (Nat.Coprime.coprime_dvd_right yd hc)
  have e : ((x/a)*(y/b))*(a*b) = x*y := by
    rw [Nat.mul_mul_mul_comm,Nat.div_mul_cancel ad,Nat.div_mul_cancel bd]
  have eq : (x*y)/(a*b) = (x/a)*(y/b) := by rw [← e,Nat.mul_div_cancel _ (Nat.mul_pos ap bp)]
  rw [eq,hg _ _ ap bp ca, mu_mul (Nat.pos_of_dvd_of_pos xd px) (Nat.pos_of_dvd_of_pos yd py) cb]
  grind

def hit (N b : Nat) : Rat := if b ∣ N then b else 0
noncomputable def density (N b : Nat) : Rat := if Nat.Coprime b N then 1/phi b else 0
noncomputable def mainFactor (N b : Nat) : Rat := b * density N b
noncomputable def ramanujan (q t : Nat) := convMu (hit t) q
noncomputable def leading (q : Nat) := mu q / phi q
noncomputable def divisorWeight (ℓ b : Nat) : Rat :=
  if Nat.Coprime b ℓ then mu b * (b : Rat) / phi b else 0

theorem divisorWeight_mul (ℓ a b : Nat) (hc : Nat.gcd a b = 1) :
    divisorWeight ℓ (a*b) = divisorWeight ℓ a * divisorWeight ℓ b := by
  by_cases ha : a = 0
  · subst a; simp [divisorWeight,Rat.div_def,Rat.zero_mul,Rat.mul_zero]
  by_cases hb : b = 0
  · subst b; simp [divisorWeight,Rat.div_def,Rat.mul_zero]
  have pa := Nat.pos_of_ne_zero ha
  have pb := Nat.pos_of_ne_zero hb
  by_cases x : Nat.Coprime a ℓ <;> by_cases y : Nat.Coprime b ℓ <;>
    simp [divisorWeight,Nat.coprime_mul_iff_left,x,y,mu_mul pa pb hc,phi_mul pa pb hc,
      Rat.natCast_mul,Rat.div_def,Rat.inv_mul_rev] <;> grind

/-- (F7) applied to the same arithmetic weight as the right side of (F5). -/
theorem F7_mobius (X z ℓ : Nat) (Φ : Nat → Nat → Rat) :
    total (upto X) (fun k => total (upto (X/k)) (fun b => divisorWeight ℓ b * Φ b k)) =
    total (upto X) (fun h => total (upto (X/h)) (fun k₀ =>
      total (upto (X/h/k₀)) (reallocatedWeight z (divisorWeight ℓ) Φ h k₀))) :=
  F7 X z _ (divisorWeight_mul ℓ) Φ

/-- The usual Ramanujan expansion with precisely the divisors of the gcd. -/
theorem ramanujan_gcd_expansion (q t : Nat) (hq : 0 < q) :
    ramanujan q t = total (divisors (Nat.gcd q t)) (fun b => (b : Rat)*mu (q/b)) := by
  rw [total_restrict (divisors_nodup _) (divisors_nodup q) (fun b => b ∣ t) (fun b => by
    rw [mem_divisors (Nat.gcd_pos_of_pos_left t hq),mem_divisors hq,Nat.dvd_gcd_iff])]
  unfold ramanujan convMu
  apply total_congr
  intro b _
  by_cases hb : b ∣ t <;> simp [hit,hb]

/-- Absolute value of the integer shift, on both sides of the center. -/
def shift (n N : Nat) := ((n : Int) - (N : Int)).natAbs

theorem dvd_shift_iff (n N b : Nat) : b ∣ shift n N ↔ n % b = N % b := by
  rw [shift, ← Int.ofNat_dvd_left, Int.dvd_iff_emod_eq_zero,
    ← Int.emod_eq_emod_iff_emod_sub_eq_zero, ← Int.natCast_emod, ← Int.natCast_emod]
  exact Int.ofNat_inj

private theorem hit_mul (N : Nat) : CopMult (hit N) := by
  intro a b _ _ hc
  have d : a*b ∣ N ↔ a ∣ N ∧ b ∣ N :=
    ⟨fun e => ⟨Nat.dvd_trans (Nat.dvd_mul_right ..) e,Nat.dvd_trans (Nat.dvd_mul_left ..) e⟩,
      fun ⟨e,d⟩ => hc.mul_dvd_of_dvd_of_dvd e d⟩
  by_cases x : a ∣ N <;> by_cases y : b ∣ N <;> simp [hit,d,x,y,Rat.natCast_mul]

private theorem main_mul (N : Nat) : CopMult (mainFactor N) := by
  intro a b ha hb hc
  by_cases x : Nat.Coprime a N <;> by_cases y : Nat.Coprime b N <;>
    simp [mainFactor,density,Nat.coprime_mul_iff_left,x,y,phi_mul ha hb hc,
      Rat.div_def,Rat.inv_mul_rev,Rat.natCast_mul] <;> grind

private theorem leading_mul : CopMult leading := by
  intro a b pa pb hc
  simp only [leading,mu_mul pa pb hc,phi_mul pa pb hc,Rat.div_def,Rat.inv_mul_rev]
  grind

private theorem conv_prime (g : Nat → Rat) (g₁ : g 1 = 1) (hp : Prime p) :
    convMu g p = g p - 1 := by
  rw [convMu,total_perm (divisors_prime hp)]
  simp only [total_cons,total_nil,Nat.div_one,Nat.div_self (show 0 < p by have := hp.1; omega),
    mu_one,mu_prime hp,g₁]
  grind

private theorem local_prime (N : Nat) (hp : Prime p) :
    leading p * convMu (mainFactor N) p = (leading p)^2 * ramanujan p N := by
  have pos : (1 : Rat) < p := Rat.natCast_lt_natCast.mpr hp.1
  have neq : (p : Rat)-1 ≠ 0 := by grind
  have inv := Rat.mul_inv_cancel ((p : Rat)-1) neq
  have g₁ : mainFactor N 1 = 1 := by simp [mainFactor,density,phi_one]; grind
  have i₁ : hit N 1 = 1 := by simp [hit]
  rw [ramanujan,conv_prime _ g₁ hp,conv_prime _ i₁ hp]
  by_cases d : p ∣ N
  · have nc : ¬Nat.Coprime p N := fun h => (show p ≠ 1 by have := hp.1; omega) (h.eq_one_of_dvd d)
    simp only [leading,mu_prime hp,phi_prime hp,mainFactor,density,nc,hit,d,
      ite_true,ite_false,Rat.div_def]
    grind
  · have hcop : Nat.gcd p N = 1 := hp.coprime_of_not_dvd d
    simp only [leading,mu_prime hp,phi_prime hp,mainFactor,density,ite_eq_left (show Nat.Coprime p N from hcop),
      hit,d,ite_false,Rat.div_def]
    grind

/-- Both rational Euler products use the arithmetic functions on ordinary naturals.
    A repeated prime in q annihilates the prefactor on both sides. -/
theorem local_euler_identity (q N : Nat) (hq : 0 < q) :
    leading q * convMu (mainFactor N) q = (leading q)^2 * ramanujan q N := by
  obtain ⟨ps,e,hh⟩ := exists_prime_factor_list q hq
  subst q
  induction ps with
  | nil =>
    have div1 : divisors 1 = [1] := by decide
    simp [List.prod_nil,leading,phi_one,mu_one,convMu,ramanujan,div1,hit,mainFactor,density]
    grind
  | cons p ps ih =>
    have hp := hh p (by simp)
    have pp : 0 < p := by have := hp.1; omega
    have pq : 0 < ps.prod := by
      cases h : ps.prod <;> simp_all
    have ht := ih (fun v hv => hh v (by simp [hv])) pq
    simp only [List.prod_cons]
    by_cases hc : Nat.Coprime p ps.prod
    · have eq := local_prime N hp
      rw [leading_mul _ _ pp pq hc,conv_mul (main_mul N) _ _ pp pq hc,
        ramanujan,conv_mul (hit_mul N) _ _ pp pq hc]
      change _ = _ * (ramanujan p N * ramanujan ps.prod N)
      calc
        _ = (leading p * convMu (mainFactor N) p) *
              (leading ps.prod * convMu (mainFactor N) ps.prod) := by grind
        _ = _ := by rw [eq,ht]; grind
    · simp [leading,mu_zero_of_overlap pp pq hc,Rat.div_def]; grind

noncomputable def errorTerm (rows : List Nat) (A : Nat → Rat) (M : Rat) (N b : Nat) :=
  total rows (fun n => if n % b = N % b then A n else 0) - M*density N b

/-- Mass M represents N times the integral of the weight. Both the signed integer shift and the residue-class test apply to arbitrary rows. -/
theorem centered_ramanujan (q N : Nat) (hq : 0 < q) (rows : List Nat)
    (A : Nat → Rat) (M : Rat) :
    leading q * (total rows (fun n => A n * ramanujan q (shift n N))) -
        M * (leading q)^2 * ramanujan q N =
    total (divisors q) (fun b => leading q * ((b : Rat)*mu (q/b)) * errorTerm rows A M N b) := by
  have weighted : total rows (fun n => A n * ramanujan q (shift n N)) =
      total (divisors q) (fun b => ((b : Rat)*mu (q/b)) *
        total rows (fun n => if n % b = N % b then A n else 0)) := by
    calc
      _ = total rows (fun n => total (divisors q)
          (fun b => A n*(hit (shift n N) b*mu (q/b)))) := by
            apply total_congr; intro n _; exact (total_scale ..).symm
      _ = _ := by
        rw [total_swap]
        apply total_congr; intro b _; rw [← total_scale]
        apply total_congr; intro n _
        by_cases h : n % b = N % b <;> simp [hit,dvd_shift_iff,h] <;> grind
  rw [weighted,Rat.mul_assoc M,← local_euler_identity q N hq]
  unfold convMu
  have lin := total_linear (divisors q)
    (fun b => ((b : Rat)*mu (q/b))*total rows (fun n => if n % b = N % b then A n else 0))
    (fun b => mainFactor N b * mu (q/b)) (leading q) (-(M*leading q))
  calc
    _ = _ := (show _ = total _ _ from (by rw [lin]; grind))
    _ = _ := by apply total_congr; intro b _; unfold errorTerm mainFactor; grind

private theorem cofactor_weight (b ℓ : Nat) (bp : 0 < b) (lp : 0 < ℓ) :
    leading (b*ℓ) * ((b : Rat)*mu ℓ) =
      (mu ℓ)^2 / phi ℓ * (if Nat.Coprime b ℓ then mu b * (b : Rat)/phi b else 0) := by
  by_cases hc : Nat.Coprime b ℓ
  · simp [leading,mu_mul bp lp hc,phi_mul bp lp hc,Rat.div_def,Rat.inv_mul_rev]; grind
  · simp [leading,mu_zero_of_overlap bp lp hc,hc,Rat.div_def]

/-- Exact finite (F5) for the centered θ projection, with an arbitrary
    q-dependent row weight and integral mass. The sign is [P,P]−[P,D]. -/
theorem F5 (Q N : Nat) (rows : List Nat) (A : Nat → Nat → Rat) (M : Nat → Rat) (c : Rat) :
    c * total (upto Q) (fun q => M q*(leading q)^2*ramanujan q N -
      leading q * total rows (fun n => A q n*ramanujan q (shift n N))) =
    -c * total (upto Q) (fun ℓ => (mu ℓ)^2/phi ℓ *
      total (upto (Q/ℓ)) (fun b => if Nat.Coprime b ℓ then
        mu b*(b : Rat)/phi b * errorTerm rows (A (b*ℓ)) (M (b*ℓ)) N b else 0)) := by
  let F := fun ℓ b => (mu ℓ)^2/phi ℓ *
    (if Nat.Coprime b ℓ then mu b*(b : Rat)/phi b *
      errorTerm rows (A (b*ℓ)) (M (b*ℓ)) N b else 0)
  have row (q : Nat) (hq : q ∈ upto Q) :
      M q*(leading q)^2*ramanujan q N - leading q * total rows (fun n => A q n*ramanujan q (shift n N)) =
        (-1)*total (divisors q) (fun b => F (q/b) b) := by
    have qp := (mem_upto.mp hq).1
    have ctr := centered_ramanujan q N qp rows (A q) (M q)
    have eq : total (divisors q) (fun b => F (q/b) b) = total (divisors q)
        (fun b => leading q*((b : Rat)*mu (q/b))*errorTerm rows (A q) (M q) N b) := by
      apply total_congr (g := fun b : Nat => leading q*((b : Rat)*mu (q/b))*errorTerm rows (A q) (M q) N b)
      intro b hb
      have bd := (mem_divisors qp).mp hb
      have e := Nat.mul_div_cancel' bd
      have cof := cofactor_weight b (q/b) (Nat.pos_of_dvd_of_pos bd qp)
        (Nat.pos_of_dvd_of_pos (Nat.div_dvd_of_dvd bd) qp)
      rw [e] at cof
      dsimp [F]; rw [e,cof]
      split <;> grind
    rw [eq]; grind
  rw [total_congr row,total_scale,hyperbola_sum]
  have factor (ℓ : Nat) : total (upto (Q/ℓ)) (F ℓ) = (mu ℓ)^2/phi ℓ *
      total (upto (Q/ℓ)) (fun b => if Nat.Coprime b ℓ then mu b*(b : Rat)/phi b *
        errorTerm rows (A (b*ℓ)) (M (b*ℓ)) N b else 0) := total_scale ..
  simp only [factor]
  grind

end MixedTermFordGRH
