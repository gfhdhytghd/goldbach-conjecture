import ChenSubTenGRH.SieveRun
import ChenSubTenGRH.RationalAnalysis

namespace ChenSubTenGRH

/-- No truncation error when the order covers the full prefix. -/
theorem full_prefix (ps : List α) (g : α → Rat) (k : Nat) (hk : ps.length ≤ k) :
    partialSum g ps k = avoid g ps := by
  induction ps generalizing k with
  | nil => rfl
  | cons p ps ih =>
    cases k with
    | zero => simp at hk
    | succ k =>
      have h : ps.length ≤ k := by simpa using hk
      change partialSum g ps (k+1) - g p * partialSum g ps k = (1-g p)*avoid g ps
      rw [ih _ (by omega),ih _ h]
      grind

/-- Exact prefix removal only sums errors over divisors, with coefficient one. -/
theorem exact_prefix_transfer (ps : List ι) (xs : List α) (w : α → Rat)
    (v : α → ι → Rat) (g : ι → Rat) (M : Rat) (err : List ι → Rat)
    (h : ∀ s, Within (total xs (fun x => w x * mass (v x) s)) (M*mass g s) (err s)) :
    Within (total xs (fun x => w x * avoid (v x) ps)) (M*avoid g ps)
      (envelope ps ps.length err) := by
  have cmp := ie_compare ps ps.length _ _ _ h
  simpa only [ie_observed,ie_product,full_prefix _ _ _ (Nat.le_refl _)] using cmp

namespace SieveRun

def valAt (n p : Nat) := indicator (hit p n)
def midWeight (s : SieveRun) (n : Nat) := s.w n * avoid (valAt n) s.middle
def auxAt (s : SieveRun) (m d : Nat) :=
  total s.rows (fun n => s.weightAt d n * partialSum (valAt n) s.small m)
def auxSift (s : SieveRun) (m : Nat) :=
  total s.rows (fun n => s.midWeight n * partialSum (valAt n) s.small m)
def diffAt (s : SieveRun) (m d : Nat) := s.auxAt (m+1) d - s.auxAt m d
def diffSift (s : SieveRun) (m : Nat) := s.auxSift (m+1) - s.auxSift m

def residual (s : SieveRun) (obs : Nat → Rat) :=
  total s.moduli fun d => distance (obs d) (obs 1*s.dens d)

/-- BJS on the nonnegative even truncation. -/
def upperEven (s : SieveRun) (m : Nat) :=
  s.auxSift m ≤ s.auxAt m 1*s.multiplier+s.residual (s.auxAt m)
def lowerEven (s : SieveRun) (m : Nat) :=
  s.auxAt m 1*s.multiplier-s.residual (s.auxAt m) ≤ s.auxSift m
/-- The adjacent difference is a second nonnegative sequence. -/
def upperDifference (s : SieveRun) (odd : Nat) (c : Rat) :=
  s.diffSift odd ≤ s.diffAt odd 1*c+s.residual (s.diffAt odd)

private theorem hit_unit (n p : Nat) : 0 ≤ valAt n p ∧ valAt n p ≤ 1 := by
  unfold valAt
  cases hit p n <;> decide

theorem auxiliary_positive (ps : List Nat) (k n : Nat) :
    0 ≤ partialSum (valAt n) ps (2*k+2) ∧
    0 ≤ partialSum (valAt n) ps (2*k+2) - partialSum (valAt n) ps (2*k+1) := by
  have hv := (avoid_unit ps _ (fun p _ => hit_unit n p)).1
  have hu := (product_bonferroni ps _ (fun p _ => hit_unit n p) (k+1)).1
  have hl := (product_bonferroni ps _ (fun p _ => hit_unit n p) k).2
  change avoid _ ps ≤ partialSum _ ps (2*k+2) at hu
  grind

private theorem bracket (s : SieveRun) (k : Nat) (hw : ∀ n ∈ s.rows, 0 ≤ s.w n) :
    s.auxSift (2*k+1) ≤ s.sifted ∧ s.sifted ≤ s.auxSift (2*k+2) := by
  have hp (n : Nat) (hn : n ∈ s.rows) : 0 ≤ s.midWeight n :=
    Rat.mul_nonneg (hw n hn) (avoid_unit s.middle _ (fun p _ => hit_unit n p)).1
  have h := weighted_bonferroni s.rows s.small hit s.midWeight hp k
  have eq : total s.rows (fun n => s.midWeight n * avoid (valAt n) s.small) = s.sifted := by
    unfold midWeight sifted valAt
    congr 1
    funext n
    grind
  rw [← eq]
  exact h

private theorem aux_model (s : SieveRun) (m d : Nat) :
    Within (s.auxAt m d) ((s.modelMass*s.dens d)*partialSum s.dens s.small m)
      (s.localError m d) := by
  have h (ps : List Nat) := distance_le.mp (Rat.le_refl (a := s.rawError d ps))
  have cmp := ie_compare s.small m _ _ _ h
  simp only [ie_observed,ie_product] at cmp
  exact cmp

private theorem recenter (s : SieveRun) (m : Nat) (L B : Rat) (hL : 2 ≤ L)
    (ok : s.Valid L B) (obs : Nat → Rat) (sieved V c mult : Rat)
    (hc : 0 ≤ c) (hm : 0 ≤ mult ∧ mult ≤ 5)
    (bounds : ∀ d, Within (obs d) ((s.modelMass*s.dens d)*V) (c*s.localError m d)) :
    (sieved ≤ obs 1*mult+s.residual obs →
        sieved ≤ s.modelMass*V*mult+10*L*(c*s.errorSum m)) ∧
    (obs 1*mult-s.residual obs ≤ sieved →
        s.modelMass*V*mult-10*L*(c*s.errorSum m) ≤ sieved) := by
  have h₁ := bounds 1
  rw [ok.densityOne,Rat.mul_one] at h₁
  have he := total_nonneg s.moduli _ (fun d _ => local_nonneg s m d)
  have one := Rat.mul_le_mul_of_nonneg_left (member_le_total ok.oneMem _ (local_nonneg s m)) hc
  have raw := truncated_presieve_transfer s.moduli s.dens obs (fun d => c*s.localError m d)
    L s.modelMass 0 V (obs 1) (c*s.localError m 1) (c*s.errorSum m) mult sieved hL
    ok.model (by decide) (Rat.mul_nonneg hc he) ok.middleDensity ok.middleMass
    (by simpa only [Rat.mul_zero,Rat.zero_add] using h₁) (fun d _ => by simpa only [Rat.mul_zero,Rat.zero_add] using bounds d) one
    (by rw [total_scale]; exact Rat.le_refl) hm
  simpa only [Rat.mul_zero,Rat.zero_add,residual] using raw

/-- The factorial error now multiplies a sifted model term. Only original
    intersection errors pay the recentering factor 10 L. -/
theorem positive_transfer (s : SieveRun) (k : Nat) (L B invFloor : Rat)
    (hL : 2 ≤ L) (ok : s.Valid L B) (hfloor : 1 ≤ invFloor*avoid s.dens s.small) :
    let m := 2*k+2
    let tau := invFloor*(B^m/fac m)
    (s.upperEven m → s.sifted ≤ (1+tau)*s.mainTerm+10*L*s.errorSum m) ∧
    (∀ cap, 0 ≤ cap ∧ cap ≤ 5 → s.lowerEven m → s.upperDifference (2*k+1) cap →
      s.mainTerm-tau*(s.modelMass*avoid s.dens s.small*cap)-30*L*s.errorSum m ≤ s.sifted) := by
  let m := 2*k+2
  let odd := 2*k+1
  let V := avoid s.dens s.small
  let U := partialSum s.dens s.small m
  let D := U-partialSum s.dens s.small odd
  let delta := B^m/fac m
  have small₀ := total_nonneg s.small _ (fun i h => (ok.smallUnit i h).1)
  have pd := Rat.mul_le_mul_of_nonneg_right (pow_mono small₀ ok.smallMass m)
    (Rat.le_of_lt (Rat.inv_pos.mpr (fac_pos m)))
  have gap : D ≤ delta := Rat.le_trans
    (even_truncation_gap s.small s.dens (fun i h => (ok.smallUnit i h).1) k) pd
  have low : V ≤ U := (product_bonferroni s.small s.dens ok.smallUnit (k+1)).1
  have oddLow : partialSum s.dens s.small odd ≤ V := (product_bonferroni _ _ ok.smallUnit k).2
  have hdpos : 0 ≤ delta := Rat.mul_nonneg
    (Rat.pow_nonneg (Rat.le_trans small₀ ok.smallMass)) (Rat.le_of_lt (Rat.inv_pos.mpr (fac_pos m)))
  have rel := Rat.mul_le_mul_of_nonneg_right hfloor hdpos
  change 1*delta ≤ invFloor*V*delta at rel
  have drel : D ≤ (invFloor*delta)*V := by grind
  have urel : U ≤ (1+invFloor*delta)*V := by dsimp only [D] at gap; grind
  have ⟨ho,he⟩ := bracket s k ok.weights
  have even := recenter s m L B hL ok (s.auxAt m) (s.auxSift m) U 1 s.multiplier
    (by decide) ok.multiplierRange (fun d => by simpa only [Rat.one_mul] using aux_model s m d)
  have coef := Rat.mul_nonneg ok.model ok.multiplierRange.1
  constructor
  · intro upper
    have h := even.1 upper
    have cmp := Rat.mul_le_mul_of_nonneg_left urel coef
    unfold mainTerm
    change s.sifted ≤ (1+invFloor*delta)*(s.modelMass*V*s.multiplier)+10*L*s.errorSum m
    change _ ≤ s.auxSift m at he
    grind
  · intro cap cpos lower upper
    have err (d : Nat) : Within (s.diffAt odd d) ((s.modelMass*s.dens d)*D) (2*s.localError m d) := by
      obtain ⟨u₀,l₀⟩ := aux_model s odd d
      obtain ⟨u₁,l₁⟩ := aux_model s m d
      have inc := envelope_step s.small odd (s.rawError d) (fun ps => by
        unfold rawError distance; split <;> grind)
      change s.localError odd d ≤ s.localError m d at inc
      change Within (s.auxAt m d-s.auxAt odd d)
        ((s.modelMass*s.dens d)*(partialSum s.dens s.small m-partialSum s.dens s.small odd)) _
      constructor <;> grind
    have dif := (recenter s m L B hL ok (s.diffAt odd) (s.diffSift odd) D 2 cap
      (by decide) cpos err).1 upper
    have lc := even.2 lower
    have left := Rat.mul_le_mul_of_nonneg_left low coef
    have right := Rat.mul_le_mul_of_nonneg_left drel (Rat.mul_nonneg ok.model cpos.1)
    change s.auxSift m-s.auxSift odd ≤ _ at dif
    change s.auxSift odd ≤ _ at ho
    change s.modelMass*V*s.multiplier-(invFloor*delta)*(s.modelMass*V*cap)-30*L*s.errorSum m ≤ _
    grind

end SieveRun
end ChenSubTenGRH
