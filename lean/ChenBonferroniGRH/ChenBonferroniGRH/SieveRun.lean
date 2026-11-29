import ChenBonferroniGRH.Bonferroni

namespace ChenBonferroniGRH

/-- One positive finite weighted sequence in BJS Theorem 6. The entries, the
    two prime lists and the middle-prime moduli are finite mathematical data. -/
structure SieveRun where
  rows : List Nat
  w : Nat → Rat
  small : List Nat
  middle : List Nat
  moduli : List Nat
  dens : Nat → Rat
  modelMass : Rat
  multiplier : Rat

namespace SieveRun

def hit (p n : Nat) := decide (p ∣ n)
def weightAt (s : SieveRun) (d n : Nat) : Rat := if d ∣ n then s.w n else 0
def star (s : SieveRun) (d : Nat) := total s.rows fun n =>
  s.weightAt d n * avoid (fun p => indicator (hit p n)) s.small
def sifted (s : SieveRun) := total s.rows fun n =>
  s.w n * avoid (fun p => indicator (hit p n)) s.small * avoid (fun p => indicator (hit p n)) s.middle
def rawError (s : SieveRun) (d : Nat) (ps : List Nat) :=
  distance (total s.rows fun n => s.weightAt d n * mass (fun p => indicator (hit p n)) ps)
    ((s.modelMass*s.dens d)*mass s.dens ps)
def localError (s : SieveRun) (m d : Nat) := envelope s.small m (s.rawError d)
def errorSum (s : SieveRun) (m : Nat) := total s.moduli (s.localError m)
def middleError (s : SieveRun) := total s.moduli fun d => distance (s.star d) (s.star 1*s.dens d)
def mainTerm (s : SieveRun) := s.modelMass*avoid s.dens s.small*s.multiplier
def cost (s : SieveRun) (m : Nat) (L delta : Rat) := 10*L*(s.modelMass*delta+s.errorSum m)

def Lower (s : SieveRun) := s.star 1*s.multiplier-s.middleError ≤ s.sifted
def Upper (s : SieveRun) := s.sifted ≤ s.star 1*s.multiplier+s.middleError

structure Valid (s : SieveRun) (L massBound : Rat) : Prop where
  weights : ∀ n ∈ s.rows, 0 ≤ s.w n
  model : 0 ≤ s.modelMass
  densityOne : s.dens 1 = 1
  smallUnit : ∀ p ∈ s.small, 0 ≤ s.dens p ∧ s.dens p ≤ 1
  smallMass : total s.small s.dens ≤ massBound
  middleDensity : ∀ d ∈ s.moduli, 0 ≤ s.dens d
  middleMass : total s.moduli s.dens ≤ 3*L
  oneMem : 1 ∈ s.moduli
  multiplierRange : 0 ≤ s.multiplier ∧ s.multiplier ≤ 5

private theorem envelope_nonneg (xs : List α) (m : Nat) (f : List α → Rat) (hf : ∀ t, 0 ≤ f t) :
    0 ≤ envelope xs m f := by
  induction xs generalizing m f with
  | nil => exact hf []
  | cons x xs ih =>
    cases m with
    | zero => exact hf []
    | succ m =>
      have := ih (m+1) f hf
      have := ih m _ (fun t => hf (x::t))
      simp only [envelope]
      grind

private theorem local_nonneg (s : SieveRun) (m d : Nat) : 0 ≤ s.localError m d := by
  apply envelope_nonneg
  intro t
  unfold rawError distance
  split <;> grind

private theorem member_le_total {a : α} {xs : List α} (ha : a ∈ xs) (f : α → Rat)
    (hf : ∀ b, 0 ≤ f b) : f a ≤ total xs f := by
  induction xs with
  | nil => simp at ha
  | cons x xs ih =>
    rcases List.mem_cons.mp ha with eq | mem
    · subst x
      have := total_nonneg xs f (fun i _ => hf i)
      simp only [total]
      grind
    · have := ih mem
      have := hf x
      simp only [total]
      grind

theorem pow_mono {x y : Rat} (hx : 0 ≤ x) (h : x ≤ y) (k : Nat) : x^k ≤ y^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have a := Rat.mul_le_mul_of_nonneg_right ih hx
    have b := Rat.mul_le_mul_of_nonneg_left h (Rat.pow_nonneg (n := k) (show 0 ≤ y by grind))
    simp only [Rat.pow_succ]
    grind

/-- Raw intersection errors enter before either sieve. No estimate for the
    pre-sieved discrepancy is a field of Valid. -/
theorem apply_transfer (s : SieveRun) (k : Nat) (L massBound : Rat) (hL : 2 ≤ L)
    (v : s.Valid L massBound) :
    let m := 2*k+2
    let delta := massBound^m / fac m
    (s.Lower → s.mainTerm - s.cost m L delta ≤ s.sifted) ∧
    (s.Upper → s.sifted ≤ s.mainTerm + s.cost m L delta) := by
  let m := 2*k+2
  let delta := massBound^m/fac m
  have hsum := total_nonneg s.small s.dens (fun i h => (v.smallUnit i h).1)
  have hpos : 0 ≤ massBound := Rat.le_trans hsum v.smallMass
  have hinv := Rat.le_of_lt (Rat.inv_pos.mpr (fac_pos m))
  have hδ : 0 ≤ delta := Rat.mul_nonneg (Rat.pow_nonneg hpos) hinv
  have hpow := Rat.mul_le_mul_of_nonneg_right (pow_mono hsum v.smallMass m) hinv
  have localEstimate (d : Nat) (hd : 0 ≤ s.dens d) :
      Within (s.star d) (s.modelMass*s.dens d*avoid s.dens s.small)
        (s.modelMass*s.dens d*delta+s.localError m d) := by
    have hm := Rat.mul_nonneg v.model hd
    have hc := presieve_center s.small s.rows (s.weightAt d) hit s.dens _ (s.rawError d) k
      (fun n hn => by unfold weightAt; split <;> first | exact v.weights n hn | decide)
      v.smallUnit hm (fun ps => distance_le.mp Rat.le_refl)
    have hmore := Rat.mul_le_mul_of_nonneg_left hpow hm
    change Within (s.star d) _ (s.modelMass*s.dens d*((total s.small s.dens)^m/fac m)+s.localError m d) at hc
    obtain ⟨u,w⟩ := hc
    dsimp only [delta]
    constructor <;> grind
  have hbase := localEstimate 1 (by rw [v.densityOne]; decide)
  rw [v.densityOne,Rat.mul_one] at hbase
  have hE := total_nonneg s.moduli (s.localError m) (fun d _ => local_nonneg s m d)
  have h₁ := member_le_total v.oneMem (s.localError m) (local_nonneg s m)
  have result := truncated_presieve_transfer s.moduli s.dens s.star (s.localError m)
    L s.modelMass delta (avoid s.dens s.small) (s.star 1) (s.localError m 1) (s.errorSum m)
    s.multiplier s.sifted hL v.model hδ hE v.middleDensity v.middleMass hbase
    (fun d h => localEstimate d (v.middleDensity d h)) h₁ Rat.le_refl v.multiplierRange
  exact ⟨result.2,result.1⟩

end SieveRun
end ChenBonferroniGRH
