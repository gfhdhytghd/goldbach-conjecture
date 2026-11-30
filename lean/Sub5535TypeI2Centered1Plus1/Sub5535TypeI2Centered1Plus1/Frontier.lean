import Sub5535TypeI2Centered1Plus1.FrontierData
import Sub5535TypeI2Centered1Plus1.PowerWindows

import Init.Data.Nat.Sqrt.Lemmas

set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace AN3Sieve.Frontier
def rootCharge : Nat := (blocks.map charges).sum

def checkAllChunks : Nat → Nat → List (List Tile) → Bool
  | cursor, remaining, [] => cursor==rootWidth*rootWidth && 0<remaining
  | cursor, remaining, group::rest =>
    checkTiles cursor group && charges group≤remaining &&
    checkAllChunks (cursor+span group) (remaining-charges group) rest

theorem check_sound {cursor remaining : Nat} {bs : List (List Tile)}
    (ok : checkAllChunks cursor remaining bs=true) : (bs.map charges).sum<remaining := by
  induction bs generalizing cursor remaining with
  | nil => simpa [checkAllChunks] using (Bool.and_eq_true_iff.mp ok).2
  | cons g gs ih =>
    simp only [checkAllChunks,Bool.and_eq_true,decide_eq_true_eq] at ok
    have tail := ih ok.2
    simp only [List.map_cons,List.sum_cons]
    omega

theorem cert_ok : checkAllChunks 0 unit blocks=true := rfl
theorem root_exact : rootCharge=981631924764 := rfl
theorem root_less : rootCharge<1000000000000 := check_sound cert_ok
theorem cutoff_edge (s : Nat) : z+scale<2*s ↔ 33109≤s := by
  change 6216+60000<2*s ↔ 33109≤s
  omega

def fullReplay := blocks.all (fun group => group.all Tile.good)
theorem repriced_root (ok : fullReplay=true) : totalBlocks blocks=some rootCharge :=
  totalBlocks_checked ok
theorem sample_tile_price : tile0.reprice=some 23519429 := rfl
theorem fullReplay_sound (h : fullReplay=true) {b : List Tile} (hb : b∈blocks)
    {t : Tile} (ht : t∈b) : ∃ plan, t.plan=some plan ∧ cost t.a t.b t.width plan=some t.charge := by
  apply Tile.good_sound
  exact List.all_eq_true.mp (List.all_eq_true.mp h b hb) t ht
end AN3Sieve.Frontier

namespace AN3Sieve.FrontierMinorant
open AN3Sieve
def exponentIndex (x p : Nat) : Nat :=
  (((List.range (AN3Sieve.Frontier.scale+1)).reverse).find? fun j => x^j ≤ p^AN3Sieve.Frontier.scale).getD 0

def sieveCut (x : Nat) : Nat :=
  ((List.range (x+2)).find? fun k => x^AN3Sieve.Frontier.z ≤ k^AN3Sieve.Frontier.scale).getD (x+1)

def leastPrime (n : Nat) : Nat :=
  ((List.range (n+1)).find? fun p => decide (Prime p ∧ p ∣ n)).getD n

def slabTag (index pos : Nat) : AN3Sieve.Frontier.Steps → Nat
  | [] => 0
  | (stop,tag)::rest =>
    if index < stop then (if pos ≤ index then tag else 0)
    else slabTag index stop rest

def locate (pi qi a b w : Nat) : AN3Sieve.Frontier.Cover → Nat × AN3Sieve.Frontier.Cover
  | .fork sw nw se ne =>
    let h := w/2
    if pi < a+h then
      if qi < b+h then locate pi qi a b h sw else locate pi qi a (b+h) h nw
    else if qi < b+h then locate pi qi (a+h) b h se else locate pi qi (a+h) (b+h) h ne
  | leaf => (b,leaf)

def selected (x p q : Nat) : Nat × AN3Sieve.Frontier.Cover :=
  let pi := exponentIndex x p
  let qi := exponentIndex x q
  if AN3Sieve.Frontier.z ≤ pi && pi < AN3Sieve.Frontier.z+AN3Sieve.Frontier.rootWidth && AN3Sieve.Frontier.z ≤ qi && qi < AN3Sieve.Frontier.z+AN3Sieve.Frontier.rootWidth then
    match AN3Sieve.Frontier.blocks.flatten.find? (fun t =>
      t.a≤pi && pi<t.a+t.width && t.b≤qi && qi<t.b+t.width) with
    | none => (0,.plain)
    | some t => locate pi qi t.a t.b t.width (t.plan.getD .plain)
  else (0,.plain)

def properComposite (n : Nat) : Bool := 2 ≤ n && !decide (Prime n)

def deepFactors (x h : Nat) : List AN3Sieve.Frontier.Box → Bool
  | [] => decide (2≤h)
  | b::bs =>
      let r := leastPrime h
      let i := exponentIndex x r
      properComposite h && b.lo≤i && i<b.hi && deepFactors x (h/r) bs

def shallowKeep (x h b : Nat) (steps : AN3Sieve.Frontier.Steps) : Bool :=
  let r := leastPrime h
  let tag := slabTag (exponentIndex x r) b steps
  properComposite h && 1<tag && (tag<16384 || properComposite (h/r))

def containsPrime (x p : Nat) (b : AN3Sieve.Frontier.Box) : Bool :=
  let i := exponentIndex x p
  b.lo ≤ i && i < b.hi

def expandedKeep (x h r v : Nat) (box : AN3Sieve.Frontier.DeepBox) : Bool :=
  match box.inner with
  | a::b::more => containsPrime x r a && containsPrime x v b && deepFactors x (h/r/v) more
  | _ => false

def recovery (x z q h : Nat) (entry : Nat × AN3Sieve.Frontier.Cover) : Int :=
  match entry.2 with
  | .direct _ => sift q h
  | .expand _ _ tail boxes =>
    twoStep z q h fun r v =>
      if 0 < slabTag (exponentIndex x r) AN3Sieve.Frontier.z tail || boxes.any (expandedKeep x h r v) then sift v (h/r/v) else 0
  | .recover steps =>
    if shallowKeep x h entry.1 steps then sift q h else 0
  | .boost steps boxes =>
    if (steps.any fun ss => shallowKeep x h entry.1 ss) || boxes.any (fun v => deepFactors x h v.inner)
    then sift q h else 0
  | _ => 0

private theorem sift_nonnegative (z n : Nat) : 0 ≤ sift z n := by
  unfold sift
  split <;> decide

theorem recovery_le {x z q h : Nat} (hz : z ≤ q) (entry : Nat × AN3Sieve.Frontier.Cover) :
    recovery x z q h entry ≤ sift q h := by
  obtain ⟨b,leaf⟩ := entry
  cases leaf <;> simp only [recovery]
  all_goals first
    | exact Int.le_refl _
    | exact sift_nonnegative _ _
    | (split <;> first | exact Int.le_refl _ | exact sift_nonnegative _ _)
    | (apply twoStep_minorant hz; intros; split <;> first | exact Int.le_refl _ | exact sift_nonnegative _ _)

def weight (x n : Nat) : Int :=
  let z := sieveCut x
  let y := x.sqrt+1
  if z ≤ y ∧ 2 ≤ y ∧ y ≤ n ∧ n ≤ x then
    twoStep z y n (fun p q => recovery x z q (n/p/q) (selected x p q))
  else 0

theorem weight_le_prime (x n : Nat) : weight x n ≤ primeIndicator n := by
  dsimp only [weight]
  split
  next h =>
    have eq : primeIndicator n = sift (x.sqrt+1) n := by
      simp only [primeIndicator,sift,prime_iff_rough_below_square h.2.1 h.2.2.1
        (Nat.lt_of_le_of_lt h.2.2.2 (Nat.lt_succ_sqrt x))]
    rw [eq]
    apply twoStep_minorant h.1
    intro p q _ _ _ _ hq _ _ _
    exact recovery_le hq _
  next => simp [primeIndicator]; split <;> decide


end AN3Sieve.FrontierMinorant

namespace AN3FrontierTransfer
open AN3Transfer AN3Sieve Std Lean.Grind
attribute [local instance] Semiring.natCast Ring.intCast
variable {K : Type} [Field K] [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]
def physical (x : Nat) (mult : K) (n : Nat) := mult*((FrontierMinorant.weight x n : Int):K)
def coefficient : K := (((Frontier.unit-Frontier.rootCharge : Nat):K)/(((2:Nat):K)*(Frontier.unit:K)))
theorem coefficient_positive : 0<(coefficient:K) := by
  unfold coefficient
  rw [Field.div_eq_mul_inv]
  exact OrderedRing.mul_pos (OrderedRing.pos_natCast_of_pos (R:=K) _ (Nat.sub_pos_of_lt Frontier.root_less))
    (Field.IsOrdered.inv_pos_iff.mpr (OrderedRing.mul_pos
      (OrderedRing.pos_natCast_of_pos (R:=K) 2 (by decide))
      (OrderedRing.pos_natCast_of_pos (R:=K) Frontier.unit (by decide))))
theorem physical_minorant (x q : Nat) (mult : K) (w : Nat→K) (nn : 0≤mult)
    (bound : Prime q → mult≤w q) : physical x mult q≤primeWeight w q := by
  have wt := FrontierMinorant.weight_le_prime x q
  by_cases prime : Prime q
  · simp only [primeIndicator,prime,↓reduceIte] at wt
    have nonneg := OrderedRing.nonneg_intCast_of_nonneg (R:=K) (1-FrontierMinorant.weight x q) (by omega)
    rw [Ring.intCast_sub,Ring.intCast_one] at nonneg
    have upper := OrderedRing.mul_le_mul_of_nonneg_left (show ((FrontierMinorant.weight x q : Int):K)≤1 by grind) nn
    simp only [physical,primeWeight,prime,↓reduceIte]
    rw [Semiring.mul_one] at upper
    exact Std.le_trans upper (bound prime)
  · simp only [primeIndicator,prime,↓reduceIte] at wt
    have nz := OrderedRing.nonpos_intCast_of_nonpos (R:=K) _ wt
    have upper := OrderedRing.mul_le_mul_of_nonneg_left nz nn
    simpa only [physical,primeWeight,prime,↓reduceIte,Semiring.mul_zero] using upper

theorem centered_power_windows {n d : Nat}
    (estimates : measuredAt AN3FrontierData.numerator 60000 n d (coefficient:K) physical) :
    centeredAt AN3FrontierData.numerator 60000 n d :=
  almost_all_from_measured_at (Std.le_of_lt coefficient_positive) estimates
    (fun _ _ height mult w nn floorBound q hq => physical_minorant height q mult w nn (floorBound q hq))
end AN3FrontierTransfer
