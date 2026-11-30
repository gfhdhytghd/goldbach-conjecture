import Sub7120ShortGoldbach1Plus1.Buchstab
import Sub7120ShortGoldbach1Plus1.Cubature

namespace Sub7120ShortGoldbach1Plus1
open Std Lean.Grind

def scaledWeight (Y z : Nat) (k : Rat) (n : Nat) : Rat :=
  if Y < n ∧ n ≤ 2*Y then k*(truncated z n : Rat) else 0

def genuineWeight (Y : Nat) (g : Nat → Rat) (n : Nat) : Rat :=
  if Y < n ∧ n ≤ 2*Y ∧ Prime n then g n else 0

theorem scaled_minorant {Y z n : Nat} {k : Rat} {g : Nat → Rat} (hk : 0 ≤ k)
    (interval : Y < n → n ≤ 2*Y → 2 ≤ n ∧ z ≤ n.sqrt+1 ∧ k ≤ g n) :
    scaledWeight Y z k n ≤ genuineWeight Y g n := by
  by_cases h : Y<n ∧ n≤2*Y
  · obtain ⟨hn,hz,hg⟩ := interval h.1 h.2
    have bound := Rat.intCast_le_intCast.mpr (truncated_le_prime hn hz)
    have scaled := OrderedRing.mul_le_mul_of_nonneg_left bound hk
    by_cases hp : Prime n
    · simp [scaledWeight,genuineWeight,h.1,h.2,hp,primeIndicator] at scaled ⊢
      grind
    · simpa [scaledWeight,genuineWeight,h.1,h.2,hp,primeIndicator] using scaled
  · unfold scaledWeight genuineWeight
    grind

theorem scaled_support {Y z n : Nat} {k : Rat} (h : ¬Rough z n) :
    scaledWeight Y z k n = 0 := by simp [scaledWeight,truncated_rough_support h]

theorem normalized_mean (s : List Nat) (b : Nat → Rat) (c Y : Rat)
    (hs : (s.map b).sum ≠ 0) :
    (s.map (fun n => (c*Y/(s.map b).sum)*b n)).sum = c*Y := by
  have factor (t : List Nat) (k : Rat) : (t.map (fun n => k*b n)).sum = k*(t.map b).sum := by
    induction t with
    | nil => simp
    | cons n ns ih => simp [ih]; grind
  rw [factor]
  grind

theorem normalization_margin : (19/20 : Rat) < Cubature.densityFloor := by
  have h := Cubature.certificate
  grind

def sites (Y : Nat) := List.range' (Y+1) Y
def rawTotal (Y z : Nat) : Rat := ((sites Y).map (fun n => (truncated z n : Rat))).sum
def scale (Y z : Nat) : Rat := (19/20 : Rat)*Y/rawTotal Y z
def normalizedWeight (Y z : Nat) := scaledWeight Y z (scale Y z)

theorem normalizedWeight_mass {Y z : Nat} (hs : rawTotal Y z ≠ 0) :
    ((sites Y).map (normalizedWeight Y z)).sum = (19/20 : Rat)*Y := by
  have eq : (sites Y).map (normalizedWeight Y z) =
      (sites Y).map (fun n => scale Y z * (truncated z n : Rat)) := by
    apply List.map_congr_left
    intro n hn
    obtain ⟨i,hi,hn⟩ := List.mem_range'.mp hn
    simp only [Nat.one_mul] at hn
    simp [normalizedWeight,scaledWeight,show Y<n by omega,show n≤2*Y by omega]
  rw [eq]
  exact normalized_mean (sites Y) (fun n => (truncated z n : Rat)) (19/20) Y hs

theorem normalizedWeight_minorant {Y z n : Nat} {g : Nat → Rat} (hk : 0 ≤ scale Y z)
    (h : Y < n → n ≤ 2*Y → 2 ≤ n ∧ z ≤ n.sqrt+1 ∧ scale Y z ≤ g n) :
    normalizedWeight Y z n ≤ genuineWeight Y g n := scaled_minorant hk h

end Sub7120ShortGoldbach1Plus1
