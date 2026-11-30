import LiLiuSubspaceProjection1Plus1.Sieve.Harmonic
import LiLiuSubspaceProjection1Plus1.Mangoldt

namespace Window.Sieve
open Mask

def Site.ofTarget (N : Nat) (even : 2∣N) (p : Nat) (hp : Prime p) : Site := by
  let v : Nat := if p∣N then 1 else 2
  have low : 0<v := by dsimp [v]; split <;> decide
  have high : v<p := by
    have p2 := hp.1
    dsimp [v]; split
    · omega
    · have neq : p≠2 := by rintro rfl; contradiction
      omega
  have pp : (0:Rat)<p := by exact_mod_cast (show 0<p by omega)
  refine ⟨p,hp,(v:Rat)/p,(Rat.lt_div_iff pp).mpr ?_,(Rat.div_lt_iff pp).mpr ?_⟩
  · simp; exact_mod_cast low
  · simp; exact_mod_cast high

def sitesFrom (N : Nat) (even : 2∣N) : List Nat→List Site
  | [] => []
  | p::ps => if hp : Prime p then Site.ofTarget N even p hp :: sitesFrom N even ps
             else sitesFrom N even ps

theorem site_primes (N) (even : 2∣N) (l : List Nat) :
    (sitesFrom N even l).map Site.prime = l.filter (fun p => decide (Prime p)) := by
  induction l with
  | nil => rfl
  | cons p l ih => by_cases hp : Prime p <;> simp [sitesFrom,hp,Site.ofTarget,ih]

theorem site_residues (N) (even : 2∣N) (l : List Nat) : AllLocal N (sitesFrom N even l) := by
  induction l with
  | nil => intro p m; contradiction
  | cons p l ih =>
    by_cases hp : Prime p
    · intro x hx
      simp only [sitesFrom,hp,dite_eq_left,List.mem_cons] at hx
      rcases hx with rfl | hm
      · rfl
      · exact ih x hm
    · rw [sitesFrom,dite_eq_right hp]; exact ih

def primeSites (N D : Nat) (even : 2∣N) := sitesFrom N even (List.range (D+1))

theorem harmonic_positive {R : Nat} (pos : 0<R) : 0<harmonic R := by
  have z : 1∈first R := List.mem_range'_1.mpr (by omega)
  have term := sum_subset [1] (first R) (by simp) (by simpa using z)
    (fun n => 1/(n:Rat)) (fun n => by
      cases n with
      | zero => decide +kernel
      | succ n =>
        have h : (0:Rat)<((n+1:Nat):Rat) := by exact_mod_cast Nat.zero_lt_succ n
        simpa [Rat.div_def] using Rat.le_of_lt (Rat.inv_pos.mpr h))
  have h : (1:Rat)≤harmonic R := by
    change totalOn [1] (fun n : Nat => 1/(n:Rat)) ≤ harmonic R at term
    exact (show totalOn [1] (fun n : Nat => 1/(n:Rat))=1 by decide +kernel) ▸ term
  grind

/-- General finite, unconditional two-residue Goldbach sieve with all primes
through D. The local correction is the product over the prime divisors of N. -/
theorem goldbach_harmonic_sieve (M N D R : Nat) (even : 2∣N) (hr : 0<R) (rd : R*R≤D) :
    let s := primeSites N D even
    (siftCount M N s:Rat) ≤ (M:Rat)*correction N s/(harmonic R)^2+(D:Rat)^4 := by
  let s := primeSites N D even
  have hd : 1≤D := by have := Nat.mul_pos hr hr; omega
  have rk : R≤D := Nat.le_trans (Nat.le_mul_of_pos_right R hr) rd
  have ps := site_primes N even (List.range (D+1))
  have distinct : DistinctPrimes s := by
    change ((sitesFrom N even _).map Site.prime).Nodup
    rw [ps]; exact List.filter_sublist.nodup List.nodup_range
  have complete (p) (h : p≤R) (hp : Prime p) : p ∈ s.map Site.prime := by
    change p∈(sitesFrom N even _).map Site.prime
    rw [ps]; simp [hp]; omega
  have loc := site_residues N even (List.range (D+1))
  have firstBound := selberg_finite_upper M N D s hd distinct loc
  have lower := harmonic_denominator N R D s rd complete loc
  have pos := harmonic_positive hr
  have sq := Rat.mul_pos pos pos
  have gp := normalizer_pos s hd
  have mn : (0:Rat)≤M := by exact_mod_cast Nat.zero_le M
  have ivg := Rat.inv_pos.mpr gp
  have hs : 0<(harmonic R)^2 := by grind
  have ivs := Rat.inv_pos.mpr hs
  have z := Rat.mul_le_mul_of_nonneg_right lower
    (Rat.mul_nonneg mn (Rat.le_of_lt (Rat.mul_pos ivg ivs)))
  have c := Rat.mul_inv_cancel (normalizer s D) (Rat.ne_of_gt gp)
  have c' := Rat.mul_inv_cancel ((harmonic R)^2) (Rat.ne_of_gt hs)
  have lhs : (harmonic R)^2*((M:Rat)*((normalizer s D)⁻¹*((harmonic R)^2)⁻¹))
      = (M:Rat)*(normalizer s D)⁻¹ := by
    calc
      _ = (M:Rat)*(normalizer s D)⁻¹*((harmonic R)^2*((harmonic R)^2)⁻¹) := by grind only
      _ = _ := by rw [c',Rat.mul_one]
  have rhs : correction N s*normalizer s D*((M:Rat)*((normalizer s D)⁻¹*((harmonic R)^2)⁻¹))
      = (M:Rat)*correction N s*((harmonic R)^2)⁻¹ := by
    calc
      _ = (M:Rat)*correction N s*((harmonic R)^2)⁻¹*(normalizer s D*(normalizer s D)⁻¹) := by grind only
      _ = _ := by rw [c,Rat.mul_one]
  rw [lhs,rhs] at z
  simp only [Rat.div_def] at firstBound ⊢
  exact Rat.le_trans firstBound (Rat.add_le_add_right.mpr z)

end Window.Sieve
