import TrueGamma0LevelGoldbach1Plus1.Congruence
import TrueGamma0LevelGoldbach1Plus1.Foundation.CyclotomicTrace

namespace AH4
open TrackQ TrackQ.Dirichlet

/-- Galois trace of a complete additive orbit in a subgroup of the given order. -/
theorem integer_orbit {b t : Nat} (hb : 0 < b) (ht : 0 < t) (y s : Int) :
    sum t (fun x => ramInt (b*t) (y + x*(b*s))) =
      if (t : Int) ∣ s then (t : Int)*ramInt (b*t) y else 0 := by
  have hq := Nat.mul_pos hb ht
  have per : ∀ {x v : Int}, Cong t x v →
      ramInt (b*t) (y+x*(b*s)) = ramInt (b*t) (y+v*(b*s)) := by
    intro x v h
    apply ramInt_periodic hq
    obtain ⟨n,hn⟩ := cong_iff.mp h
    apply cong_iff.mpr
    exact ⟨n*s,by simp only [Int.natCast_mul]; grind only⟩
  have all := trace_orbit hq y (b*s)
  have periods := sum_periods ht b (fun x => ramInt (b*t) (y+x*(b*s))) per
  rw [Nat.mul_comm t b] at periods
  have nz : (b : Int) ≠ 0 := by omega
  have iffD : ((b*t : Nat) : Int) ∣ (b:Int)*s ↔ (t:Int) ∣ s := by
    rw [Int.natCast_mul,Int.mul_dvd_mul_iff_left nz]
  apply Int.eq_of_mul_eq_mul_left nz
  change _*sum t (fun x => ramInt (b*t) (y+x*(b*s))) = _
  rw [← periods,all]
  by_cases hs : (t:Int) ∣ s
  · rw [ite_eq_left (iffD.mpr hs),ite_eq_left hs,Int.natCast_mul,Int.mul_assoc]
  · rw [ite_eq_right (fun h => hs (iffD.mp h)),ite_eq_right hs,Int.mul_zero]

/-- Exact integer identity in every translated trace coordinate of the primitive root.
It has no phase/ring parameter. -/
theorem integer_fiber {l m : Nat} (hl : 0 < l) (hm : 0 < m) (u s y : Int)
    (hu : UnitAt m u) :
    sum (l*m) (fun v => if v.Coprime (l*m) ∧ Cong m v u then
      ramInt (l*m) (y+v*s) else 0) =
    divisorSum l (fun j t => if j.Coprime m ∧ (t:Int) ∣ s then
      moebius j * (t*ramInt (l*m) (y+j*(rep m (inverse m j*u) : Int)*s)) else 0) := by
  let W := fun v : Nat => if Cong m v u then ramInt (l*m) (y+v*s) else 0
  have sieved := sieve_lifts hl m W
  have first : sum (l*m) (fun v => if v.Coprime (l*m) ∧ Cong m v u then
      ramInt (l*m) (y+v*s) else 0) = sum (l*m) (fun v => if v.Coprime l then W v else 0) := by
    apply sum_congr
    intro v _
    unfold W
    by_cases hc : Cong m v u
    · have unit : v.Coprime m := (unitAt_congr hc).mpr hu
      have cond : v.Coprime (l*m) ↔ v.Coprime l :=
        ⟨fun h => (Nat.coprime_mul_iff_right.mp h).1,
          fun h => Nat.coprime_mul_iff_right.mpr ⟨h,unit⟩⟩
      by_cases test : v.Coprime l <;> grind only
    · simp [hc]
  rw [first,sieved]
  apply divisor_congr hl
  intro j t hj ht hjt
  by_cases co : j.Coprime m
  · have eqclass (x : Nat) : Cong m (j*x : Nat) u ↔ Cong m x (inverse m j*u) := by
      simpa only [Int.natCast_mul] using solve_unit (x := (x : Int)) (c := u) (show UnitAt m j from co)
    unfold W
    simp only [eqclass]
    rw [Nat.mul_comm t m,sum_class hm]
    let c := rep m (inverse m j*u)
    have q : j*m*t = l*m := by rw [← hjt]; ac_rfl
    have orbit := integer_orbit (Nat.mul_pos hj hm) ht (y+j*c*s) s
    rw [q] at orbit
    have eqn : sum t (fun x => ramInt (l*m) (y+(j*(m*x+c) : Nat)*s)) =
        sum t (fun x => ramInt (l*m) (y+j*c*s+x*((j*m : Nat)*s))) := by
      apply sum_congr
      intro x _
      congr 1
      simp only [Int.natCast_mul,Int.natCast_add]
      grind only
    rw [eqn,orbit]
    by_cases h : (t:Int) ∣ s
    · rw [ite_eq_left h,ite_eq_left ⟨co,h⟩]; rfl
    · rw [ite_eq_right h,ite_eq_right (fun hh => h hh.2),Int.mul_zero]
  · have empty (x : Nat) : ¬ Cong m (j*x : Nat) u := fun hx =>
      co (unitAt_of_cong_mul (a := (j:Int)) (b := (x:Int)) hu (by simpa using hx))
    rw [ite_eq_right (fun h => co h.1)]
    unfold W
    simp only [empty,ite_false,sum_zero,Int.mul_zero]

end AH4
