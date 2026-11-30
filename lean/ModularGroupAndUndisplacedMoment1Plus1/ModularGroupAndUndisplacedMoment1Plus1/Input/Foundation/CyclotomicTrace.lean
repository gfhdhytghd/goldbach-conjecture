prelude
import ModularGroupAndUndisplacedMoment1Plus1.Input.Foundation.Lifts

/-! The integral trace of a primitive cyclic translation, constructed without complex numbers. -/
namespace TrackQ
open Dirichlet

theorem ramInt_periodic {q} (hq : 0 < q) {x y} (hc : Cong q x y) : ramInt q x = ramInt q y := by
  apply divisor_congr hq
  intro d t _ _ hdt
  have he := hc.reduce (hdt ▸ Nat.dvd_mul_right d t)
  have hd : (d : Int) ∣ x ↔ (d : Int) ∣ y := by
    unfold Cong at he
    simp only [Int.dvd_iff_emod_eq_zero, he]
  simp only [hd]

/-- The sum of all primitive traces over conductors dividing q is the regular trace. -/
theorem trace_partition {q} (hq : 0 < q) (y : Int) :
    divisorSum q (fun d _ => ramInt d y) = if (q : Int) ∣ y then (q : Int) else 0 := by
  let w := fun d : Nat => if (d : Int) ∣ y then (d : Int) else 0
  have hr {d} (hd : 0 < d) : ramInt d y = conv w moebius d := by
    apply divisor_congr hd
    intro a b _ _ _
    simp only [w]
    split <;> grind
  calc
    _ = conv (conv w moebius) (fun _ => 1) q := divisor_congr hq fun d _ hd _ _ => by rw [hr hd,Int.mul_one]
    _ = conv w (conv moebius (fun _ => 1)) q := conv_assoc _ _ _ hq
    _ = conv w unitSeq q := conv_congr hq fun _ _ _ he _ => by rw [moebius_mul_one he]
    _ = w q := (conv_comm _ _ hq).trans (unit_conv _ hq)

private theorem linear_hits {q} (hq : 0 < q) (y k : Int) :
    sum q (fun x => if (q : Int) ∣ y+x*k then (1 : Int) else 0) =
      if ((Int.gcd k q : Nat) : Int) ∣ y then (Int.gcd k q : Int) else 0 := by
  let g := Int.gcd k q
  let r := q/g
  have hg : 0 < g := Nat.gcd_pos_of_pos_right _ hq
  have hd : g ∣ q := Nat.gcd_dvd_right ..
  have hk : (g : Int) ∣ k := Int.gcd_dvd_left ..
  have he : r*g = q := Nat.div_mul_cancel hd
  have hr : 0 < r := Nat.pos_of_mul_pos_right (he ▸ hq : 0 < r*g)
  let u := k / (g : Int)
  have hu : UnitAt r u := by
    change Int.gcd (k/g) ((q/g : Nat) : Int) = 1
    rw [Int.natCast_ediv, Int.gcd_ediv hk (Int.natCast_dvd_natCast.mpr hd)]
    exact Nat.div_self hg
  change _ = if (g : Int) ∣ y then (g : Int) else 0
  by_cases hy : (g : Int) ∣ y
  · let c := inverse r u * (-(y/g))
    have hx (x : Nat) : (q : Int) ∣ y+x*k ↔ Cong r x c := by
      rw [← solve_unit hu, cong_iff]
      have h₁ : (q : Int) = g*r := by rw [← Int.natCast_mul, Nat.mul_comm g, he]
      have h₂ : y + x*k = (g : Int)*((y/g) + u*x) := by
        have := Int.mul_ediv_cancel' hy
        have := Int.mul_ediv_cancel' hk
        dsimp [u]; grind
      rw [h₁,h₂,Int.mul_dvd_mul_iff_left (by omega : (g : Int) ≠ 0)]
      congr 1; grind
    rw [ite_eq_left hy]
    simp only [hx]
    conv => lhs; arg 1; rw [← he]
    rw [sum_class hr g c (fun _ => (1 : Int)),sum_const,Int.mul_one]
  · rw [ite_eq_right hy]
    apply Eq.trans _ (sum_zero q)
    apply sum_congr
    intro x _
    apply ite_eq_right
    intro h
    have h' := Int.dvd_trans (Int.natCast_dvd_natCast.mpr hd) h
    exact hy ((Int.dvd_iff_dvd_of_dvd_add h').mpr (Int.dvd_mul_of_dvd_right hk))

private theorem restricted_partition {q} (hq : 0 < q) (y k : Int) :
    divisorSum q (fun d _ => if (d : Int) ∣ k then ramInt d y else 0) =
      if ((Int.gcd k q : Nat) : Int) ∣ y then (Int.gcd k q : Int) else 0 := by
  let g := Int.gcd k q
  have hg : 0 < g := Nat.gcd_pos_of_pos_right _ hq
  rw [← trace_partition hg]
  unfold divisorSum
  have hh (d : Nat) : d ∣ g ↔ (d : Int) ∣ k ∧ d ∣ q := by
    simp only [g,Int.dvd_gcd_iff,Int.natCast_dvd_natCast]
  rw [sum_extend (m := g+1) _ (by have := Nat.gcd_le_right k.natAbs hq; change k.natAbs.gcd q + 1 ≤ _; omega)]
  · apply sum_congr
    intro d _
    simp only [hh]
    split <;> split <;> simp_all <;> grind
  · intro d hd _
    have hn : ¬ ((d : Int) ∣ k ∧ d ∣ q) := fun h => by have := Nat.le_of_dvd hg ((hh d).mpr h); omega
    split <;> simp_all

/-- Sum over the orbit of a translation. Only a zero translation has nonzero trace average. -/
theorem trace_orbit {q} (hq : 0 < q) (y k : Int) :
    sum q (fun x => ramInt q (y + x*k)) =
      if (q : Int) ∣ k then (q : Int) * ramInt q y else 0 := by
  let A := fun d => sum d (fun x => ramInt d (y+x*k))
  let B := fun d : Nat => if (d : Int) ∣ k then (d : Int)*ramInt d y else 0
  change A q = B q
  induction q using Nat.strongRecOn with
  | ind q ih =>
    have he : divisorSum q (fun d t => (t : Int)*A d) =
        divisorSum q (fun d t => (t : Int)*B d) := by
      calc
        _ = divisorSum q (fun d _ => sum q (fun x => ramInt d (y+x*k))) := by
          apply divisor_congr hq
          intro d t hd _ hdt
          rw [← hdt]
          symm
          exact sum_periods hd t (fun x => ramInt d (y+x*k)) (fun h =>
            ramInt_periodic hd ((show Cong d y y from rfl).add (Cong.mul h (show Cong d k k from rfl))))
        _ = sum q (fun x => divisorSum q (fun d _ => ramInt d (y+x*k))) := divisor_sum_exchange ..
        _ = (q : Int) * sum q (fun x => if (q : Int) ∣ y+x*k then (1 : Int) else 0) := by
          rw [← sum_scale]
          apply sum_congr
          intro x _
          rw [trace_partition hq]
          split <;> grind
        _ = (q : Int) * divisorSum q (fun d _ => if (d : Int) ∣ k then ramInt d y else 0) := by
          rw [linear_hits hq,restricted_partition hq]
        _ = _ := by
          unfold divisorSum
          rw [← sum_scale]
          apply sum_congr
          intro d _
          split <;> rename_i h
          · have hm := congrArg (Nat.cast (R := Int)) (Nat.mul_div_cancel' h.2)
            simp only [Int.natCast_mul] at hm
            dsimp [B]
            split <;> grind
          · grind
    unfold divisorSum at he
    rw [sum,sum] at he
    simp only [hq, Nat.dvd_refl, and_self, ite_true, Nat.div_self hq, Int.natCast_one, Int.one_mul] at he
    have hs := sum_congr (n := q)
      (f := fun d => if 0 < d ∧ d ∣ q then ((q/d : Nat) : Int) * A d else 0)
      (g := fun d => if 0 < d ∧ d ∣ q then ((q/d : Nat) : Int) * B d else 0)
      (fun d hd => by split <;> rename_i h <;> first | rw [ih d hd h.1] | rfl)
    omega

theorem trace_subgroup {b d q : Nat} (hq : 0 < q) (h : b*d = q) (y k : Int) :
    sum d (fun x => ramInt q (y+b*(x : Int)*k)) =
      if (d : Int) ∣ k then (d : Int)*ramInt q y else 0 := by
  have hb := Nat.pos_of_mul_pos_right (h ▸ hq : 0 < b*d)
  have hd := Nat.pos_of_mul_pos_left (h ▸ hq : 0 < b*d)
  let F := fun x : Int => ramInt q (y + b*x*k)
  have hf : ∀ {x z}, Cong d x z → F x = F z := by
    intro x z he
    obtain ⟨s,hs⟩ := cong_iff.mp he
    apply ramInt_periodic hq
    apply cong_iff.mpr
    exact ⟨s*k,by rw [← h,Int.natCast_mul]; grind⟩
  have horb := trace_orbit hq y (b*k)
  have ha : sum q (fun x => F x) = (b : Int) * sum d (fun x => F x) := by
    conv => lhs; arg 1; rw [← h,Nat.mul_comm]
    exact sum_periods hd b F hf
  have hx : (q : Int) ∣ b*k ↔ (d : Int) ∣ k := by
    rw [← h,Int.natCast_mul,Int.mul_dvd_mul_iff_left (by omega : (b : Int) ≠ 0)]
  have hh : sum q (fun x => F x) = sum q (fun x => ramInt q (y + x*(b*k))) := by
    apply sum_congr
    intro x _
    dsimp [F]; congr 2; grind
  rw [← hh,ha] at horb
  have he : (q : Int) = b*d := by rw [← h,Int.natCast_mul]
  change sum d (fun x => F x) = _
  apply Int.eq_of_mul_eq_mul_left (a := (b : Int)) (by omega)
  rw [horb]
  by_cases hk : (d : Int) ∣ k <;> simp [hk,he] <;> grind

end TrackQ
