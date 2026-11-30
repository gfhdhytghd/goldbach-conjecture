prelude
import ModularGroupAndUndisplacedMoment1Plus1.Input.Foundation.Phase

namespace TrackQ
open Lean.Grind Dirichlet
variable {R : Type} [CommRing R]

theorem divisor_pick {q d} (hq : 0 < q) (hd : d ∣ q) (f : Nat → Nat → R) :
    divisorSum q (fun a c => if a = d then f a c else 0) = f d (q/d) := by
  have hp := Nat.pos_of_dvd_of_pos hd hq
  have hl := Nat.le_of_dvd hq hd
  apply Eq.trans _ (sum_pick (by omega : d < q+1) (fun x => f x (q/x)))
  apply sum_congr
  intro a _
  by_cases h : a = d <;> simp [h, hp, hd]

theorem divisor_sum_exchange (q n) (f : Nat → Nat → Nat → R) :
    divisorSum q (fun a c => sum n (f a c)) =
    sum n (fun i => divisorSum q (fun a c => f a c i)) := by
  unfold divisorSum
  rw [sum_swap]
  apply sum_congr
  intro a _
  split <;> simp_all

/-- A divisor of mn is indexed by a unique pair of local divisors at coprime m,n. -/
theorem divisor_product {m n} (hm : 0 < m) (hn : 0 < n) (hc : m.Coprime n)
    (f : Nat → Nat → R) :
    divisorSum (m*n) f = divisorSum m (fun a c =>
      divisorSum n (fun b e => f (a*b) (c*e))) := by
  let Q := m*n
  have hQ : 0 < Q := Nat.mul_pos hm hn
  let block := fun d => divisorSum m (fun a c => divisorSum n fun b e =>
    if d = a*b then f (a*b) (c*e) else 0)
  have fiber (d) : block d = if 0 < d ∧ d ∣ Q then f d (Q/d) else 0 := by
    by_cases hd : 0 < d ∧ d ∣ Q
    · rw [ite_eq_left hd]
      let A := d.gcd m
      let B := d.gcd n
      have hA : A ∣ m := Nat.gcd_dvd_right ..
      have hB : B ∣ n := Nat.gcd_dvd_right ..
      have hab : A*B = d := (hc.gcd_mul d).symm.trans (Nat.gcd_eq_left hd.2)
      have hce : m/A*(n/B) = Q/d := by
        apply Nat.eq_of_mul_eq_mul_left hd.1
        rw [Nat.mul_div_cancel' hd.2, ← hab]
        change _ = m*n
        have h₁ := Nat.mul_div_cancel' hA
        have h₂ := Nat.mul_div_cancel' hB
        grind
      calc
        block d = divisorSum m (fun a c => if a = A then
          divisorSum n (fun b e => if b = B then f (a*b) (c*e) else 0) else 0) := by
            apply divisor_congr hm
            intro a c _ _ hac
            have ha : a ∣ m := hac ▸ Nat.dvd_mul_right ..
            have inner (b) (hb : b ∣ n) (h : d = a*b) : a = A ∧ b = B := by
              constructor
              · exact ((hc.symm.coprime_dvd_left hb).gcd_mul_right_cancel a |>.trans
                  (Nat.gcd_eq_left ha)).symm |> fun he => by simpa [A,h] using he
              · exact ((hc.coprime_dvd_left ha).gcd_mul_left_cancel b |>.trans
                  (Nat.gcd_eq_left hb)).symm |> fun he => by simpa [B,h] using he
            by_cases ha' : a = A
            · rw [ite_eq_left ha']
              apply divisor_congr hn
              intro b e _ _ hbe
              have hb : b ∣ n := hbe ▸ Nat.dvd_mul_right ..
              have hh : d = a*b ↔ b = B :=
                ⟨fun x => (inner b hb x).2,fun x => by rw [ha',x,hab]⟩
              simp only [hh]
            · rw [ite_eq_right ha']
              unfold divisorSum
              apply Eq.trans _ (sum_zero (n+1))
              apply sum_congr
              intro b _
              split <;> rename_i hb
              · exact ite_eq_right (fun he => ha' (inner b hb.2 he).1)
              · rfl
        _ = _ := by rw [divisor_pick hm hA, divisor_pick hn hB, hab, hce]
    · rw [ite_eq_right hd]
      unfold block divisorSum
      apply Eq.trans _ (sum_zero (m+1))
      apply sum_congr
      intro a _
      split <;> rename_i ha
      · apply Eq.trans _ (sum_zero (n+1))
        apply sum_congr
        intro b _
        split <;> rename_i hb
        · have hh : d ≠ a*b := fun he => hd (he ▸ ⟨Nat.mul_pos ha.1 hb.1, Nat.mul_dvd_mul ha.2 hb.2⟩)
          simp [hh]
        · rfl
      · rfl
  calc
    divisorSum Q f = sum (Q+1) block := sum_congr fun d _ => (fiber d).symm
    _ = _ := by
      unfold block
      rw [← divisor_sum_exchange]
      apply divisor_congr hm
      intro a c _ _ hac
      rw [← divisor_sum_exchange]
      apply divisor_congr hn
      intro b e _ _ hbe
      have hd : a*b ∣ Q := Nat.mul_dvd_mul (hac ▸ Nat.dvd_mul_right ..) (hbe ▸ Nat.dvd_mul_right ..)
      have := Nat.le_of_dvd hQ hd
      rw [sum_single, ite_eq_left (by omega)]

theorem divisor_tensor {m n} (f g : Nat → Nat → R) :
    divisorSum m (fun a c => divisorSum n (fun b e => f a c * g b e)) =
      divisorSum m f * divisorSum n g := by
  unfold divisorSum
  rw [← sum_scale_right]
  apply sum_congr
  intro a _
  split
  · rw [← sum_scale]
    apply sum_congr
    intro b _
    split <;> grind
  · grind

theorem divisor_last_unique {n} (hn : 0 < n) (f g : Nat → R)
    (he : divisorSum n (fun d _ => f d) = divisorSum n (fun d _ => g d))
    (hs : ∀ d < n, d ∣ n → f d = g d) : f n = g n := by
  unfold divisorSum at he
  rw [sum, sum] at he
  simp only [hn, Nat.dvd_refl, and_self, ite_true] at he
  have h := sum_congr (n := n) (f := fun d => if 0 < d ∧ d ∣ n then f d else 0)
    (g := fun d => if 0 < d ∧ d ∣ n then g d else 0) (fun d hd => by split <;> grind)
  grind

theorem moebius_multiplicative {m n} (hm : 0 < m) (hn : 0 < n) (hc : m.Coprime n) :
    moebius (m*n) = moebius m * moebius n := by
  generalize he : m*n = Q
  induction Q using Nat.strongRecOn generalizing m n with
  | ind Q ih =>
    subst Q
    let f := fun d : Nat => moebius (d.gcd m) * moebius (d.gcd n)
    have hsum (t) (ht : 0 < t) : divisorSum t (fun d _ => moebius d) = unitSeq t := by
      simpa only [conv, Int.mul_one] using moebius_mul_one ht
    have h := divisor_last_unique (Nat.mul_pos hm hn) moebius f (by
      rw [divisor_product hm hn hc (fun d _ => f d)]
      have hx : divisorSum m (fun a _ => divisorSum n (fun b _ => f (a*b))) =
          divisorSum m (fun a _ => moebius a) * divisorSum n (fun b _ => moebius b) := by
        rw [← divisor_tensor]
        apply divisor_congr hm
        intro a c _ _ hac
        apply divisor_congr hn
        intro b e _ _ hbe
        have ha : a ∣ m := hac ▸ Nat.dvd_mul_right ..
        have hb : b ∣ n := hbe ▸ Nat.dvd_mul_right ..
        simp [f, (hc.symm.coprime_dvd_left hb).gcd_mul_right_cancel,
          (hc.coprime_dvd_left ha).gcd_mul_left_cancel, Nat.gcd_eq_left ha, Nat.gcd_eq_left hb]
      rw [hx, hsum _ hm, hsum _ hn, hsum _ (Nat.mul_pos hm hn)]
      have := Nat.le_mul_of_pos_right m hn
      have := Nat.le_mul_of_pos_left n hm
      by_cases h : m = 1 <;> by_cases h' : n = 1 <;> simp [unitSeq,h,h'] <;> omega) (by
      intro d hd hdvd
      have hprod := (hc.gcd_mul d).symm.trans (Nat.gcd_eq_left hdvd)
      exact ih d hd (Nat.gcd_pos_of_pos_right _ hm) (Nat.gcd_pos_of_pos_right _ hn)
        (hc.gcd_both d d) hprod)
    simpa [f] using h

end TrackQ
