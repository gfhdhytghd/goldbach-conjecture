import CenteredTailCancellation1Plus1.PrimeRow
import CenteredTailCancellation1Plus1.SmoothDivisors

namespace AE3
open Lean.Grind TrackQ Dirichlet Dispersion AD2
attribute [local instance] Semiring.natCast Ring.intCast
variable {R : Type} [Field R] [LE R]

omit [LE R] in
private theorem mangoldt_cross (L : Nat → R) {q b : Nat} (hp : Prime q)
    (hc : b.Coprime q) (hne : b ≠ 1) : vonMangoldt L (q*b) = 0 := by
  apply vonMangoldt_off_powers
  rintro ⟨p,i,hp2,he⟩
  have dv : q ∣ p^(i+1) := he ▸ Nat.dvd_mul_right ..
  have hqp : q = p := by
    apply Classical.byContradiction
    intro h
    have := ((hp.coprime hp2 h).pow_right (i+1)).eq_one_of_dvd dv
    have := hp.1
    omega
  subst p
  exact hne ((hc.pow_right (i+1)).eq_one_of_dvd (he ▸ Nat.dvd_mul_left ..))

omit [LE R] in
private theorem cancel_divisors (f : Nat → R) {n} (hn : 0 < n) :
    divisorSum n (fun b s => muR b * divisorSum s (fun v _ => f v)) = f n := by
  have h : conv muR (conv f (fun _ => 1)) n = f n := by
    rw [conv_left_comm _ f _ hn,conv_comm _ _ hn,← unit_conv f hn]
    apply conv_congr hn
    intro d _ hd _ _
    rw [moebius_mul_one_cast hd]
  simpa only [conv,Semiring.mul_one] using h

/-- The actual masked triple coefficient at q*n. Multiples with q | n are
kept separately. The two terms originate in q | a and q | v, respectively. -/
theorem prime_coefficient {q n : Nat} (l : PrimeLog R) (c : Cuts) (U V : Nat)
    (hp : Prime q) (hU : U < q) (hV : V < q) (one : 1 ≤ c.G) (big : c.G < q)
    (hn : 1 < n) (hc : n.Coprime q) :
    coefficient l U V c q .tail (q*n) =
      -high V (vonMangoldt l.L) n -
        l.L q * divisorSum n (fun a _ => low U muR a) := by
  let f := high V (vonMangoldt l.L)
  have hp0 : 0 < q := by have := hp.1; omega
  have hn0 : 0 < n := by omega
  have mask (a v : Nat) := prime_tail_iff c hp one big (a*v)
  have hqv : f q = l.L q := by
    simpa [f,high,hV] using vonMangoldt_prime_power l.L hp 0
  have factor {b s : Nat} (hb : 0 < b) (hs : 0 < s) (eqn : b*s = n) :
      let body := fun a m => high U (muR (R := R)) a *
        divisorSum m (fun v _ => if c.sector q (a*v) = .tail then f v else 0)
      body b (q*s) + body (q*b) s =
        high U muR b*l.L q - muR b*divisorSum s (fun v _ => f v) := by
    dsimp only
    have hbc := hc.coprime_dvd_left (eqn ▸ Nat.dvd_mul_right .. : b ∣ n)
    have hsc := hc.coprime_dvd_left (eqn ▸ Nat.dvd_mul_left .. : s ∣ n)
    have inner : divisorSum (q*s) (fun v _ => if c.sector q (b*v) = .tail then f v else 0)
        = f q := by
      apply Eq.trans _ (divisor_pick (Nat.mul_pos hp0 hs) (Nat.dvd_mul_right q s)
        (fun _ _ => f q))
      apply divisor_congr (Nat.mul_pos hp0 hs)
      intro v z hv _ he
      by_cases h : q ∣ v
      · have ok := (mask b v).mpr (Nat.dvd_trans h (Nat.dvd_mul_left ..))
        rw [ite_eq_left ok]
        by_cases eq : v = q
        · simp [eq]
        · rw [ite_eq_right eq]
          obtain ⟨j,rfl⟩ := h
          have dj : j ∣ s := by
            have e : j*z = s := Nat.eq_of_mul_eq_mul_left hp0 (by simpa [Nat.mul_assoc] using he)
            exact ⟨z,e.symm⟩
          have nz : j ≠ 1 := fun e => eq (by simp [e])
          have off := mangoldt_cross l.L hp (hsc.coprime_dvd_left dj) nz
          simp [f,high,off]
      · have no := fun (ok : c.sector q (b*v) = .tail) =>
          h (hbc.symm.dvd_of_dvd_mul_left ((mask b v).mp ok))
        have ne : v ≠ q := fun e => h (e ▸ Nat.dvd_refl _)
        rw [ite_eq_right no,ite_eq_right ne]
    have all : divisorSum s (fun v _ => if c.sector q (q*b*v) = .tail then f v else 0)
        = divisorSum s (fun v _ => f v) := by
      apply divisor_congr hs
      intro v _ _ _ _
      rw [ite_eq_left ((mask _ _).mpr (by rw [Nat.mul_assoc]; exact Nat.dvd_mul_right ..))]
    have hi : U < q*b := Nat.lt_of_lt_of_le hU (Nat.le_mul_of_pos_right q hb)
    have mu : muR (R := R) (q*b) = -muR b := by
      simp only [muR,moebius_multiplicative hp0 hb hbc.symm,moebius_prime hp,
        Int.neg_mul,Int.one_mul,Ring.intCast_neg]
    simp only [inner,all,hqv,high,ite_eq_left hi,mu]
    grind
  have splitCoeff : coefficient l U V c q .tail (q*n) =
      divisorSum n (fun b s => high U muR b*l.L q - muR b*divisorSum s (fun v _ => f v)) := by
    unfold coefficient maskedII
    rw [Nat.mul_comm q n,divisor_product hn0 hp0 hc]
    apply divisor_congr hn0
    intro b s hb hs he
    rw [divisor_prime hp]
    simp only [Nat.mul_one,Nat.mul_comm b q,Nat.mul_comm s q,decide_eq_true_eq]
    exact factor hb hs he
  have allMu : divisorSum n (fun b _ => muR (R := R) b) = 0 := by
    simpa only [conv,Semiring.mul_one,unitSeq,ite_eq_right (by omega : n ≠ 1)]
      using (moebius_mul_one_cast (R := R) hn0)
  have cut : divisorSum n (fun b _ => high U (muR (R := R)) b) +
      divisorSum n (fun b _ => low U muR b) = 0 := by
    rw [← allMu]
    unfold divisorSum
    rw [← sum_add]
    apply sum_congr
    intro b _
    by_cases h : b ≤ U <;> simp [high,low,h] <;> split <;> grind
  have comb : divisorSum n (fun b s => high U muR b*l.L q - muR b*divisorSum s (fun v _ => f v)) =
      divisorSum n (fun b _ => high U muR b)*l.L q -
        divisorSum n (fun b s => muR b*divisorSum s (fun v _ => f v)) := by
    unfold divisorSum
    rw [← sum_scale_right,← sum_sub]
    apply sum_congr
    intro b _
    split <;> grind
  rw [splitCoeff,comb,cancel_divisors f hn0]
  dsimp only [f]
  grind

/-- An exact folded row with an explicit edge. Weights vanish for n ≤ 1
and n ≤ V. The edge records every multiple of q in the folded coordinate. -/
theorem prime_centered_row {q K : Nat} (l : PrimeLog R) (c : Cuts) (U V : Nat)
    (hp : Prime q) (hU : U < q) (hV : V < q) (one : 1 ≤ c.G) (big : c.G < q)
    (w : Nat → R) (supp : ∀ n < K, w n ≠ 0 → 1 < n ∧ V < n)
    (base pole : R) :
    let A := fun n => coefficient l U V c q .tail (q*n)
    let H := fun n => divisorSum n (fun a _ => low U (muR (R := R)) a)
    let edge := sum K (fun n => if q ∣ n then (A n + vonMangoldt l.L n + l.L q*H n)*w n else 0)
    sum K (fun n => A n*w n) - pole =
      -(sum K (fun n => vonMangoldt l.L n*w n) - base) -
      l.L q * sum K (fun n => H n*w n) + edge + (-base-pole) := by
  dsimp only
  have linear : sum K (fun n => coefficient l U V c q .tail (q*n)*w n) =
      sum K (fun n => if q ∣ n then
        (coefficient l U V c q .tail (q*n) + vonMangoldt l.L n +
          l.L q*divisorSum n (fun a _ => low U muR a))*w n else 0) -
      sum K (fun n => vonMangoldt l.L n*w n) -
      l.L q*sum K (fun n => divisorSum n (fun a _ => low U muR a)*w n) := by
    rw [← sum_scale,← sum_sub,← sum_sub]
    apply sum_congr
    intro n hn
    by_cases h : q ∣ n
    · simp only [ite_eq_left h]; grind
    · rw [ite_eq_right h]
      by_cases hw : w n = 0
      · rw [hw]; grind
      · obtain ⟨hn1,hnV⟩ := supp n hn hw
        rw [prime_coefficient l c U V hp hU hV one big hn1 (hp.coprime_of_not_dvd h).symm,
          high,ite_eq_left hnV]
        grind
  rw [linear]
  grind


/-- The term with denominator a is the continuous integer-grid approximation.
The difference from the finite grid stays in the identity at every K. -/
theorem prime_four_errors {q K N : Nat} (l : PrimeLog R) (c : Cuts) (U V : Nat)
    (hp : Prime q) (hU : U < q) (hV : V < q) (one : 1 ≤ c.G) (big : c.G < q)
    (w : Nat → R) (supp : ∀ n < K, w n ≠ 0 → 1 < n ∧ V < n) (J : R) :
    let base := ((N:R)/(q:R))*J
    let pole := -((N:R)*J)/((q:R)-1)
    let A := fun n => coefficient l U V c q .tail (q*n)
    let H := fun n => divisorSum n (fun a _ => low U (muR (R := R)) a)
    let trunc := sum (U+1) (fun a => if 0 < a then muR a/(a:R) else 0)
    let gridError := sum K (fun n => H n*w n) - base*trunc
    let edge := sum K (fun n => if q ∣ n then (A n + vonMangoldt l.L n + l.L q*H n)*w n else 0)
    sum K (fun n => A n*w n) - pole =
      -(sum K (fun n => vonMangoldt l.L n*w n) - base) -
      l.L q*(base*trunc) - l.L q*gridError + edge + (-base-pole) := by
  dsimp only
  rw [prime_centered_row l c U V hp hU hV one big w supp (((N:R)/(q:R))*J) (-((N:R)*J)/((q:R)-1))]
  grind

end AE3
