import GoldenRoughChowla1Plus1.Cone
import GoldenRoughChowla1Plus1.Counts
import GoldenRoughChowla1Plus1.Liouville

namespace GoldenRoughChowla1Plus1

theorem omega_pos {m : Nat} (hm : 2 ≤ m) : 0 < bigOmega m := by
  rw [bigOmega, dite_eq_left hm]
  omega

theorem prime_iff_omega_one {m : Nat} (hm : 2 ≤ m) : Prime m ↔ bigOmega m = 1 := by
  refine ⟨bigOmega_prime, fun h => Classical.byContradiction fun hc => ?_⟩
  obtain ⟨d,e,hd,he,_,rfl⟩ := split_composite hm hc
  rw [bigOmega_mul (by omega) (by omega)] at h
  have := omega_pos hd
  have := omega_pos he
  omega

/-- Each prime factor contributes at least z, also when a prime repeats. -/
theorem rough_power_le {z m : Nat} (hm : 0 < m) (hr : Rough z m) :
    z ^ bigOmega m ≤ m := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    by_cases h : m = 1
    · simp [h,bigOmega_one]
    · obtain ⟨p,hp,k,hk⟩ := exists_prime_divisor (by omega : 2 ≤ m)
      have hkpos : 0 < k := by cases k <;> simp_all
      have hp2 := hp.1
      have hklt : k < m := by
        calc k = 1*k := by simp
             _ < p*k := Nat.mul_lt_mul_of_pos_right (by omega) hkpos
             _ = m := hk.symm
      have hd : k ∣ m := hk ▸ Nat.dvd_mul_left k p
      have pk := lower_of_rough hp2 (rough_factor hr (show p ∣ m from ⟨k,hk⟩))
      have small := ih k hklt hkpos (rough_factor hr hd)
      rw [hk,bigOmega_mul_prime hp k hkpos,Nat.pow_succ,Nat.mul_comm p k]
      exact Nat.mul_le_mul small pk

def EvenComposite (z m : Nat) : Prop :=
  Rough z m ∧ 2 ≤ bigOmega m ∧ bigOmega m % 2 = 0

def OddComposite (z m : Nat) : Prop :=
  Rough z m ∧ 3 ≤ bigOmega m ∧ bigOmega m % 2 = 1

theorem classes_disjoint {z m : Nat} :
    ¬(Prime m ∧ EvenComposite z m) ∧ ¬(Prime m ∧ OddComposite z m) ∧
    ¬(EvenComposite z m ∧ OddComposite z m) := by
  unfold EvenComposite OddComposite
  constructor
  · rintro ⟨p,_,h,_⟩
    have := bigOmega_prime p
    omega
  constructor
  · rintro ⟨p,_,h,_⟩
    have := bigOmega_prime p
    omega
  · rintro ⟨⟨_,_,e⟩,_,_,o⟩
    omega

noncomputable def be (N z : Nat) (i : Fin (N+1)) :=
  indicator (Window N z i.val ∧ EvenComposite z i.val)

noncomputable def bo (N z : Nat) (i : Fin (N+1)) :=
  indicator (Window N z i.val ∧ OddComposite z i.val)

noncomputable def signedR (N z : Nat) (i : Fin (N+1)) := liouville i.val * r N z i

private theorem sign_even (k : Nat) : (-1 : Rat)^(2*k) = 1 := by
  induction k with
  | zero => decide +kernel
  | succ k ih =>
    rw [show 2*(k+1) = 2*k+1+1 by omega, Rat.pow_succ, Rat.pow_succ, ih]
    decide +kernel

theorem parity_split {N z : Nat} (hz : 2 ≤ z) (i : Fin (N+1)) :
    r N z i = a N z i + be N z i + bo N z i ∧
    signedR N z i = -a N z i + be N z i - bo N z i := by
  classical
  by_cases hw : Window N z i.val
  · have hm := Nat.le_trans hz hw.1
    by_cases hp : Prime i.val
    · have hr := rough_of_prime hp hw.1
      simp [a,be,bo,r,signedR,indicator,EvenComposite,OddComposite,hw,hp,hr,
        bigOmega_prime hp,liouville] <;> decide +kernel
    · by_cases hr : Rough z i.val
      · have hh := omega_pos hm
        have ne := mt (prime_iff_omega_one hm).2 hp
        by_cases he : bigOmega i.val % 2 = 0
        · have s : liouville i.val = 1 := by
            unfold liouville
            rw [show bigOmega i.val = 2*(bigOmega i.val/2) by omega, sign_even]
          simp [a,r,be,bo,signedR,indicator,EvenComposite,OddComposite,hw,hp,hr,he,
            show 2 ≤ bigOmega i.val by omega,s] <;> decide +kernel
        · have ho : bigOmega i.val % 2 = 1 := by omega
          have s : liouville i.val = -1 := by
            unfold liouville
            rw [show bigOmega i.val = 2*(bigOmega i.val/2)+1 by omega,
              Rat.pow_succ,sign_even,Rat.one_mul]
          simp [a,r,be,bo,signedR,indicator,EvenComposite,OddComposite,hw,hp,hr,ho,
            show 3 ≤ bigOmega i.val by omega,s] <;> decide +kernel
      · simp [a,r,be,bo,signedR,indicator,EvenComposite,OddComposite,hw,hp,hr,
          Rat.mul_zero] <;> decide +kernel
  · simp [a,r,be,bo,signedR,indicator,hw,Rat.mul_zero] <;> decide +kernel

private theorem total_neg {n : Nat} (f : Fin n → Rat) : total (fun i => -f i) = -total f := by
  have h := total_add f (fun i => -f i)
  simp only [Rat.add_neg_cancel, total_zero] at h
  grind

private theorem conv_neg_left {N : Nat} (f g : Fin (N+1) → Rat) :
    conv (fun i => -f i) g = -conv f g := by simp [conv,Rat.neg_mul,total_neg]

private theorem conv_neg_right {N : Nat} (f g : Fin (N+1) → Rat) :
    conv f (fun i => -g i) = -conv f g := by simp [conv,Rat.mul_neg,total_neg]

noncomputable def score (N z : Nat) :=
  3*conv (r N z) (r N z) + conv (signedR N z) (signedR N z)

theorem all_order_identity {N z : Nat} (hz : 2 ≤ z) :
    let A := a N z; let R := r N z; let E := be N z; let O := bo N z
    4*conv A A = score N z - 4*conv R E - 8*conv R O + 8*conv E O + 4*conv O O := by
  dsimp only [score]
  rw [funext (fun i => (parity_split (N := N) hz i).2),
      funext (fun i => (parity_split (N := N) hz i).1)]
  simp only [Rat.sub_eq_add_neg, conv_add_left,conv_add_right,conv_neg_left,conv_neg_right,
    conv_comm (be N z) (a N z), conv_comm (bo N z) (a N z), conv_comm (bo N z) (be N z)]
  grind

theorem all_order_lower {N z : Nat} (hz : 2 ≤ z) :
    score N z - 4*conv (r N z) (be N z) - 8*conv (r N z) (bo N z)
    ≤ 4*conv (a N z) (a N z) := by
  have eo : 0 ≤ conv (be N z) (bo N z) :=
    total_nonneg fun _ => Rat.mul_nonneg (indicator_nonneg _) (indicator_nonneg _)
  have oo : 0 ≤ conv (bo N z) (bo N z) :=
    total_nonneg fun _ => Rat.mul_nonneg (indicator_nonneg _) (indicator_nonneg _)
  have := all_order_identity (N := N) hz
  grind

theorem cubic_classes {N z : Nat} (hz : 2 ≤ z) (hc : N ≤ z^3) (i : Fin (N+1)) :
    be N z i = b N z i ∧ bo N z i = 0 := by
  classical
  by_cases hw : Window N z i.val
  · have lt : i.val < z^3 := by have := hw.2; omega
    have eqv := rough_dichotomy hz lt hw.1 (Nat.le_refl _)
    by_cases hr : Rough z i.val
    · rcases eqv.mp hr with hp | hs
      · have hn : ¬Semiprime z i.val := fun hs => semiprime_not_prime hs hp
        simp [be,bo,b,EvenComposite,OddComposite,indicator,hw,hr,hn,bigOmega_prime hp]
      · simp [be,bo,b,EvenComposite,OddComposite,indicator,hw,hr,hs,bigOmega_semiprime hs]
    · have hn : ¬Semiprime z i.val := fun hs => hr (eqv.mpr (.inr hs))
      simp [be,bo,b,EvenComposite,OddComposite,indicator,hw,hr,hn]
  · simp [be,bo,b,indicator,hw]

theorem cubic_identity {N z : Nat} (hz : 2 ≤ z) (hc : N ≤ z^3) :
    4*conv (a N z) (a N z) = score N z - 4*conv (r N z) (b N z) := by
  have h := all_order_identity (N := N) hz
  rw [funext (fun i => (cubic_classes hz hc i).1),
      funext (fun i => (cubic_classes hz hc i).2)] at h
  simpa only [conv,Rat.mul_zero,total_zero,Rat.sub_eq_add_neg,Rat.neg_zero,Rat.add_zero] using h

theorem fourth_root_classes {N z : Nat} (hz : 2 ≤ z) (hc : N ≤ z^4)
    {m : Nat} (hw : Window N z m) :
    (EvenComposite z m ↔ Rough z m ∧ bigOmega m = 2) ∧
    (OddComposite z m ↔ Rough z m ∧ bigOmega m = 3) := by
  have bound (hr : Rough z m) : bigOmega m < 4 := by
    have hm := hw.1
    have hu := hw.2
    have h := rough_power_le (by omega : 0 < m) hr
    apply Classical.byContradiction
    intro hn
    have e := Nat.pow_le_pow_right (by omega : 0 < z) (show 4 ≤ bigOmega m by omega)
    omega
  unfold EvenComposite OddComposite
  constructor <;> constructor
  · rintro ⟨hr,h2,he⟩; exact ⟨hr,by have := bound hr; omega⟩
  · rintro ⟨hr,h⟩; exact ⟨hr,by omega,by omega⟩
  · rintro ⟨hr,h3,ho⟩; exact ⟨hr,by have := bound hr; omega⟩
  · rintro ⟨hr,h⟩; exact ⟨hr,by omega,by omega⟩

theorem all_order_extract {N z : Nat} (hz : 2 ≤ z)
    (room : 4*conv (r N z) (be N z) + 8*conv (r N z) (bo N z) < score N z) : Goldbach N := by
  have := all_order_lower (N := N) hz
  exact true_primes_of_positive (by grind : 0 < conv (a N z) (a N z))

theorem bv_extract {N z : Nat} {I W e η : Rat} (hz : 2 ≤ z) (hc : N ≤ z^3)
    (upper : conv (r N z) (b N z) ≤ 4*I*W + e)
    (margin : (16*I+η)*W ≤ score N z) (error : 4*e < η*W) : Goldbach N := by
  have := cubic_identity hz hc
  exact true_primes_of_positive (by grind : 0 < conv (a N z) (a N z))

def StrongGoldbach := ∀ N : Nat, 4 ≤ N → N % 2 = 0 → Goldbach N

theorem bv_strong_extraction {B start : Nat} (evenB : B % 2 = 0) (overlap : start ≤ B+2)
    (prefixProof : ∀ N, 4 ≤ N → N % 2 = 0 → N ≤ B → Goldbach N)
    (tail : ∀ N, start ≤ N → N % 2 = 0 →
      ∃ z I W e η, 2 ≤ z ∧ N ≤ z^3 ∧ conv (r N z) (b N z) ≤ 4*I*W+e ∧
        (16*I+η)*W ≤ score N z ∧ 4*e < η*W) : StrongGoldbach := by
  intro N h he
  by_cases hn : N ≤ B
  · exact prefixProof N h he hn
  · obtain ⟨_,_,_,_,_,hz,hc,hu,hm,her⟩ := tail N (by omega) he
    exact bv_extract hz hc hu hm her

/-- Direct bridge from the two measured correlations to the extremal pair cone. -/
theorem actual_cubic_cone {N z : Nat} (hz : 2 ≤ z) (hc : N ≤ z^3) {L U : Rat}
    (hl : L ≤ conv (a N z) (r N z)) (hu : conv (r N z) (b N z) ≤ U) :
    let A := a N z; let B := b N z; let R := r N z; let S := signedR N z
    feasibleTwo ((conv R R-conv S S)/4) ((conv R R+conv S S)/2) L U
      (conv A A) (conv A B) (conv B B) := by
  dsimp only
  have part := funext fun (i : Fin (N+1)) => show r N z i = a N z i + b N z i from by
    have h := (parity_split hz i).1
    rw [(cubic_classes hz hc i).1,(cubic_classes hz hc i).2] at h
    grind
  have signed (i : Fin (N+1)) : signedR N z i = -a N z i + b N z i := by
    have h := (parity_split hz i).2
    rw [(cubic_classes hz hc i).1,(cubic_classes hz hc i).2] at h
    grind
  rw [part] at hl hu ⊢
  rw [funext signed]
  simp only [conv_add_left,conv_add_right,conv_neg_left,conv_neg_right,
    conv_comm (b N z) (a N z)] at hl hu ⊢
  have nonneg (f g : Fin (N+1) → Rat) (hf : ∀ i, 0 ≤ f i) (hg : ∀ i, 0 ≤ g i) :
      0 ≤ conv f g := total_nonneg fun i => Rat.mul_nonneg (hf i) (hg i.rev)
  refine ⟨nonneg _ _ (fun _ => indicator_nonneg _) (fun _ => indicator_nonneg _),
    nonneg _ _ (fun _ => indicator_nonneg _) (fun _ => indicator_nonneg _),
    nonneg _ _ (fun _ => indicator_nonneg _) (fun _ => indicator_nonneg _), ?_⟩
  grind

/-- The list contains actual prime divisors, including repeats. -/
theorem factor_list {z m : Nat} (hm : 0 < m) (hr : Rough z m) :
    ∃ ps : List Nat, ps.prod = m ∧ ps.length = bigOmega m ∧
      ∀ p ∈ ps, Prime p ∧ z ≤ p := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    by_cases h : m = 1
    · subst m
      exact ⟨[],rfl,bigOmega_one.symm,by simp⟩
    · obtain ⟨p,hp,k,hk⟩ := exists_prime_divisor (by omega : 2 ≤ m)
      have hkpos : 0 < k := by cases k <;> simp_all
      have hp2 := hp.1
      have hklt : k < m := by
        calc k = 1*k := by simp
             _ < p*k := Nat.mul_lt_mul_of_pos_right (by omega) hkpos
             _ = m := hk.symm
      have hd : k ∣ m := hk ▸ Nat.dvd_mul_left k p
      have pk := lower_of_rough hp2 (rough_factor hr (show p ∣ m from ⟨k,hk⟩))
      obtain ⟨ps,prod,len,primes⟩ := ih k hklt hkpos (rough_factor hr hd)
      refine ⟨p::ps, by simp [prod,hk], by simp [hk,bigOmega_mul_prime hp k hkpos,len], ?_⟩
      intro v hv
      rcases List.mem_cons.mp hv with e | mem
      · exact e ▸ ⟨hp,pk⟩
      · exact primes v mem

/-- On the fourth-root strip the negative composite class factors into exactly three primes. -/
theorem fourth_root_three_primes {N z m : Nat} (hz : 2 ≤ z) (hn : N ≤ z^4)
    (hw : Window N z m) (ho : OddComposite z m) :
    ∃ p q t, (Prime p ∧ z ≤ p) ∧ (Prime q ∧ z ≤ q) ∧ (Prime t ∧ z ≤ t) ∧ m = p*q*t := by
  obtain ⟨hr,hh⟩ := (fourth_root_classes hz hn hw).2.mp ho
  obtain ⟨ps,prod,len,primes⟩ := factor_list (by have := hw.1; omega : 0 < m) hr
  rw [hh] at len
  cases ps with
  | nil => simp at len
  | cons p ps =>
    cases ps with
    | nil => simp at len
    | cons q ps =>
      cases ps with
      | nil => simp at len
      | cons t ps =>
        cases ps with
        | nil =>
          exact ⟨p,q,t,primes p (by simp),primes q (by simp),primes t (by simp),
            by simpa [Nat.mul_assoc] using prod.symm⟩
        | cons a l => simp at len

theorem measured_cubic_extract {N z : Nat} (hz : 2 ≤ z) (hn : N ≤ z^3)
    (room : 4*conv (r N z) (b N z) < score N z) : Goldbach N := by
  have := cubic_identity hz hn
  exact true_primes_of_positive (by grind : 0 < conv (a N z) (a N z))

/-- The lower-bound margin is tested only at the target in question. The
    distribution input quantifies over every positive relative error. -/
theorem bv_eventual_extract (z : Nat → Nat) (I : Rat) (W : Nat → Rat)
    (domain : ∃ M, ∀ N, M ≤ N → N % 2 = 0 → 2 ≤ z N ∧ N ≤ (z N)^3 ∧ 0 < W N)
    (bv : ∀ δ : Rat, 0 < δ → ∃ M, ∀ N, M ≤ N → N % 2 = 0 →
      conv (r N (z N)) (b N (z N)) ≤ (4*I+δ)*W N)
    (η : Rat) (heta : 0 < η) :
    ∃ M, ∀ N, M ≤ N → N % 2 = 0 → (16*I+η)*W N ≤ score N (z N) → Goldbach N := by
  obtain ⟨D,hd⟩ := domain
  obtain ⟨M,hm⟩ := bv (η/8) (by grind)
  refine ⟨max M D, ?_⟩
  intro N h he margin
  obtain ⟨hz,hn,hw⟩ := hd N (by omega) he
  have hu := hm N (by omega) he
  have pos := Rat.mul_pos heta hw
  apply measured_cubic_extract hz hn
  grind

theorem measured_strong_extraction {B start : Nat} (evenB : B % 2 = 0) (overlap : start ≤ B+2)
    (small : ∀ N, 4 ≤ N → N % 2 = 0 → N ≤ B → Goldbach N)
    (tail : ∀ N, start ≤ N → N % 2 = 0 →
      ∃ z, 2 ≤ z ∧ N ≤ z^3 ∧ 4*conv (r N z) (b N z) < score N z) : StrongGoldbach := by
  intro N h he
  by_cases hn : N ≤ B
  · exact small N h he hn
  · obtain ⟨_,hz,hc,room⟩ := tail N (by omega) he
    exact measured_cubic_extract hz hc room

end GoldenRoughChowla1Plus1
