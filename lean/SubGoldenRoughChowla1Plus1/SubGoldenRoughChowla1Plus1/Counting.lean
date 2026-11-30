import SubGoldenRoughChowla1Plus1.Parity

namespace SubGoldenRoughChowla1Plus1

/-- The larger roughness cutoff keeps the original window. -/
noncomputable def resift (N z t : Nat) (i : Fin (N+1)) :=
  indicator (Window N z i.val ∧ Rough t i.val)

noncomputable def smallPrime (N z t : Nat) (i : Fin (N+1)) :=
  indicator (Window N z i.val ∧ Prime i.val ∧ i.val < t)

noncomputable def smallFactor (N z t : Nat) (i : Fin (N+1)) :=
  indicator (Window N z i.val ∧ Semiprime z i.val ∧ ¬ Rough t i.val)

noncomputable def largeFactors (N z t : Nat) (i : Fin (N+1)) :=
  indicator (Window N z i.val ∧ Semiprime z i.val ∧ Rough t i.val)

theorem smaller_prime_cut {p q t : Nat} (hp : Prime p) (hq : Prime q) (hpq : p ≤ q) :
    Rough t (p*q) ↔ t ≤ p := by
  constructor
  · intro hr
    exact lower_of_rough hp.1 (rough_factor hr (Nat.dvd_mul_right ..))
  · intro ht d hd hdvd
    rcases prime_dvd_product hd hdvd with h | h
    · rcases hp.divisors h with one | eq <;> have := d.isLt <;> have := hd.1 <;> omega
    · rcases hq.divisors h with one | eq <;> have := d.isLt <;> have := hd.1 <;> omega

theorem semiprime_partition (N z t : Nat) (i : Fin (N+1)) :
    b N z i = smallFactor N z t i + largeFactors N z t i := by
  classical
  by_cases w : Window N z i.val <;> by_cases s : Semiprime z i.val <;>
    by_cases hr : Rough t i.val <;>
    simp [b,smallFactor,largeFactors,indicator,w,s,hr] <;> decide +kernel

theorem partial_roughness {N z t : Nat} (hz : 2 ≤ z) (ht : z ≤ t) (hc : N ≤ z^3)
    (i : Fin (N+1)) :
    r N z i = resift N z t i + smallPrime N z t i + smallFactor N z t i := by
  classical
  by_cases w : Window N z i.val
  · have low := w.1
    have dich := rough_dichotomy (N := i.val) hz (by have := w.2; omega) low (Nat.le_refl _)
    by_cases prime : Prime i.val
    · have rough := rough_of_prime prime low
      have ns : ¬ Semiprime z i.val := fun h => semiprime_not_prime h prime
      have iff' : Rough t i.val ↔ t ≤ i.val :=
        ⟨fun h => lower_of_rough prime.1 h, fun h => rough_of_prime prime h⟩
      by_cases small : i.val < t <;>
        simp [r,resift,smallPrime,smallFactor,indicator,w,prime,ns,rough,iff',small,
          show (t ≤ i.val) ↔ ¬ i.val < t by omega] <;> decide +kernel
    · have mono (h : Rough t i.val) : Rough z i.val :=
        fun d hd => h ⟨d.val, Nat.lt_of_lt_of_le d.isLt ht⟩ hd
      by_cases s : Semiprime z i.val
      · have hr := dich.mpr (.inr s)
        by_cases rt : Rough t i.val <;>
          simp [r,resift,smallPrime,smallFactor,indicator,w,prime,s,hr,rt] <;> decide +kernel
      · have hr : ¬ Rough z i.val := fun h => (dich.mp h).elim prime s
        have rt := mt mono hr
        simp [r,resift,smallPrime,smallFactor,indicator,w,prime,s,hr,rt] <;> decide +kernel
  · simp [r,resift,smallPrime,smallFactor,indicator,w] <;> decide +kernel

theorem switched_count {N z t : Nat} (hz : 2 ≤ z) (ht : z ≤ t) (hc : N ≤ z^3) :
    conv (r N z) (b N z) = conv (resift N z t) (b N z) +
      conv (smallPrime N z t) (b N z) + conv (smallFactor N z t) (b N z) := by
  rw [funext (partial_roughness hz ht hc)]
  simp only [conv_add_left]

theorem cube_same_parity {N z : Nat} (hz : 2 ≤ z) (hc : N ≤ z^3) :
    let A := a N z; let B := b N z; let R := r N z; let S := signedR N z
    conv A A = (conv R R + conv S S)/2 - conv B B := by
  dsimp only
  have part := funext fun (i : Fin (N+1)) => show r N z i = a N z i + b N z i from by
    have h := (parity_split hz i).1
    rw [(cubic_classes hz hc i).1,(cubic_classes hz hc i).2] at h
    grind
  have signed (i : Fin (N+1)) : signedR N z i = -a N z i + b N z i := by
    have h := (parity_split hz i).2
    rw [(cubic_classes hz hc i).1,(cubic_classes hz hc i).2] at h
    grind
  rw [part,funext signed]
  simp only [conv_add_left,conv_add_right,conv_neg_left,conv_neg_right,
    conv_comm (b N z) (a N z)]
  grind

noncomputable def orderClass (N z k : Nat) (i : Fin (N+1)) :=
  indicator (Window N z i.val ∧ Rough z i.val ∧ bigOmega i.val = k)

theorem fourth_identity {N z : Nat} (hz : 2 ≤ z) (hc : N ≤ z^4) :
    let B := orderClass N z 2; let T := orderClass N z 3; let R := r N z
    4*conv (a N z) (a N z) = score N z - 4*conv R B - 8*conv R T +
      8*conv B T + 4*conv T T ∧ 0 ≤ 8*conv B T + 4*conv T T := by
  dsimp only
  have e (i : Fin (N+1)) : be N z i = orderClass N z 2 i := by
    by_cases w : Window N z i.val
    · simp [be,orderClass,w,(fourth_root_classes hz hc w).1]
    · simp [be,orderClass,w]
  have o (i : Fin (N+1)) : bo N z i = orderClass N z 3 i := by
    by_cases w : Window N z i.val
    · simp [bo,orderClass,w,(fourth_root_classes hz hc w).2]
    · simp [bo,orderClass,w]
  have h := all_order_identity (N := N) hz
  rw [funext e,funext o] at h
  have nonneg (j k : Nat) : 0 ≤ conv (orderClass N z j) (orderClass N z k) :=
    total_nonneg fun _ => Rat.mul_nonneg (indicator_nonneg _) (indicator_nonneg _)
  exact ⟨h,by have := nonneg 2 3; have := nonneg 3 3; grind⟩

theorem extract_at_target {N z : Nat} (hz : 2 ≤ z) (hc : N ≤ z^3)
    (room : 4*conv (r N z) (b N z) < score N z) :
    ∃ p q, Prime p ∧ Prime q ∧ p+q = N := by
  have h := cubic_identity hz hc
  obtain ⟨p,q,hp,hq,eq⟩ := true_primes_of_positive (by grind : 0 < conv (a N z) (a N z))
  exact ⟨p,q,hp,hq,eq.symm⟩

end SubGoldenRoughChowla1Plus1
