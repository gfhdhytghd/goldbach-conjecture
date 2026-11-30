import Std

namespace Sub7120ShortGoldbach1Plus1

/-- Ordinary primality, formulated with a bounded search over proper divisors. -/
def Prime (p : Nat) : Prop := 2 ≤ p ∧ ∀ d : Fin p, d.val ∣ p → d.val = 1

instance (p : Nat) : Decidable (Prime p) :=
  inferInstanceAs (Decidable (2 ≤ p ∧ ∀ d : Fin p, d.val ∣ p → d.val = 1))

theorem Prime.divisors {p d : Nat} (hp : Prime p) (hd : d ∣ p) : d = 1 ∨ d = p := by
  have := Nat.le_of_dvd (by have := hp.1; omega : 0 < p) hd
  by_cases h : d < p
  · exact .inl (hp.2 ⟨d,h⟩ hd)
  · exact .inr (by omega)

private theorem split_composite {n : Nat} (hn : 2 ≤ n) (hc : ¬Prime n) :
    ∃ d e, 2 ≤ d ∧ 2 ≤ e ∧ d < n ∧ n = d * e := by
  have h : ¬∀ d : Fin n, d.val ∣ n → d.val = 1 := fun t => hc ⟨hn,t⟩
  obtain ⟨d, hd⟩ := Classical.not_forall.mp h
  have hdiv : d.val ∣ n := Classical.byContradiction (fun t => hd (fun h' => (t h').elim))
  obtain ⟨e,he⟩ := hdiv
  have hd1 : d.val ≠ 1 := fun h' => hd (fun _ => h')
  have hd0 : d.val ≠ 0 := by intro h'; simp [h'] at he; omega
  have he2 : 2 ≤ e := by
    cases e with
    | zero => simp at he; omega
    | succ e =>
      cases e with
      | zero => simp at he; have := d.isLt; omega
      | succ e => omega
  exact ⟨d.val,e,by omega,he2,d.isLt,he⟩

theorem exists_prime_divisor {n : Nat} (hn : 2 ≤ n) : ∃ p, Prime p ∧ p ∣ n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hp : Prime n
    · exact ⟨n,hp,Nat.dvd_refl _⟩
    · obtain ⟨d,e,hd,_,hlt,rfl⟩ := split_composite hn hp
      obtain ⟨p,pp,pd⟩ := ih d hlt hd
      exact ⟨p,pp,Nat.dvd_mul_right_of_dvd pd e⟩

private theorem prime_dvd_product {p d e : Nat} (hp : Prime p) (h : p ∣ d * e) :
    p ∣ d ∨ p ∣ e := by
  rcases hp.divisors (Nat.gcd_dvd_left p d) with h1 | h2
  · exact .inr (Nat.Coprime.dvd_of_dvd_mul_left (show Nat.Coprime p d from h1) h)
  · exact .inl (h2 ▸ Nat.gcd_dvd_right p d)

/-- A strict sifting threshold: a divisor equal to z is permitted. -/
def Rough (z m : Nat) : Prop := ∀ p : Fin z, Prime p.val → ¬ p.val ∣ m

instance (z m : Nat) : Decidable (Rough z m) :=
  inferInstanceAs (Decidable (∀ p : Fin z, Prime p.val → ¬ p.val ∣ m))


private theorem rough_of_prime {z p} (hp : Prime p) (hz : z ≤ p) : Rough z p := by
  intro d hd hdvd
  have hd2 := hd.1
  have hlt := d.isLt
  rcases hp.divisors hdvd with he | he <;> omega
private theorem rough_factor {z n d} (hr : Rough z n) (hd : d ∣ n) : Rough z d :=
  fun p hp hpd => hr p hp (Nat.dvd_trans hpd hd)

private theorem lower_of_rough {z d} (hd : 2 ≤ d) (hr : Rough z d) : z ≤ d := by
  obtain ⟨p,pp,pd⟩ := exists_prime_divisor hd
  have := Nat.le_of_dvd (by omega : 0 < d) pd
  by_cases h : p < z
  · exact (hr ⟨p,h⟩ pp pd).elim
  · omega

theorem prime_iff_rough_below_square {z m} (hz : 2 ≤ z) (hm : z ≤ m) (hs : m < z*z) :
    Prime m ↔ Rough z m := by
  refine ⟨fun p => rough_of_prime p hm, ?_⟩
  intro hr
  apply Classical.byContradiction
  intro hc
  obtain ⟨d,e,hd,he,_,rfl⟩ := split_composite (by omega) hc
  have a := lower_of_rough hd (rough_factor hr (Nat.dvd_mul_right d e))
  have b := lower_of_rough he (rough_factor hr (Nat.dvd_mul_left e d))
  exact (Nat.not_le_of_lt hs) (Nat.mul_le_mul a b)

def sift (z n : Nat) : Int := if Rough z n then 1 else 0

def primeIndicator (n : Nat) : Int := if Prime n then 1 else 0

/-- Sum over z ≤ p < y with p prime and p dividing n, once for each divisor. -/
def primeSum (z n : Nat) (f : Nat → Int) : Nat → Int
  | 0 => 0
  | y+1 => primeSum z n f y + if z ≤ y ∧ Prime y ∧ y ∣ n then f y else 0

private theorem rough_next (n p : Nat) :
    Rough (p+1) n ↔ Rough p n ∧ ¬ (Prime p ∧ p ∣ n) := by
  constructor
  · intro h
    exact ⟨fun d hd hh => h ⟨d,by omega⟩ hd hh, fun ⟨hp, hh⟩ => h ⟨p,by omega⟩ hp hh⟩
  · rintro ⟨h,hp⟩ d hd hh
    by_cases eq : d.val = p
    · exact hp ⟨eq ▸ hd, eq ▸ hh⟩
    · exact h ⟨d,by have := d.isLt; omega⟩ hd hh

private theorem rough_div_self {p n : Nat} (hp : Prime p) (hd : p ∣ n) :
    Rough p n ↔ Rough p (n/p) := by
  have prod := Nat.mul_div_cancel' hd
  constructor
  · exact fun hr => rough_factor hr ⟨p,by simpa [Nat.mul_comm] using prod.symm⟩
  · intro h d pp hh
    rw [← prod] at hh
    rcases prime_dvd_product pp hh with dp | dq
    · rcases hp.divisors dp with e | e <;> have := pp.1 <;> have := d.isLt <;> omega
    · exact h d pp dq

private theorem sift_step (p n : Nat) :
    sift (p+1) n = sift p n - if Prime p ∧ p ∣ n then sift p (n/p) else 0 := by
  by_cases h : Prime p ∧ p ∣ n
  · simp [sift, rough_next, h, rough_div_self h.1 h.2]
  · simp [sift, rough_next, h]

private theorem primeSum_empty (z n : Nat) (f : Nat → Int) {y : Nat} (hy : y ≤ z) :
    primeSum z n f y = 0 := by
  induction y with
  | zero => rfl
  | succ y ih => simp [primeSum, ih (by omega), show ¬z ≤ y by omega]

theorem buchstab (z y n : Nat) (h : z ≤ y) :
    sift y n = sift z n - primeSum z n (fun p => sift p (n/p)) y := by
  induction y with
  | zero => simp_all [primeSum]
  | succ y ih =>
    by_cases equal : z = y+1
    · rw [primeSum_empty _ _ _ (by omega), equal, Int.sub_zero]
    · rw [sift_step, primeSum, ih (by omega)]
      by_cases hit : Prime y ∧ y ∣ n <;> simp [show z ≤ y by omega, hit] <;> omega

theorem primeSum_sub (z n y : Nat) (f g : Nat → Int) :
    primeSum z n (fun p => f p - g p) y = primeSum z n f y - primeSum z n g y := by
  induction y with
  | zero => rfl
  | succ y ih =>
    simp only [primeSum, ih]
    split <;> omega

theorem primeSum_le {z n y : Nat} {f g : Nat → Int}
    (h : ∀ p, z ≤ p → p < y → Prime p → p ∣ n → f p ≤ g p) :
    primeSum z n f y ≤ primeSum z n g y := by
  induction y with
  | zero => exact Int.le_refl _
  | succ y ih =>
    have lt := ih (fun p hz hy hp hd => h p hz (by omega) hp hd)
    simp only [primeSum]
    split
    next hh => have := h y hh.1 (by omega) hh.2.1 hh.2.2; omega
    next => omega

/-- The second argument can select a subweight separately for each ordered pair. -/
def twoStep (z y n : Nat) (recover : Nat → Nat → Int) : Int :=
  sift z n - primeSum z n (fun p => sift z (n/p)) y +
    primeSum z n (fun p => primeSum z (n/p) (recover p) p) y

theorem twoStep_identity (z y n : Nat) (h : z ≤ y) :
    twoStep z y n (fun p q => sift q (n/p/q)) = sift y n := by
  rw [buchstab z y n h]
  have eq : primeSum z n (fun p => sift p (n/p)) y =
      primeSum z n (fun p => sift z (n/p) - primeSum z (n/p) (fun q => sift q (n/p/q)) p) y :=
    Int.le_antisymm (primeSum_le (fun p hz _ _ _ => Int.le_of_eq (buchstab z p _ hz)))
      (primeSum_le (fun p hz _ _ _ => Int.le_of_eq (buchstab z p _ hz).symm))
  rw [eq, primeSum_sub, twoStep]
  omega

/-- A lower weight may remove any part of a positive recovery term. -/
theorem twoStep_minorant {z y n : Nat} (h : z ≤ y) {recover : Nat → Nat → Int}
    (sub : ∀ p q, z ≤ p → p < y → Prime p → p ∣ n →
      z ≤ q → q < p → Prime q → q ∣ n/p → recover p q ≤ sift q (n/p/q)) :
    twoStep z y n recover ≤ sift y n := by
  rw [← twoStep_identity z y n h]
  unfold twoStep
  apply Int.add_le_add_left
  exact primeSum_le (fun p hp hy pp dp =>
    primeSum_le (fun q hq hqp pq dq => sub p q hp hy pp dp hq hqp pq dq))


/-- Discard every positive recovery from the two-term expansion. -/
def truncated (z n : Nat) : Int :=
  twoStep z (n.sqrt + 1) n (fun _ _ => 0)

theorem truncated_le_prime {z n : Nat} (hn : 2 ≤ n) (hz : z ≤ n.sqrt + 1) :
    truncated z n ≤ primeIndicator n := by
  have hs := Nat.lt_succ_sqrt n
  have hy : 2 ≤ n.sqrt + 1 := by
    by_cases he : n.sqrt = 0
    · simp [he] at hs; omega
    omega
  have lo : n.sqrt + 1 ≤ n := by
    have bound := Nat.sqrt_le n
    by_cases le : 2 ≤ n.sqrt
    · have := Nat.mul_le_mul_right n.sqrt le; omega
    omega
  have h := twoStep_minorant (n:=n) (recover:=fun _ _ => 0) hz
    (by intro p q _ _ _ _ _ _ _ _; simp [sift]; grind)
  simpa [truncated, sift, primeIndicator, ← prime_iff_rough_below_square hy lo hs] using h

private theorem primeSum_vanish {z n : Nat} {f : Nat → Int} (y : Nat)
    (hf : ∀ p, z ≤ p → Prime p → p ∣ n → f p = 0) : primeSum z n f y = 0 := by
  induction y with
  | zero => rfl
  | succ y ih =>
    simp only [primeSum,ih,Int.zero_add]
    split
    next h => exact hf y h.1 h.2.1 h.2.2
    next => rfl

theorem truncated_rough_support {z n : Nat} (h : ¬Rough z n) : truncated z n = 0 := by
  have quot : ∀ p, z ≤ p → Prime p → p ∣ n → ¬Rough z (n/p) := by
    intro p hz hp hpn hr
    apply h
    intro d pp hd
    have eq := Nat.mul_div_cancel' hpn
    rw [← eq] at hd
    rcases prime_dvd_product pp hd with hd|hd
    · have := hp.divisors hd
      have := pp.1
      have := d.isLt
      omega
    · exact hr d pp hd
  unfold truncated twoStep
  rw [primeSum_vanish _ (fun p hz hp hd => by simp [sift,quot p hz hp hd]),
      primeSum_vanish _ (fun _ _ _ _ => primeSum_vanish _ (by simp))]
  simp [sift,h]

end Sub7120ShortGoldbach1Plus1
