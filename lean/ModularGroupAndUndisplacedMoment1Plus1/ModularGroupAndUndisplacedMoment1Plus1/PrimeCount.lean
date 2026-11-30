prelude
import ModularGroupAndUndisplacedMoment1Plus1.Input.Foundation.PrimePowers

namespace AQ5
open TrackQ

def primes (z : Nat) := (List.range (z+1)).filter fun p => decide (Prime p)
def target (z : Nat) := 2*(primes z).prod

theorem mem_primes {p z : Nat} : p ∈ primes z ↔ Prime p ∧ p ≤ z := by
  simp only [primes,List.mem_filter,List.mem_range,decide_eq_true_eq]; constructor <;> rintro ⟨a,b⟩
  · exact ⟨b,by omega⟩
  · exact ⟨by omega,a⟩

private def cap (p z : Nat) : Nat → Nat
  | 0 => 1
  | k+1 => if p^(k+1) ≤ z then p^(k+1) else cap p z k

private theorem cap_bounds {p z : Nat} (hp : 2 ≤ p) (hz : 0 < z) (k : Nat) :
    cap p z k ≤ z ∧ 0 < cap p z k ∧ ∀ j ≤ k, p^j ≤ z → p^j ∣ cap p z k := by
  induction k with
  | zero => simp [cap]; omega
  | succ k ih =>
    by_cases h : p^(k+1) ≤ z
    · simp only [cap,h,ite_true]
      exact ⟨True.intro,Nat.pow_pos (by omega),fun j hj _ => Nat.pow_dvd_pow p hj⟩
    · simp only [cap,h,ite_false]
      refine ⟨ih.1,ih.2.1,fun j hj hjz => ?_⟩
      have : j ≠ k+1 := fun eq => h (eq ▸ hjz)
      exact ih.2.2 _ (by omega) hjz

private theorem strip (p : Nat) (hp : 2 ≤ p) (n : Nat) (hn : 0 < n) :
    ∃ a r : Nat, n=p^a*r ∧ ¬p ∣ r := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h : p ∣ n
    · have smaller := Nat.div_lt_self hn hp
      have pos := Nat.div_pos (Nat.le_of_dvd hn h) (by omega : 0 < p)
      obtain ⟨a,r,e,hr⟩ := ih (n/p) smaller pos
      refine ⟨a+1,r,?_,hr⟩
      have eq := Nat.mul_div_cancel' h
      rw [e] at eq
      rw [Nat.pow_succ]; grind only
    · exact ⟨0,n,by simp,h⟩

private def common (ps : List Nat) (z : Nat) := (ps.map fun p => cap p z z).prod

private theorem covers (ps : List Nat) (z n : Nat) (hn : 0 < n) (hnz : n ≤ z)
    (good : ∀ p ∈ ps, Prime p) (allp : ∀ p, Prime p → p ∣ n → p ∈ ps) :
    n ∣ common ps z := by
  induction ps generalizing n with
  | nil =>
    have : n=1 := by
      apply Classical.byContradiction; intro h
      obtain ⟨p,hp,d⟩ := exists_prime_factor (by omega : 2 ≤ n)
      exact List.not_mem_nil (allp p hp d)
    simp [this]
  | cons p ps ih =>
    have hp := good p (List.mem_cons_self ..)
    obtain ⟨a,r,e,hr⟩ := strip p hp.1 n hn
    have aPos : 0<p^a := Nat.pow_pos (by have := hp.1; omega)
    have rPos : 0<r := Nat.pos_of_mul_pos_left (e ▸ hn)
    have az := Nat.le_trans (Nat.le_mul_of_pos_right (p^a) rPos) (e ▸ hnz)
    have rz := Nat.le_trans (Nat.le_mul_of_pos_left r aPos) (e ▸ hnz)
    have aj : a ≤ z := by
      cases a with
      | zero => omega
      | succ a => have := (power_bounds hp a).2; omega
    have hpow := (cap_bounds hp.1 (by omega : 0<z) z).2.2 a aj az
    have hrest := ih r rPos rz (fun q hq => good q (List.mem_cons_of_mem p hq)) (by
      intro q hq dq
      have dn : q ∣ n := e ▸ Nat.dvd_trans dq (Nat.dvd_mul_left r (p^a))
      rcases List.mem_cons.mp (allp q hq dn) with he | hm
      · exact False.elim (hr (he ▸ dq))
      · exact hm)
    rw [e]
    exact Nat.mul_dvd_mul hpow hrest

theorem prod_bounds (ps : List Nat) (lo hi : Nat) (ok : ∀ p ∈ ps, lo ≤ p ∧ p ≤ hi) :
    lo^ps.length ≤ ps.prod ∧ ps.prod ≤ hi^ps.length := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    have h := ok p (List.mem_cons_self ..)
    have b := ih (fun q hq => ok q (List.mem_cons_of_mem p hq))
    simp only [List.length_cons,List.prod_cons,Nat.pow_succ']
    exact ⟨Nat.mul_le_mul h.1 b.1,Nat.mul_le_mul h.2 b.2⟩

private def rise (k : Nat) : Nat → Nat
  | 0 => k
  | n+1 => rise k n*(k+n+1)

private theorem rise_shift (n k : Nat) : rise (k+1) n*k = rise k n*(k+n+1) := by
  induction n with
  | zero => simp [rise]; grind only
  | succ n ih =>
    simp only [rise]
    have := congrArg (·*(k+n+2)) ih
    grind only

private def fact : Nat → Nat
  | 0 => 1
  | n+1 => fact n*(n+1)

-- A finite difference of integer quotients. The identity below proves positivity.
private def diff (L : Nat) : Nat → Nat → Int
  | 0,k => (L/k : Nat)
  | n+1,k => diff L n k - diff L n (k+1)

private theorem diff_value (L n k : Nat) (hk : 0 < k)
    (mult : ∀ j, k ≤ j → j ≤ k+n → j ∣ L) :
    diff L n k * (rise k n : Int) = (L:Int)*(fact n : Int) := by
  induction n generalizing k with
  | zero =>
    have h := Nat.div_mul_cancel (mult k (by omega) (by omega))
    simpa [diff,rise,fact] using congrArg Int.ofNat h
  | succ n ih =>
    have first := ih k hk (fun j h₁ h₂ => mult j h₁ (by omega))
    have next := ih (k+1) (by omega) (fun j h₁ h₂ => mult j (by omega) (by omega))
    have glue : (rise (k+1) n : Int)*k = (rise k n : Int)*(k+n+1) := by exact_mod_cast rise_shift n k
    have left := congrArg (·*((k:Int)+n+1)) first
    have right := congrArg (·*(k:Int)) next
    have changeBase := congrArg (fun v : Int => diff L n (k+1)*v) glue
    simp only [diff,rise,fact,Int.natCast_mul,Int.natCast_add,Int.natCast_one]
    grind only

private theorem rise_lower (n k : Nat) (hk : n < k) : 2^n*fact n ≤ rise k n := by
  induction n with
  | zero => simp [rise,fact]; omega
  | succ n ih =>
    have step := Nat.mul_le_mul (ih (by omega)) (show 2*(n+1) ≤ k+n+1 by omega)
    simp only [rise,fact,Nat.pow_succ]
    grind only

/-- An interval of denominators forces exponential size for any common multiple. -/
theorem common_lower (n L : Nat) (hL : 0 < L)
    (mult : ∀ j, n+1 ≤ j → j ≤ 2*n+1 → j ∣ L) : 2^n ≤ L := by
  have eq := diff_value L n (n+1) (by omega) (fun j h₁ h₂ => mult j h₁ (by omega))
  have fp : ∀ m, 0 < fact m := by
    intro m; induction m with
    | zero => decide
    | succ m ih => exact Nat.mul_pos ih (by omega)
  have low := rise_lower n (n+1) (by omega)
  have rp := Nat.lt_of_lt_of_le (Nat.mul_pos (Nat.two_pow_pos _) (fp n)) low
  have pos : 0 < diff L n (n+1) := by
    apply Int.pos_of_mul_pos_left (b := (rise (n+1) n : Int))
    · rw [eq]; exact Int.mul_pos (by omega) (by have := fp n; omega)
    · omega
  have big := Int.mul_le_mul_of_nonneg_right (show 1 ≤ diff L n (n+1) by omega)
    (show (0:Int) ≤ rise (n+1) n by omega)
  have bound : rise (n+1) n ≤ L*fact n := by
    simp only [Int.one_mul,eq,← Int.natCast_mul] at big; omega
  exact Nat.le_of_mul_le_mul_right (Nat.le_trans low bound) (fp n)

/-- A Chebyshev lower bound with no hypothesis about the distribution of primes. -/
theorem count_lower {z : Nat} (hz : 2 ≤ z) :
    z ≤ 4*(primes z).length*(z.log2+1) := by
  let ps := primes z
  let n := (z-1)/2
  let L := common ps z
  have good (p) (hp : p ∈ ps) := (mem_primes.mp hp).1
  have cover (j) (hj : 0<j) (hjz : j≤z) : j ∣ L :=
    covers ps z j hj hjz good (fun p hp hd => mem_primes.mpr ⟨hp,Nat.le_trans (Nat.le_of_dvd hj hd) hjz⟩)
  have bounds := prod_bounds (ps.map fun p => cap p z z) 1 z (by
    intro q hq; obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hq
    have b := cap_bounds (good p hp).1 (by omega : 0<z) z
    exact ⟨b.2.1,b.1⟩)
  simp only [List.length_map,Nat.one_pow] at bounds
  have lp : 0<L := bounds.1
  have two := common_lower n L lp (fun j h₁ h₂ => cover j (by omega) (by dsimp [n] at h₂; omega))
  have capz := Nat.pow_le_pow_left (Nat.le_of_lt (Nat.lt_log2_self (n:=z))) ps.length
  have bound : 2^n ≤ 2^((z.log2+1)*ps.length) := by
    rw [Nat.pow_mul]; exact Nat.le_trans two (Nat.le_trans bounds.2 capz)
  have nle := (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp bound
  have nz : 0<ps.length := List.length_pos_of_mem ((mem_primes (p:=2)).mpr ⟨by decide,hz⟩)
  change z ≤ 4*ps.length*(z.log2+1)
  have pos : 0 < (z.log2+1)*ps.length := Nat.mul_pos (by omega) nz
  have e : 4*ps.length*(z.log2+1) = 4*((z.log2+1)*ps.length) := by grind only
  rw [e]; dsimp [n] at nle; omega

end AQ5
