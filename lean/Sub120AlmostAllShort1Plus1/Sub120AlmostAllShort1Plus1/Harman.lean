import Sub120AlmostAllShort1Plus1.Prime

namespace Sub120AlmostAllShort1Plus1.Harman

/-- The list is in increasing order and contains the tested prime divisors. -/
def divisors (Y n : Nat) :=
  (List.range n).filter fun p => decide (p.Prime ∧ p*p ≤ 2*Y ∧ p ∣ n)

def smallPrimes (z : Nat) := (List.range z).filter fun p => decide p.Prime

def sift (ps : List Nat) (n : Nat) : Int :=
  if ps.any (fun p => decide (p ∣ n)) then 0 else 1

theorem sift_bounds (ps : List Nat) (n : Nat) : 0 ≤ sift ps n ∧ sift ps n ≤ 1 := by
  unfold sift; split <;> decide

private theorem sift_cons (p n : Nat) (ps : List Nat) :
    sift (p::ps) n = sift ps n - (if p ∣ n then sift ps n else 0) := by
  by_cases h : p ∣ n <;> simp [sift,h]

/-- Inclusion-exclusion with product budget. Stop the current node at 0 or 1
when its next prime would exceed the remaining budget. Both children have
smaller lists. The inclusion child divides the remaining budget by its prime. -/
def envelope (upper : Bool) (D n : Nat) : List Nat → Int
  | [] => 1
  | p::ps =>
    if D < p then (if upper then 1 else 0)
    else envelope upper D n ps - (if p ∣ n then envelope (!upper) (D/p) n ps else 0)

theorem envelope_sandwich (ps : List Nat) (D n : Nat) :
    envelope false D n ps ≤ sift ps n ∧ sift ps n ≤ envelope true D n ps := by
  induction ps generalizing D with
  | nil => simp [envelope,sift]
  | cons p ps ih =>
    have a := ih D
    have b := ih (D/p)
    have c := sift_bounds (p::ps) n
    by_cases stop : D < p
    · simpa [envelope,stop] using c
    · rw [sift_cons]
      by_cases h : p ∣ n <;> simp [envelope,stop,h] <;> omega

private theorem small_factor {n : Nat} (hn : 2 ≤ n) (hc : ¬ n.Prime) :
    ∃ s, s.Prime ∧ s < n ∧ s*s ≤ n ∧ s ∣ n := by
  obtain ⟨p,hp,hlt,k,hk⟩ := composite_prime_divisor hn hc
  have p2 := hp.1
  have k2 : 2 ≤ k := by
    cases k with
    | zero => simp_all
    | succ k => cases k with
      | zero => simp_all
      | succ k => omega
  by_cases h : p ≤ k
  · exact ⟨p,hp,hlt,hk ▸ Nat.mul_le_mul_left p h,⟨k,hk⟩⟩
  · obtain ⟨s,sp,sk⟩ := has_prime_divisor k2
    have sle := Nat.le_of_dvd (by omega : 0<k) sk
    exact ⟨s,sp,by omega,hk ▸ Nat.mul_le_mul (by omega) sle,
      Nat.dvd_trans sk ⟨p,by rwa [Nat.mul_comm]⟩⟩

theorem divisors_empty {n Y : Nat} (h : 2 ≤ n) (hn : n ≤ 2*Y) :
    divisors Y n = [] ↔ n.Prime := by
  constructor
  · intro empty
    apply Classical.byContradiction
    intro hc
    obtain ⟨p,hp,lt,small,dvd⟩ := small_factor h hc
    have mem : p ∈ divisors Y n := by simp [divisors,lt,hp,Nat.le_trans small hn,dvd]
    simp [empty] at mem
  · intro prime
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro p mem
    simp [divisors] at mem
    have one : p = 1 := prime.2 ⟨p,mem.1⟩ mem.2.2.2
    have two := mem.2.1.1
    omega

/-- A positive second-step leaf per divisor after the least one. -/
def kept (ds : List Nat) (keep : Nat → Nat → Bool) : Nat :=
  match ds with
  | [] => 0
  | least::others => (others.filter (keep least)).length

theorem order_two (ds : List Nat) (keep : Nat → Nat → Bool) :
    1-(ds.length:Int)+(kept ds keep:Int) ≤ (if ds.isEmpty then 1 else 0) := by
  cases ds with
  | nil => simp [kept]
  | cons s ps =>
    have h := List.length_filter_le (keep s) ps
    simp [kept]
    omega

theorem all_leaves (ds : List Nat) :
    1-(ds.length:Int)+(kept ds (fun _ _ => true):Int) = (if ds.isEmpty then 1 else 0) := by
  cases ds with
  | nil => simp [kept]
  | cons p ps =>
    have f : ps.filter (fun _ => true) = ps := List.filter_eq_self.mpr (by simp)
    simp [kept,f]; omega

def raw (Y z n : Nat) (keep : Nat → Nat → Bool) : Int :=
  if 2 ≤ n ∧ Y < n ∧ n ≤ 2*Y then
    sift (smallPrimes z) n *
      (1-((divisors Y n).length:Int)+(kept (divisors Y n) keep:Int))
  else 0

def target (Y n : Nat) : Int := if Y<n ∧ n≤2*Y ∧ n.Prime then 1 else 0

theorem raw_minorant (Y z n : Nat) (keep : Nat → Nat → Bool) :
    raw Y z n keep ≤ target Y n := by
  unfold raw target
  split
  next h =>
    have b := order_two (divisors Y n) keep
    by_cases hp : n.Prime
    · have en := (divisors_empty h.1 h.2.2).mpr hp
      simp [en,kept,h.2.1,h.2.2,hp]; exact (sift_bounds _ _).2
    · have ne := fun e => hp ((divisors_empty h.1 h.2.2).mp e)
      have notEmpty : (divisors Y n).isEmpty = false := List.isEmpty_eq_false_iff.mpr ne
      simp only [notEmpty,Bool.false_eq_true,ite_false] at b
      simp only [hp,and_false,ite_false]
      unfold sift; split <;> simp_all
  next => split <;> decide

private theorem sum_upper (ds : List Nat) (small : List Nat) (levels : Nat → Nat) (n : Nat) :
    (ds.length:Int)*sift small n ≤ (ds.map (fun p => envelope true (levels p) n small)).sum := by
  induction ds with
  | nil => simp
  | cons p ds ih =>
    have h := (envelope_sandwich small (levels p) n).2
    simp
    grind

/-- Replace the initial rough indicator from below and each subtracted
indicator from above. Retained recoveries still use the exact sift.
For p at least z, roughness at primes below z is the same on n and n/p. -/
def comparison (Y z D n : Nat) (levels : Nat → Nat) (keep : Nat → Nat → Bool) : Int :=
  if 2 ≤ n ∧ Y<n ∧ n≤2*Y then
    let small := smallPrimes z
    let ds := (divisors Y n).filter (fun p => decide (z ≤ p))
    envelope false D n small - (ds.map (fun p => envelope true (levels p) n small)).sum +
       sift small n * (kept ds keep:Int)
  else 0

private theorem filter_rough {Y z n : Nat} (h : sift (smallPrimes z) n ≠ 0) :
    ((divisors Y n).filter fun p => decide (z ≤ p)) = divisors Y n := by
  apply List.filter_eq_self.mpr
  intro p mem
  simp [divisors] at mem
  apply decide_eq_true
  apply Classical.byContradiction
  intro lt
  have found : (smallPrimes z).any (fun d => decide (d ∣ n)) = true :=
    List.any_eq_true.mpr ⟨p,by simp [smallPrimes,mem.2.1]; omega,decide_eq_true mem.2.2.2⟩
  exact h (by simp [sift,found])

theorem comparison_le_raw (Y z D n : Nat) (levels : Nat → Nat) (keep : Nat → Nat → Bool) :
    comparison Y z D n levels keep ≤ raw Y z n keep := by
  unfold comparison raw
  split
  next h =>
    dsimp only
    let ds := (divisors Y n).filter (fun p => decide (z ≤ p))
    have l := (envelope_sandwich (smallPrimes z) D n).1
    have u := sum_upper ds (smallPrimes z) levels n
    by_cases e : sift (smallPrimes z) n = 0
    · simp [e,ds] at *; omega
    · have eq := filter_rough (Y:=Y) e
      simp only [ds,eq] at *
      grind
  next => exact Int.le_refl 0

theorem comparison_minorant (Y z D n : Nat) (levels : Nat → Nat) (keep : Nat → Nat → Bool) :
    comparison Y z D n levels keep ≤ target Y n :=
  Int.le_trans (comparison_le_raw Y z D n levels keep) (raw_minorant Y z n keep)

theorem envelope_local (ps : List Nat) {D n r : Nat} (upper : Bool)
    (agree : ∀ p ∈ ps, p ≤ D → (p ∣ n ↔ p ∣ r)) :
    envelope upper D n ps = envelope upper D r ps := by
  induction ps generalizing D upper with
  | nil => rfl
  | cons p ps ih =>
    have left := ih upper (D:=D) (fun s hs h => agree s (by simp [hs]) h)
    have right := ih (!upper) (D:=D/p) (fun s hs h => agree s (by simp [hs]) (Nat.le_trans h (Nat.div_le_self ..)))
    by_cases stop : D < p
    · simp [envelope,stop]
    · have div := agree p (by simp) (by omega)
      simp [envelope,stop,left,right,div]

def tripleCut (sMin tMin uMin n least outer : Nat) : Bool :=
  let other := n/(least*outer)
  let mid := min outer other
  let big := max outer other
  decide (least*mid*big=n ∧ least.Prime ∧ mid.Prime ∧ big.Prime ∧
    sMin≤least ∧ tMin≤mid ∧ uMin≤big ∧ least<mid ∧ mid<big)

theorem triple_cut_minorants (Y z D sMin tMin uMin n : Nat) (levels : Nat → Nat) :
    comparison Y z D n levels (tripleCut sMin tMin uMin n) ≤ target Y n ∧
    raw Y z n (tripleCut sMin tMin uMin n) ≤ target Y n :=
  ⟨comparison_minorant ..,raw_minorant ..⟩

end Sub120AlmostAllShort1Plus1.Harman
