import Sub055AlmostAllShort1Plus1.Prime

namespace Sub055AlmostAllShort1Plus1.Buchstab

def divisors (n : Nat) :=
  (List.range n).filter fun p => decide (p.Prime ∧ p ∣ n)

theorem mem_divisors {p n : Nat} : p ∈ divisors n ↔ p < n ∧ p.Prime ∧ p ∣ n := by
  simp [divisors]

theorem empty_iff {n : Nat} (hn : 2 ≤ n) : divisors n = [] ↔ n.Prime := by
  constructor
  · intro h
    apply Classical.byContradiction; intro hc
    obtain ⟨p,pp,pn,pd⟩ := composite_prime_divisor hn hc
    have m := mem_divisors.mpr ⟨pn,pp,pd⟩
    simp [h] at m
  · intro hp
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro p h
    obtain ⟨hlt,hp',hd⟩ := mem_divisors.mp h
    have eq : p = 1 := hp.2 ⟨p,hlt⟩ hd
    have := hp'.1
    omega

def rough (z n : Nat) : Bool :=
  (List.range z).all fun p => !decide (p.Prime ∧ p ∣ n)

def pairs : Nat → Nat
  | 0 => 0
  | k+1 => pairs k + k

def triples : Nat → Nat
  | 0 => 0
  | k+1 => triples k + pairs k

/-- Retain the order-four positive term only when its product is the argument. -/
def truncation (ds : List Nat) (n : Nat) : Int :=
  let k := ds.length
  1 - (k:Int) + (pairs k:Int) - (triples k:Int) +
    (if k = 4 ∧ ds.prod = n then 1 else 0)

theorem bonferroni (k : Nat) :
    1 - ((k+1:Nat):Int) + (pairs (k+1):Int) - (triples (k+1):Int)
      = -(triples k:Int) := by simp [pairs,triples]; omega

theorem composite_weight {ds : List Nat} (h : ds ≠ []) (n : Nat) :
    truncation ds n ≤ 0 := by
  cases e : ds.length with
  | zero => simp_all
  | succ k =>
    unfold truncation
    simp only [e,bonferroni]
    split
    · rename_i hit
      have : k = 3 := by omega
      subst k
      decide
    · omega

def raw (z n : Nat) : Int :=
  if 2 ≤ n ∧ rough z n then truncation (divisors n) n else 0

theorem minorant (z n : Nat) : raw z n ≤ (if n.Prime then 1 else 0) := by
  unfold raw
  split
  · rename_i ok
    by_cases h : n.Prime
    · simp [h,(empty_iff ok.1).mpr h,truncation,pairs,triples]
    · simpa [h] using composite_weight (fun e => h ((empty_iff ok.1).mp e)) n
  · split <;> decide

theorem five_factor_loss {ds : List Nat} (n : Nat) (h : ds.length = 5) :
    truncation ds n = -4 := by simp [truncation,h]; decide

theorem four_factor_recovery {ds : List Nat} (n : Nat) (h : ds.length = 4) (e : ds.prod = n) :
    truncation ds n = 0 := by simp [truncation,h,e]; decide

end Sub055AlmostAllShort1Plus1.Buchstab
