import Sub143PublishedShortGoldbach1Plus1.Reverse
import Sub143PublishedShortGoldbach1Plus1.Moments

namespace Sub143PublishedShortGoldbach1Plus1

def primeList (U h : Nat) := (window U h).filter fun p => decide p.Prime

abbrev Selector := Nat → Nat → Nat → Action

def sieveSum (sel : Selector) (z k : Nat) (xs : List Nat) :=
  (xs.map (fun n => minorant sel z n k)).sum

def lostSum (sel : Selector) (z k : Nat) (xs : List Nat) :=
  (xs.map (fun n => totalLoss sel z n k)).sum

def inSieveRange (z k : Nat) (xs : List Nat) :=
  ∀ n ∈ xs, 2≤n ∧ z+k≤n ∧ n<(z+k)*(z+k)

theorem sum_ledger (sel : Selector) (z k : Nat) (xs : List Nat) (H : inSieveRange z k xs) :
    sieveSum sel z k xs + lostSum sel z k xs = (xs.filter (fun n => decide n.Prime)).length := by
  induction xs with
  | nil => simp [sieveSum, lostSum]
  | cons n ns ih =>
    obtain ⟨hn,hz,hs⟩ := H n (by simp)
    have ht := ih (fun m hm => H m (by simp [hm]))
    have he := prime_ledger sel hn hz hs
    by_cases hp : n.Prime <;> simp [sieveSum, lostSum, hp] at * <;> omega

/-- Norm is the desired short-window scale h/log V. Ratio changes the length
of a reference count to the length of the short count. The three analytic
bounds are the PNT, the reference loss integral, and branch comparison. -/
structure ComparedRow (U h : Nat) where
  select : Selector
  z : Nat
  steps : Nat
  reference : List Nat
  norm : Rat
  ratio : Rat
  norm_pos : 0<norm
  ratio_nonneg : 0≤ratio
  rangeReference : inSieveRange z steps reference
  rangeShort : inSieveRange z steps (window U h)
  pnt : norm*(999/1000) ≤ ratio*((reference.filter (fun n => decide n.Prime)).length : Rat)
  debit : ratio*(lostSum select z steps reference : Rat) ≤ norm*(944191237/1000000000 + 1/1000)
  compare : ratio*(sieveSum select z steps reference : Rat) ≤
    (sieveSum select z steps (window U h) : Rat) + norm/1000

theorem short_count {U h : Nat} (R : ComparedRow U h) :
    R.norm/100 ≤ ((primeList U h).length : Rat) := by
  have hh := sum_ledger R.select R.z R.steps (window U h) R.rangeShort
  have hr := sum_ledger R.select R.z R.steps R.reference R.rangeReference
  have lift (xs : List Nat) (he : sieveSum R.select R.z R.steps xs + lostSum R.select R.z R.steps xs =
      (xs.filter (fun n => decide n.Prime)).length) :
      (sieveSum R.select R.z R.steps xs : Rat)+(lostSum R.select R.z R.steps xs : Rat) =
        ((xs.filter (fun n => decide n.Prime)).length : Rat) := by
    have := congrArg (fun a : Int => (a : Rat)) he
    simpa only [Rat.intCast_add, Rat.intCast_natCast] using this
  have hshort := lift _ hh
  have href := lift _ hr
  have hm := congrArg (R.ratio * ·) href
  have hp := R.pnt
  have hl := R.debit
  have hc := R.compare
  have hn := R.norm_pos
  have hnon : (0:Rat) ≤ (lostSum R.select R.z R.steps (window U h) : Rat) :=
    Rat.natCast_nonneg
  unfold primeList
  grind

end Sub143PublishedShortGoldbach1Plus1
