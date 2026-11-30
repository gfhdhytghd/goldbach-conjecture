import SubOneFortiethShort1Plus1.Buchstab

namespace SubOneFortiethShort1Plus1

private theorem strip_le (z k : Nat) {f g : Nat → Nat} (h : ∀ p, f p ≤ g p) :
    strip z f k ≤ strip z g k := by
  induction k with
  | zero => exact Nat.le_refl _
  | succ k ih => exact Nat.add_le_add ih (h _)

private theorem term_le (p n : Nat) {v w : Nat} (h : v ≤ w) :
    term p n v ≤ term p n w := by unfold term; split <;> omega

/-- A credit counts a selected path only while the least-factor branch survives. -/
def selected (z n k : Nat) (take : Nat → Nat → Nat → Bool) :=
  strip z (fun p => term p n <| strip z (fun q =>
    if take p q (n/p/q) then term q (n/p) (sift q (n/p/q)) else 0) (p-z)) k

theorem selected_le (z n k : Nat) (take : Nat → Nat → Nat → Bool) :
    selected z n k take ≤ pairCredit z n k := by
  apply strip_le; intro p; apply term_le; apply strip_le; intro q
  split <;> omega

def band (V p lo hi den : Nat) : Prop := V^lo ≤ p^den ∧ p^den ≤ V^hi
instance (V p lo hi den : Nat) : Decidable (band V p lo hi den) :=
  inferInstanceAs (Decidable (V^lo ≤ p^den ∧ p^den ≤ V^hi))

def triple (V p q m : Nat) : Bool := decide
  (band V p 478 479 1000 ∧ band V q 201 202 1000 ∧ m.Prime)

/-- The four remaining factors have distinct length ranges. Selection is
existential so a repeated witness cannot earn a second credit. -/
def deepPath (V p q m : Nat) : Prop :=
  band V p 385 387 2000 ∧ band V q 59 61 2000 ∧
  ∃ a b d e : Nat, a.Prime ∧ b.Prime ∧ d.Prime ∧ e.Prime ∧
    band V a 509 511 2000 ∧ band V b 459 461 2000 ∧
    band V d 321 323 2000 ∧ band V e 257 267 2000 ∧ a*b*d*e=m

noncomputable def deep (V p q m : Nat) : Bool := by classical exact decide (deepPath V p q m)

def longWeight (n z k : Nat) : Int := (sift z n : Int) - debit z n k
def shortWeight (V n z k : Nat) : Int :=
  longWeight n z k + selected z n k (triple V)

theorem pointwise_weights (V n z k : Nat) (hn : 2 ≤ n) (hZ : z+k ≤ n)
    (hsq : n < (z+k)*(z+k)) :
    longWeight n z k ≤ shortWeight V n z k ∧
    shortWeight V n z k ≤ (if n.Prime then (1 : Int) else 0) := by
  constructor
  · unfold shortWeight; omega
  · exact prime_minorant hn hZ hsq (selected_le z n k _)

theorem long_expansion (V n w j k : Nat) :
    let z := w+j
    let C := selected w n j (deep V)
    longWeight n z k = (sift w n : Int) - debit w n j + C +
      (pairCredit w n j - C : Nat) - debit z n k := by
  have h := two_step w n j
  have hc := selected_le w n j (deep V)
  dsimp [longWeight]; omega

end SubOneFortiethShort1Plus1
