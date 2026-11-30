import Sub5535TypeI2Centered1Plus1.Certificate
import Sub5535TypeI2Centered1Plus1.Arithmetic
import Init.Data.Nat.Sqrt.Lemmas

namespace AN3Sieve
def exponentIndex (x p : Nat) : Nat :=
  (((List.range (Grid.scale+1)).reverse).find? fun j => x^j ≤ p^Grid.scale).getD 0

def sieveCut (x : Nat) : Nat :=
  ((List.range (x+2)).find? fun k => x^Grid.z ≤ k^Grid.scale).getD (x+1)

def leastPrime (n : Nat) : Nat :=
  ((List.range (n+1)).find? fun p => decide (Prime p ∧ p ∣ n)).getD n

def slabTag (index pos : Nat) : Grid.Steps → Nat
  | [] => 0
  | (stop,tag)::rest =>
    if index < stop then (if pos ≤ index then tag else 0)
    else slabTag index stop rest

def locate (pi qi a b w : Nat) : Grid.Cover → Nat × Grid.Cover
  | .fork sw nw se ne =>
    let h := w/2
    if pi < a+h then
      if qi < b+h then locate pi qi a b h sw else locate pi qi a (b+h) h nw
    else if qi < b+h then locate pi qi (a+h) b h se else locate pi qi (a+h) (b+h) h ne
  | leaf => (b,leaf)

def selected (x p q : Nat) : Nat × Grid.Cover :=
  let pi := exponentIndex x p
  let qi := exponentIndex x q
  if Grid.z ≤ pi && pi < Grid.z+Grid.rootWidth && Grid.z ≤ qi && qi < Grid.z+Grid.rootWidth then
    match Grid.blocks.flatten.find? (fun t =>
      t.a≤pi && pi<t.a+t.width && t.b≤qi && qi<t.b+t.width) with
    | none => (0,.plain)
    | some t => locate pi qi t.a t.b t.width (t.plan.getD .plain)
  else (0,.plain)

def properComposite (n : Nat) : Bool := 2 ≤ n && !decide (Prime n)

def deepFactors (x h : Nat) : List Grid.Box → Bool
  | [] => decide (2≤h)
  | b::bs =>
      let r := leastPrime h
      let i := exponentIndex x r
      properComposite h && b.lo≤i && i<b.hi && deepFactors x (h/r) bs

def shallowKeep (x h b : Nat) (steps : Grid.Steps) : Bool :=
  let r := leastPrime h
  let tag := slabTag (exponentIndex x r) b steps
  properComposite h && 1<tag && (tag<16384 || properComposite (h/r))

def containsPrime (x p : Nat) (b : Grid.Box) : Bool :=
  let i := exponentIndex x p
  b.lo ≤ i && i < b.hi

def expandedKeep (x h r v : Nat) (box : Grid.DeepBox) : Bool :=
  match box.inner with
  | a::b::more => containsPrime x r a && containsPrime x v b && deepFactors x (h/r/v) more
  | _ => false

def recovery (x z q h : Nat) (entry : Nat × Grid.Cover) : Int :=
  match entry.2 with
  | .direct _ => sift q h
  | .expand _ _ tail boxes =>
    twoStep z q h fun r v =>
      if 0 < slabTag (exponentIndex x r) Grid.z tail || boxes.any (expandedKeep x h r v) then sift v (h/r/v) else 0
  | .recover steps =>
    if shallowKeep x h entry.1 steps then sift q h else 0
  | .boost steps boxes =>
    if (steps.any fun ss => shallowKeep x h entry.1 ss) || boxes.any (fun v => deepFactors x h v.inner)
    then sift q h else 0
  | _ => 0

private theorem sift_nonnegative (z n : Nat) : 0 ≤ sift z n := by
  unfold sift
  split <;> decide

theorem recovery_le {x z q h : Nat} (hz : z ≤ q) (entry : Nat × Grid.Cover) :
    recovery x z q h entry ≤ sift q h := by
  obtain ⟨b,leaf⟩ := entry
  cases leaf <;> simp only [recovery]
  all_goals first
    | exact Int.le_refl _
    | exact sift_nonnegative _ _
    | (split <;> first | exact Int.le_refl _ | exact sift_nonnegative _ _)
    | (apply twoStep_minorant hz; intros; split <;> first | exact Int.le_refl _ | exact sift_nonnegative _ _)

def weight (x n : Nat) : Int :=
  let z := sieveCut x
  let y := x.sqrt+1
  if z ≤ y ∧ 2 ≤ y ∧ y ≤ n ∧ n ≤ x then
    twoStep z y n (fun p q => recovery x z q (n/p/q) (selected x p q))
  else 0

theorem weight_le_prime (x n : Nat) : weight x n ≤ primeIndicator n := by
  dsimp only [weight]
  split
  next h =>
    have eq : primeIndicator n = sift (x.sqrt+1) n := by
      simp only [primeIndicator,sift,prime_iff_rough_below_square h.2.1 h.2.2.1
        (Nat.lt_of_le_of_lt h.2.2.2 (Nat.lt_succ_sqrt x))]
    rw [eq]
    apply twoStep_minorant h.1
    intro p q _ _ _ _ hq _ _ _
    exact recovery_le hq _
  next => simp [primeIndicator]; split <;> decide


end AN3Sieve
