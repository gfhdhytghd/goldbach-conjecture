import Std

namespace ChenBonferroniGRH

/-- Finite weighted sums. Lists allow repeated observations and arbitrary event types. -/
def total (xs : List α) (f : α → Rat) : Rat :=
  match xs with
  | [] => 0
  | x :: tail => f x + total tail f

theorem total_mono (xs : List α) {f g : α → Rat}
    (h : ∀ x ∈ xs, f x ≤ g x) : total xs f ≤ total xs g := by
  induction xs with
  | nil => exact Rat.le_refl
  | cons x xs ih =>
    have h₁ := h x (by simp)
    have h₂ := ih (fun i hi => h i (by simp [hi]))
    simp only [total]
    grind

theorem total_add (xs : List α) (f g : α → Rat) :
    total xs (fun x => f x + g x) = total xs f + total xs g := by
  induction xs <;> simp [total, *] <;> grind

theorem total_scale (xs : List α) (c : Rat) (f : α → Rat) :
    total xs (fun x => c * f x) = c * total xs f := by
  induction xs <;> simp [total, *, Rat.mul_add]

def mass (g : ι → Rat) : List ι → Rat
  | [] => 1
  | i :: is => g i * mass g is

def avoid (g : ι → Rat) (is : List ι) : Rat := mass (fun i => 1 - g i) is

/-- The coefficient of t^k in ∏(1+gᵢ t). -/
def elem (g : ι → Rat) : List ι → Nat → Rat
  | [], 0 => 1
  | [], _+1 => 0
  | _ :: _, 0 => 1
  | i :: is, k+1 => elem g is (k+1) + g i * elem g is k

@[simp] theorem elem_zero (g : ι → Rat) (is : List ι) : elem g is 0 = 1 := by
  cases is <;> rfl

/-- Inclusion-exclusion over all subsets of size at most k, with no restriction on f. -/
def ie : List ι → Nat → (List ι → Rat) → Rat
  | [], _, f => f []
  | _ :: _, 0, f => f []
  | i :: is, k+1, f => ie is (k+1) f - ie is k (fun s => f (i::s))

/-- Unsigned sum over precisely the same subsets. -/
def envelope : List ι → Nat → (List ι → Rat) → Rat
  | [], _, f => f []
  | _ :: _, 0, f => f []
  | i :: is, k+1, f => envelope is (k+1) f + envelope is k (fun s => f (i::s))

def partialSum (g : ι → Rat) : List ι → Nat → Rat
  | [], _ => 1
  | _ :: _, 0 => 1
  | i :: is, k+1 => partialSum g is (k+1) - g i * partialSum g is k

theorem ie_product (is : List ι) (g : ι → Rat) (k : Nat) (v : Rat) :
    ie is k (fun s => v * mass g s) = v * partialSum g is k := by
  induction is generalizing k v with
  | nil => simp [ie, mass, partialSum]
  | cons i is ih =>
    cases k with
    | zero => simp [ie, mass, partialSum]
    | succ k =>
      simp only [ie, mass, partialSum, ← Rat.mul_assoc, ih]
      grind

theorem adjacent_difference (g : ι → Rat) (is : List ι) (k : Nat) :
    partialSum g is (k+1) - partialSum g is k = (-1 : Rat)^(k+1) * elem g is (k+1) := by
  induction is generalizing k with
  | nil => simp [partialSum, elem]; grind
  | cons i is ih =>
    cases k with
    | zero =>
      have h := ih 0
      have h0 : partialSum g is 0 = 1 := by cases is <;> rfl
      simp only [partialSum, elem, elem_zero, Rat.mul_one] at *
      grind
    | succ k =>
      have h₁ := ih (k+1)
      have h₂ := ih k
      simp only [partialSum, elem]
      rw [Rat.pow_succ (-1) (k+1)] at h₁ ⊢
      grind

theorem avoid_unit (is : List ι) (g : ι → Rat) (hg : ∀ i ∈ is, 0 ≤ g i ∧ g i ≤ 1) :
    0 ≤ avoid g is ∧ avoid g is ≤ 1 := by
  induction is with
  | nil => exact ⟨show (0 : Rat) ≤ 1 by decide, Rat.le_refl⟩
  | cons i is ih =>
    obtain ⟨ha,hb⟩ := hg i (by simp)
    obtain ⟨h₁,h₂⟩ := ih (fun j hj => hg j (by simp [hj]))
    change 0 ≤ (1-g i) * avoid g is ∧ (1-g i) * avoid g is ≤ 1
    have h₃ := Rat.mul_le_mul_of_nonneg_right (show 1-g i ≤ 1 by grind) h₁
    exact ⟨Rat.mul_nonneg (by grind) h₁, by grind⟩

theorem product_bonferroni (is : List ι) (g : ι → Rat)
    (hg : ∀ i ∈ is, 0 ≤ g i ∧ g i ≤ 1) (k : Nat) :
    avoid g is ≤ partialSum g is (2*k) ∧ partialSum g is (2*k+1) ≤ avoid g is := by
  induction is generalizing k with
  | nil => exact ⟨Rat.le_refl, Rat.le_refl⟩
  | cons i is ih =>
    have ht : ∀ j ∈ is, 0 ≤ g j ∧ g j ≤ 1 := fun j hj => hg j (by simp [hj])
    have hi := (hg i (by simp)).1
    obtain ⟨hu,hl⟩ := ih ht k
    change _ ∧ partialSum g is (2*k+1) - g i * partialSum g is (2*k) ≤ (1-g i)*avoid g is
    constructor
    · cases k with
      | zero => exact (avoid_unit _ _ hg).2
      | succ k =>
        have hprec := (ih ht k).2
        have hm := Rat.mul_le_mul_of_nonneg_left hprec hi
        change (1-g i)*avoid g is ≤ partialSum g is (2*k+2) - g i * partialSum g is (2*k+1)
        grind
    · have hm := Rat.mul_le_mul_of_nonneg_left hu hi
      grind

def indicator (p : Bool) : Rat := if p then 1 else 0

theorem weighted_bonferroni (xs : List α) (is : List ι) (E : ι → α → Bool)
    (w : α → Rat) (hw : ∀ x ∈ xs, 0 ≤ w x) (k : Nat) :
    total xs (fun x => w x * partialSum (fun i => indicator (E i x)) is (2*k+1)) ≤
      total xs (fun x => w x * avoid (fun i => indicator (E i x)) is) ∧
    total xs (fun x => w x * avoid (fun i => indicator (E i x)) is) ≤
      total xs (fun x => w x * partialSum (fun i => indicator (E i x)) is (2*k+2)) := by
  have unit (x : α) (i : ι) : 0 ≤ indicator (E i x) ∧ indicator (E i x) ≤ 1 := by
    cases E i x <;> decide
  constructor
  · exact total_mono xs fun x hx => Rat.mul_le_mul_of_nonneg_left
      (product_bonferroni is _ (fun i _ => unit x i) k).2 (hw x hx)
  · exact total_mono xs fun x hx => Rat.mul_le_mul_of_nonneg_left
      (product_bonferroni is _ (fun i _ => unit x i) (k+1)).1 (hw x hx)

def fac : Nat → Rat
  | 0 => 1
  | n+1 => ((n : Rat)+1) * fac n

theorem fac_pos (n : Nat) : 0 < fac n := by
  induction n with
  | zero => decide
  | succ n ih =>
    exact Rat.mul_pos (by have := (show 0 ≤ (n : Rat) from Rat.natCast_nonneg); grind) ih

theorem total_nonneg (xs : List α) (f : α → Rat) (h : ∀ x ∈ xs, 0 ≤ f x) :
    0 ≤ total xs f := by
  induction xs with
  | nil => exact Rat.le_refl
  | cons x xs ih =>
    have hx := h x (by simp)
    have ht := ih (fun i hi => h i (by simp [hi]))
    simp [total]
    grind

/-- First two binomial terms, with a proof that uses no binomial library. -/
private theorem binomial_lower (x s : Rat) (hx : 0 ≤ x) (hs : 0 ≤ s) (n : Nat) :
    s^(n+1) + ((n : Rat)+1)*x*s^n ≤ (x+s)^(n+1) := by
  induction n with
  | zero => simp; grind
  | succ n ih =>
    have hp := Rat.mul_le_mul_of_nonneg_right ih (show 0 ≤ x+s by grind)
    have hq := Rat.mul_nonneg (Rat.mul_nonneg
      (show 0 ≤ (n : Rat)+1 by have := (show 0 ≤ (n : Rat) from Rat.natCast_nonneg); grind)
      (Rat.mul_nonneg hx hx)) (Rat.pow_nonneg (n := n) hs)
    rw [Rat.pow_succ s (n+1), Rat.pow_succ (x+s) (n+1)]
    rw [Rat.pow_succ s n] at hp ⊢
    simp only [Rat.natCast_add, Rat.natCast_ofNat]
    grind

theorem factorial_elementary_bound (is : List ι) (g : ι → Rat)
    (hg : ∀ i ∈ is, 0 ≤ g i) (n : Nat) :
    fac n * elem g is n ≤ (total is g)^n := by
  induction is generalizing n with
  | nil =>
    cases n with
    | zero => simp [fac]
    | succ n => simp [elem, total, Rat.pow_succ]
  | cons i is ih =>
    have hx := hg i (by simp)
    have ht : ∀ j ∈ is, 0 ≤ g j := fun j hj => hg j (by simp [hj])
    cases n with
    | zero => simp [fac]
    | succ n =>
      have h₁ := ih ht (n+1)
      have h₂ := Rat.mul_le_mul_of_nonneg_left (ih ht n)
        (Rat.mul_nonneg (show 0 ≤ (n : Rat)+1 by have := (show 0 ≤ (n : Rat) from Rat.natCast_nonneg); grind) hx)
      have h₃ := binomial_lower (g i) (total is g) hx (total_nonneg _ _ ht) n
      simp only [fac, elem, total] at h₁ ⊢
      grind

theorem elementary_bound (is : List ι) (g : ι → Rat) (hg : ∀ i ∈ is, 0 ≤ g i) (n : Nat) :
    elem g is n ≤ (total is g)^n / fac n := by
  have hp := fac_pos n
  apply Rat.le_of_mul_le_mul_right (c := fac n) _ hp
  rw [Rat.div_mul_cancel (by grind)]
  rw [Rat.mul_comm]
  exact factorial_elementary_bound _ _ hg _

/-- A counterexample to extending the product remainder to densities larger than one. -/
theorem unbounded_density_counterexample :
    let xs : List Rat := [10,10,10,10]
    partialSum id xs 2 + (total xs id)^2 / fac 2 < avoid id xs := by decide +kernel

def Within (x y e : Rat) : Prop := x-y ≤ e ∧ y-x ≤ e

def distance (x y : Rat) : Rat := if x ≤ y then y-x else x-y

theorem distance_le {x y e : Rat} : distance x y ≤ e ↔ Within x y e := by
  unfold distance Within
  split <;> grind

private theorem ie_add (is : List ι) (k : Nat) (f g : List ι → Rat) :
    ie is k (fun s => f s + g s) = ie is k f + ie is k g := by
  induction is generalizing k f g with
  | nil => rfl
  | cons i is ih =>
    cases k with
    | zero => rfl
    | succ k => simp only [ie, ih]; grind

private theorem ie_observed (is : List ι) (k : Nat) (xs : List α) (w : α → Rat)
    (v : α → ι → Rat) :
    ie is k (fun s => total xs (fun x => w x * mass (v x) s)) =
    total xs (fun x => w x * partialSum (v x) is k) := by
  induction xs with
  | nil =>
    have h := ie_product is (fun _ => 0) k 0
    simpa [total] using h
  | cons x xs ih => simp only [total, ie_add, ie_product, ih]

theorem weighted_intersection_brackets (xs : List α) (is : List ι) (w : α → Rat)
    (E : ι → α → Bool) (hw : ∀ x ∈ xs, 0 ≤ w x) (k : Nat) :
    let observe := fun s => total xs (fun x => w x * mass (fun i => indicator (E i x)) s)
    let sifted := total xs (fun x => w x * avoid (fun i => indicator (E i x)) is)
    ie is (2*k+1) observe ≤ sifted ∧ sifted ≤ ie is (2*k+2) observe := by
  dsimp only
  rw [ie_observed,ie_observed]
  exact weighted_bonferroni xs is E w hw k

private theorem ie_compare (is : List ι) (k : Nat) (f g e : List ι → Rat)
    (h : ∀ s, Within (f s) (g s) (e s)) :
    Within (ie is k f) (ie is k g) (envelope is k e) := by
  induction is generalizing k f g e with
  | nil => exact h []
  | cons i is ih =>
    cases k with
    | zero => exact h []
    | succ k =>
      obtain ⟨hu,hl⟩ := ih (k+1) f g e h
      obtain ⟨hu',hl'⟩ := ih k _ _ _ (fun s => h (i::s))
      simp only [ie, envelope, Within]
      grind

private theorem envelope_step (is : List ι) (k : Nat) (e : List ι → Rat) (h : ∀ s, 0 ≤ e s) :
    envelope is k e ≤ envelope is (k+1) e := by
  induction is generalizing k e with
  | nil => exact Rat.le_refl
  | cons i is ih =>
    cases k with
    | zero =>
      have hl := ih 0 e h
      have hz (xs : List ι) (f : List ι → Rat) : envelope xs 0 f = f [] := by cases xs <;> rfl
      simp only [envelope, hz] at *
      have := h [i]
      grind
    | succ k =>
      have hl := ih (k+1) e h
      have hr := ih k _ (fun s => h (i::s))
      simp only [envelope]
      grind

private theorem even_sign (k : Nat) : (-1 : Rat)^(2*k) = 1 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change (-1 : Rat)^(2*k+2) = 1
    rw [Rat.pow_succ, Rat.pow_succ, ih]
    decide +kernel

/-- For nonnegative densities of any size the adjacent gap has the factorial bound. -/
theorem even_truncation_gap (is : List ι) (g : ι → Rat) (hg : ∀ i ∈ is, 0 ≤ g i) (k : Nat) :
    partialSum g is (2*k+2) - partialSum g is (2*k+1) ≤ (total is g)^(2*k+2)/fac (2*k+2) := by
  have eq := adjacent_difference g is (2*k+1)
  have hs : (-1 : Rat)^(2*k+2) = 1 := even_sign (k+1)
  rw [hs,Rat.one_mul] at eq
  rw [eq]
  exact elementary_bound _ _ hg _

theorem product_remainder_bound (is : List ι) (g : ι → Rat)
    (hg : ∀ i ∈ is, 0 ≤ g i ∧ g i ≤ 1) (k : Nat) :
    let bound := (total is g)^(2*k+2)/fac (2*k+2)
    Within (partialSum g is (2*k+2)) (avoid g is) bound ∧
    Within (partialSum g is (2*k+1)) (avoid g is) bound := by
  have gap := even_truncation_gap is g (fun i hi => (hg i hi).1) k
  have lo := (product_bonferroni is g hg k).2
  have hi := (product_bonferroni is g hg (k+1)).1
  change avoid g is ≤ partialSum g is (2*k+2) at hi
  dsimp only [Within]
  grind

/-- Local part of (13). The input discrepancies refer to the original intersections.
    The output concerns the actual count after deleting *all* the small events. -/
theorem presieve_center (is : List ι) (xs : List α) (w : α → Rat) (E : ι → α → Bool)
    (g : ι → Rat) (M : Rat) (err : List ι → Rat) (k : Nat)
    (hw : ∀ x ∈ xs, 0 ≤ w x) (hg : ∀ i ∈ is, 0 ≤ g i ∧ g i ≤ 1) (hM : 0 ≤ M)
    (h : ∀ s, Within (total xs (fun x => w x * mass (fun i => indicator (E i x)) s))
      (M * mass g s) (err s)) :
    let m := 2*k+2
    Within (total xs (fun x => w x * avoid (fun i => indicator (E i x)) is))
      (M * avoid g is) (M * ((total is g)^m / fac m) + envelope is m err) := by
  let actual := fun s => total xs (fun x => w x * mass (fun i => indicator (E i x)) s)
  have cmp (j : Nat) := ie_compare is j actual _ err h
  simp only [actual, ie_observed, ie_product] at cmp
  have he : ∀ s, 0 ≤ err s := by intro s; obtain ⟨_,_⟩ := h s; grind
  have hmono := envelope_step is (2*k+1) err he
  obtain ⟨hodd,heven⟩ := weighted_bonferroni xs is E w hw k
  have hl := Rat.mul_le_mul_of_nonneg_left (product_bonferroni is g hg k).2 hM
  have hu := Rat.mul_le_mul_of_nonneg_left (product_bonferroni is g hg (k+1)).1 hM
  obtain ⟨_,h₁⟩ := cmp (2*k+1)
  obtain ⟨h₂,_⟩ := cmp (2*k+2)
  have hstep := adjacent_difference g is (2*k+1)
  have hs : (-1 : Rat)^(2*k+2) = 1 := even_sign (k+1)
  rw [hs, Rat.one_mul] at hstep
  have hgap := Rat.mul_le_mul_of_nonneg_left (elementary_bound is g (fun i hi => (hg i hi).1) (2*k+2)) hM
  rw [← hstep] at hgap
  dsimp only [Within]
  change M * avoid g is ≤ M * partialSum g is (2*k+2) at hu
  grind

/-- Recentring the middle-prime sieve about the size of the observed pre-sieved
    sequence. E bounds the total variation of distinct original moduli. The
    linear-sieve multiplier includes the remaining Euler product. Both signs
    use the same budget. -/
theorem truncated_presieve_transfer (ds : List ι) (g obs r : ι → Rat)
    (L M delta V smallObs r₁ E factor sifted : Rat)
    (hL : 2 ≤ L) (hM : 0 ≤ M) (hδ : 0 ≤ delta) (hE : 0 ≤ E)
    (hg : ∀ i ∈ ds, 0 ≤ g i) (hsum : total ds g ≤ 3*L)
    (h₁ : Within smallObs (M*V) (M*delta+r₁))
    (hobs : ∀ i ∈ ds, Within (obs i) (M*g i*V) (M*g i*delta+r i))
    (hr₁ : r₁ ≤ E) (hr : total ds r ≤ E)
    (hf : 0 ≤ factor ∧ factor ≤ 5) :
    (sifted ≤ smallObs*factor + total ds (fun i => distance (obs i) (smallObs*g i)) →
      sifted ≤ M*V*factor + 10*L*(M*delta+E)) ∧
    (smallObs*factor - total ds (fun i => distance (obs i) (smallObs*g i)) ≤ sifted →
      M*V*factor - 10*L*(M*delta+E) ≤ sifted) := by
  obtain ⟨h₁a,h₁b⟩ := h₁
  have hd := Rat.mul_nonneg hM hδ
  have hcoef : 0 ≤ 2*(M*delta)+E := by grind
  have hterms := total_mono ds (f := fun i => distance (obs i) (smallObs*g i))
    (g := fun i => (2*(M*delta)+E)*g i+r i) (by
      intro i hi
      obtain ⟨hx,hy⟩ := hobs i hi
      have hp := Rat.mul_le_mul_of_nonneg_right
        (show smallObs-M*V ≤ M*delta+E by grind) (hg i hi)
      have hm := Rat.mul_le_mul_of_nonneg_right
        (show M*V-smallObs ≤ M*delta+E by grind) (hg i hi)
      apply distance_le.mpr
      constructor <;> grind)
  rw [total_add, total_scale] at hterms
  have hsum' := Rat.mul_le_mul_of_nonneg_left hsum hcoef
  have hb : 0 ≤ M*delta+E := by grind
  have hfac := Rat.mul_le_mul_of_nonneg_left hf.2 hb
  have hl := Rat.mul_le_mul_of_nonneg_right (show smallObs-M*V ≤ M*delta+E by grind) hf.1
  have hu := Rat.mul_le_mul_of_nonneg_right (show M*V-smallObs ≤ M*delta+E by grind) hf.1
  have hbudget₁ := Rat.mul_nonneg (show 0 ≤ 4*L-5 by grind) hd
  have hbudget₂ := Rat.mul_nonneg (show 0 ≤ 7*L-6 by grind) hE
  constructor <;> intro h <;> grind

end ChenBonferroniGRH
