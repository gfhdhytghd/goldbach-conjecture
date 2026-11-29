import HarmanSieveLP.Basic

namespace HarmanSieveLP.CycleIndex

abbrev Series := Nat → Rat

/-- A finite partialSum, indexed from zero (upper bound excluded). -/
def partialSum : Nat → Series → Rat
  | 0, _ => 0
  | n+1, f => partialSum n f + f n

private theorem prefix_congr (h : ∀ i, i < n → f i = g i) : partialSum n f = partialSum n g := by
  induction n with
  | zero => rfl
  | succ n ih => rw [partialSum, partialSum, ih (fun i hi => h i (by omega)), h n (by omega)]

private theorem prefix_zero (n : Nat) : partialSum n (fun _ => 0) = 0 := by
  induction n <;> simp [partialSum, *, Rat.zero_add]

private theorem prefix_add (n : Nat) (f g : Series) :
    partialSum n (fun i => f i + g i) = partialSum n f + partialSum n g := by
  induction n with
  | zero => simp [partialSum, Rat.zero_add]
  | succ n ih => simp only [partialSum, ih]; ac_rfl

private theorem prefix_scale (n : Nat) (c : Rat) (f : Series) :
    partialSum n (fun i => c*f i) = c*partialSum n f := by
  induction n <;> simp [partialSum, Rat.mul_add, Rat.mul_zero, *]

private theorem prefix_extend {n m : Nat} (h : n ≤ m) (hz : ∀ i, n ≤ i → i < m → f i = 0) :
    partialSum m f = partialSum n f := by
  induction m with
  | zero => rw [show n=0 by omega]
  | succ m ih =>
    by_cases hn : n = m+1
    · rw [hn]
    · rw [partialSum, hz m (by omega) (by omega), Rat.add_zero]
      exact ih (by omega) (fun i hi hj => hz i hi (by omega))

def shift (j : Nat) (f : Series) (n : Nat) : Rat := if j ≤ n then f (n-j) else 0

private theorem prefix_shift (j n : Nat) (f : Series) :
    partialSum n (shift j f) = partialSum (n-j) f := by
  induction n with
  | zero => simp [partialSum]
  | succ n ih =>
    rw [partialSum, ih]
    by_cases h : j ≤ n
    · have h' : n+1-j = n-j+1 := by omega
      simp [shift,h,h',partialSum]
    · have h' : n+1-j = 0 := by omega
      simp [shift,h,h',Rat.add_zero,show n-j=0 by omega]

def convolve (f g : Series) (n : Nat) := partialSum (n+1) fun i => f i * g (n-i)

private theorem conv_add_l (f g h : Series) (n : Nat) :
    convolve (fun t => f t + g t) h n = convolve f h n + convolve g h n := by
  simp only [convolve,Rat.add_mul,prefix_add]

private theorem conv_add_r (f g h : Series) (n : Nat) :
    convolve f (fun t => g t + h t) n = convolve f g n + convolve f h n := by
  simp only [convolve,Rat.mul_add,prefix_add]

private theorem conv_scale_l (f g : Series) (c : Rat) (n : Nat) :
    convolve (fun t => c*f t) g n = c*convolve f g n := by
  simp only [convolve,Rat.mul_assoc,prefix_scale]

private theorem conv_scale_r (f g : Series) (c : Rat) (n : Nat) :
    convolve f (fun t => c*g t) n = c*convolve f g n := by
  unfold convolve
  rw [← prefix_scale]
  apply prefix_congr
  intro i _
  grind only

private theorem conv_shift_l (f g : Series) (j n : Nat) :
    convolve (shift j f) g n = shift j (convolve f g) n := by
  unfold convolve
  rw [prefix_congr (g := shift j (fun t => f t * g (n-j-t))) (by
    intro i hi
    by_cases hj : j ≤ i
    · simp [shift,hj,show n-j-(i-j)=n-i by omega]
    · simp [shift,hj,Rat.zero_mul])]
  rw [prefix_shift]
  by_cases hj : j ≤ n
  · simp [shift,hj,show n+1-j=n-j+1 by omega]
  · simp [shift,hj,show n+1-j=0 by omega,partialSum]

private theorem conv_shift_r (f g : Series) (j n : Nat) :
    convolve f (shift j g) n = shift j (convolve f g) n := by
  by_cases hj : j ≤ n
  · simp only [shift,hj,ite_true,convolve]
    rw [prefix_extend (n := n-j+1) (by omega) (by
      intro i hi hlt
      simp [show ¬ j ≤ n-i by omega,Rat.mul_zero])]
    apply prefix_congr
    intro i hi
    simp [show j ≤ n-i by omega,show n-i-j=n-j-i by omega]
  · simp only [shift,hj,ite_false,convolve]
    apply Eq.trans _ (prefix_zero (n+1))
    apply prefix_congr
    intro i _
    simp [show ¬ j ≤ n-i by omega,Rat.mul_zero]

def deriv (f : Series) (n : Nat) := (n : Rat)*f n

private theorem deriv_conv (f g : Series) (n : Nat) :
    deriv (convolve f g) n = convolve (deriv f) g n + convolve f (deriv g) n := by
  unfold deriv convolve
  rw [← prefix_scale, ← prefix_add]
  apply prefix_congr
  intro i hi
  have add : i+(n-i)=n := by omega
  have eq : (i : Rat)+((n-i : Nat) : Rat)=(n : Rat) := by exact_mod_cast add
  grind only

/-- Coefficient of the term formed by m cycles of a single size j.
The recurrence is (-1)^m/(j^m m!). -/
def cycleWeight (j : Nat) : Nat → Rat
  | 0 => 1
  | m+1 => -cycleWeight j m / ((j*(m+1) : Nat) : Rat)

def kernel (j n : Nat) := if n % j = 0 then cycleWeight j (n/j) else 0

private theorem kernel_deriv (j : Nat) (hj : 0<j) (n : Nat) :
    deriv (kernel j) n = (-1)*shift j (kernel j) n := by
  by_cases hn : n%j=0
  · have hprod : j*(n/j)=n := Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hn)
    generalize hm : n/j=m at hprod
    subst n
    cases m with
    | zero => simp [deriv,kernel,shift,show ¬j≤0 by omega,Rat.zero_mul,Rat.mul_zero]
    | succ m =>
      have hz : ((j*(m+1) : Nat) : Rat) ≠ 0 := by exact_mod_cast Nat.ne_of_gt (Nat.mul_pos hj (by omega))
      have sub : j*(m+1)-j=j*m := by simp [Nat.mul_succ]
      have le : j ≤ j*(m+1) := by simp [Nat.mul_succ]
      simp only [deriv,kernel,shift,Nat.mul_mod_right,Nat.mul_div_cancel_left _ hj,ite_true,le,sub,cycleWeight]
      grind only [Rat.div_mul_cancel]
  · have modsub : j ≤ n → (n-j)%j ≠ 0 := by
      intro h hs
      have eq : n-j+j=n := by omega
      apply hn
      rw [← eq,Nat.add_mod_right,hs]
    by_cases h : j ≤ n <;> simp [deriv,kernel,shift,hn,h,modsub,Rat.mul_zero]

/-- Euler product through cycle size k, with coefficient extraction by convolution. -/
def product : Nat → Series
  | 0 => fun n => if n=0 then 1 else 0
  | k+1 => convolve (kernel (k+1)) (product k)

/-- The negative logarithmic derivative sums all possible sizes of a marked cycle. -/
def shiftedSum : Nat → Series → Series
  | 0, _ => fun _ => 0
  | k+1, f => fun n => shift (k+1) f n + shiftedSum k f n

private theorem conv_shiftedSum (k : Nat) (f g : Series) (n : Nat) :
    convolve f (shiftedSum k g) n = shiftedSum k (convolve f g) n := by
  induction k with
  | zero => simp [shiftedSum,convolve,Rat.mul_zero,prefix_zero]
  | succ k ih =>
    simp only [shiftedSum,conv_add_r,conv_shift_r,ih]

private theorem product_deriv (k : Nat) : ∀ n, deriv (product k) n = (-1)*shiftedSum k (product k) n := by
  induction k with
  | zero =>
    intro n
    cases n <;> simp [product,deriv,shiftedSum,Rat.mul_zero]
  | succ k ih =>
    intro n
    rw [product,deriv_conv,show deriv (kernel (k+1)) = _ from funext (kernel_deriv _ (by omega)),
      show deriv (product k) = _ from funext ih,conv_scale_l,conv_scale_r,conv_shift_l,conv_shiftedSum]
    simp [shiftedSum,Rat.mul_add]

private theorem product_at_zero (k : Nat) : product k 0 = 1 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [product,kernel,convolve,partialSum,cycleWeight,ih,Rat.zero_add]

private theorem shiftedSum_tail (f : Series) (n k : Nat) (h : n≤k) :
    shiftedSum k f n = shiftedSum n f n := by
  induction k with
  | zero => rw [show n=0 by omega]
  | succ k ih =>
    by_cases he : n=k+1
    · rw [he]
    · simp [shiftedSum,shift,show ¬k+1≤n by omega,ih (by omega),Rat.zero_add]

private theorem shiftedSum_diag (f : Series) (n : Nat) :
    shiftedSum n f n = partialSum n f := by
  have aux (d k : Nat) : shiftedSum k f (d+k) = partialSum k (fun i => f (d+i)) := by
    induction k generalizing d with
    | zero => rfl
    | succ k ih =>
      simp only [shiftedSum,shift,Nat.le_add_left,ite_true,Nat.add_sub_cancel]
      rw [show d+(k+1)=d+1+k by omega,ih]
      -- Shift the summation interval by one.
      have split (k : Nat) : f d + partialSum k (fun i => f (d+1+i)) = partialSum (k+1) (fun i => f (d+i)) := by
        induction k with
        | zero => simp [partialSum,Rat.zero_add,Rat.add_zero]
        | succ k h => simp only [partialSum,← Rat.add_assoc,h]; simp [Nat.add_assoc,Nat.add_comm 1]
      exact split k
  simpa using aux 0 n

private theorem differential (k n : Nat) (h : n≤k) :
    (n : Rat)*product k n = -partialSum n (product k) := by
  simpa only [deriv,shiftedSum_tail _ _ _ h,shiftedSum_diag,Rat.neg_mul,Rat.one_mul]
    using product_deriv k n

/-- The signed cycle index is [z^m](1-z) for every m within the product cutoff. -/
theorem signed_coefficient (k m : Nat) (h : m≤k) :
    product k m = if m=0 then 1 else if m=1 then -1 else 0 := by
  have sums (n : Nat) (hn : n+2≤k+1) : partialSum (n+2) (product k) = 0 := by
    induction n with
    | zero =>
      have one := differential k 1 (by omega)
      simp [partialSum,product_at_zero,Rat.zero_add,Rat.one_mul] at one
      simp [partialSum,product_at_zero,one,Rat.zero_add,Rat.add_neg_cancel]
    | succ n ih =>
      have prev := ih (by omega)
      have derivation := differential k (n+2) (by omega)
      have nz : ((n+2 : Nat) : Rat) ≠ 0 := by exact_mod_cast Nat.ne_of_gt (by omega : n+2>0)
      rw [prev] at derivation
      simp only [Rat.neg_zero,Rat.mul_eq_zero,nz,false_or] at derivation
      rw [partialSum,prev,derivation,Rat.zero_add]
  cases m with
  | zero => simp [product_at_zero]
  | succ m =>
    cases m with
    | zero =>
      have one := differential k 1 h
      simpa [partialSum,product_at_zero,Rat.zero_add,Rat.one_mul] using one
    | succ m =>
      have eq := differential k (m+2) h
      rw [sums m (by omega)] at eq
      have nz : ((m+2 : Nat) : Rat) ≠ 0 := by exact_mod_cast Nat.ne_of_gt (by omega : m+2>0)
      simp only [Rat.neg_zero,Rat.mul_eq_zero,nz,false_or] at eq
      simpa using eq

private theorem choose_large {n e : Nat} (h : n<e) : chooseRat n e=0 := by
  induction n generalizing e with
  | zero => cases e <;> first | omega | rfl
  | succ n ih =>
    cases e with
    | zero => omega
    | succ e => simp [chooseRat,ih (show n<e by omega),Rat.mul_zero,Rat.div_def,Rat.zero_mul]

/-- Removing marked cycles factors their signed weights out of each coefficient. -/
private theorem choose_split (j : Nat) (hj : 0<j) (n e : Nat) (he : e≤n) :
    chooseRat n e * cycleWeight j n = cycleWeight j e * cycleWeight j (n-e) := by
  induction n generalizing e with
  | zero =>
    have : e=0 := by omega
    subst e
    simp [chooseRat,cycleWeight]
  | succ n ih =>
    cases e with
    | zero => simp [chooseRat,cycleWeight,Rat.one_mul]
    | succ e =>
      have h := ih e (by omega)
      simp only [chooseRat,cycleWeight,Nat.succ_sub_succ_eq_sub]
      have hn : ((n+1 : Nat) : Rat) ≠ 0 := by exact_mod_cast Nat.ne_of_gt (by omega : 0<n+1)
      have hj' : (j : Rat) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hj
      have he' : ((e+1 : Nat) : Rat) ≠ 0 := by exact_mod_cast Nat.ne_of_gt (by omega : 0<e+1)
      grind only

def markedKernel (j e n : Nat) : Rat := chooseRat (n/j) e * kernel j n

private theorem marked_shift (j e n : Nat) (hj : 0<j) :
    markedKernel j e n = cycleWeight j e * shift (j*e) (kernel j) n := by
  by_cases h : j ∣ n
  · obtain ⟨m,rfl⟩ := h
    by_cases he : e≤m
    · have le := Nat.mul_le_mul_left j he
      simp only [markedKernel,kernel,shift,le,ite_true,← Nat.mul_sub,
        Nat.mul_mod_right,Nat.mul_div_cancel_left _ hj]
      exact choose_split j hj m e he
    · have hn : ¬j*e ≤ j*m := by simpa [Nat.mul_le_mul_left_iff hj] using he
      simp [markedKernel,kernel,shift,hn,choose_large (show m<e by omega),
        Nat.mul_div_cancel_left _ hj,Rat.zero_mul,Rat.mul_zero]
  · have hmod : n%j ≠ 0 := fun hz => h (Nat.dvd_of_mod_eq_zero hz)
    have hsub (le : j*e≤n) : (n-j*e)%j≠0 := by
      intro hz
      have hd := Nat.dvd_of_mod_eq_zero hz
      have hs := Nat.dvd_add hd (Nat.dvd_mul_right j e)
      exact h (by simpa [Nat.sub_add_cancel le] using hs)
    by_cases he : j*e≤n <;> simp [markedKernel,kernel,shift,hmod,he,hsub,Rat.mul_zero]

def markedProduct (marks : Nat → Nat) : Nat → Series
  | 0 => product 0
  | k+1 => convolve (markedKernel (k+1) (marks (k+1))) (markedProduct marks k)

def markedWeight (marks : Nat → Nat) : Nat → Rat
  | 0 => 1
  | k+1 => cycleWeight (k+1) (marks (k+1)) * markedWeight marks k

def markedDegree (marks : Nat → Nat) : Nat → Nat
  | 0 => 0
  | k+1 => (k+1)*marks (k+1) + markedDegree marks k

private theorem shift_comp (i j : Nat) (f : Series) (n : Nat) :
    shift i (shift j f) n = shift (i+j) f n := by
  unfold shift
  by_cases hi : i≤n
  · by_cases hj : j≤n-i
    · simp [hi,hj,show i+j≤n by omega,show n-i-j=n-(i+j) by omega]
    · simp [hi,hj,show ¬i+j≤n by omega]
  · simp [hi,show ¬i+j≤n by omega]

theorem marked_factorization (marks : Nat → Nat) (k : Nat) : ∀ n,
    markedProduct marks k n = markedWeight marks k * shift (markedDegree marks k) (product k) n := by
  induction k with
  | zero => intro n; simp [markedProduct,markedWeight,markedDegree,shift,Rat.one_mul]
  | succ k ih =>
    intro n
    rw [markedProduct,show markedKernel (k+1) (marks (k+1)) = _ from
      funext (fun d => marked_shift _ _ d (by omega)),
      show markedProduct marks k = _ from funext ih,conv_scale_l,conv_scale_r]
    rw [conv_shift_l,show convolve (kernel (k+1)) (shift (markedDegree marks k) (product k)) = _
        from funext (fun d => conv_shift_r _ _ _ d),shift_comp]
    simp only [markedDegree,markedWeight,product,Rat.mul_assoc]

theorem marked_vanishes (marks : Nat → Nat) (L : Nat) (h : markedDegree marks L+2≤L) :
    markedProduct marks L L = 0 := by
  rw [marked_factorization,shift,ite_eq_left (by omega),signed_coefficient _ _ (by omega)]
  simp [show L-markedDegree marks L≠0 by omega,show L-markedDegree marks L≠1 by omega,Rat.mul_zero]

/-- Every generated cycle length is positive and within the cutoff. -/
theorem parts_bounded (k n : Nat) (p : Partition) (hp : p ∈ partsUpTo k n) :
    ∀ j ∈ p, 0<j ∧ j≤k := by
  induction k generalizing n p with
  | zero =>
    simp only [partsUpTo] at hp
    split at hp <;> simp_all
  | succ k ih =>
    simp only [partsUpTo,List.mem_flatMap] at hp
    obtain ⟨d,_,hd⟩ := hp
    split at hd <;> simp_all only [List.not_mem_nil,List.mem_map]
    obtain ⟨q,hq,rfl⟩ := hd
    intro j hj
    rcases List.mem_append.mp hj with h | h
    · obtain ⟨a,b⟩ := ih _ q hq j h
      omega
    · have := List.eq_of_mem_replicate h
      omega

def atomTerm (marks counts : Nat → Nat) : Nat → Rat
  | 0 => 1
  | k+1 => chooseRat (counts (k+1)) (marks (k+1)) * cycleWeight (k+1) (counts (k+1)) *
      atomTerm marks counts k

private theorem atom_congr (marks f g : Nat → Nat) (k : Nat)
    (h : ∀ j, 0<j → j≤k → f j=g j) : atomTerm marks f k=atomTerm marks g k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [atomTerm,atomTerm,h _ (by omega) (by omega),ih (fun j a b => h j a (by omega))]

theorem atom_as_incidence (e p : Partition) (k : Nat) :
    atomTerm (fun j => e.count j) (fun j => p.count j) k =
    incidence k e p * markedWeight (fun j => p.count j) k := by
  induction k with
  | zero => simp [atomTerm,incidence,markedWeight]
  | succ k ih =>
    simp only [atomTerm,incidence,markedWeight,ih]
    split
    · rename_i h
      rw [h,chooseRat,Rat.one_mul]
      grind only
    · grind only

private theorem sum_append (xs ys : List α) (f : α → Rat) :
    sumOn (xs++ys) f = sumOn xs f + sumOn ys f := by
  induction xs <;> simp [sumOn, *,Rat.zero_add,Rat.add_assoc]

private theorem sum_map (xs : List α) (f : β → Rat) (g : α → β) :
    sumOn (xs.map g) f = sumOn xs (fun i => f (g i)) := by
  induction xs <;> simp [sumOn, *]

private theorem sum_flatMap (xs : List α) (f : β → Rat) (g : α → List β) :
    sumOn (xs.flatMap g) f = sumOn xs (fun i => sumOn (g i) f) := by
  induction xs <;> simp [sumOn,sum_append, *]

private theorem sum_range (n : Nat) (f : Series) : sumOn (List.range n) f = partialSum n f := by
  induction n <;> simp [partialSum,List.range_succ,sum_append,sumOn, *,Rat.add_zero]

/-- Expansion of the product of the single-cycle kernels on the actual partition list. -/
theorem sum_atoms (marks : Nat → Nat) (k : Nat) : ∀ n,
    sumOn (partsUpTo k n) (fun p => atomTerm marks (fun j => p.count j) k) = markedProduct marks k n := by
  induction k with
  | zero =>
    intro n
    cases n <;> simp [partsUpTo,markedProduct,product,atomTerm,sumOn,Rat.add_zero]
  | succ k ih =>
    intro n
    rw [partsUpTo,sum_flatMap,sum_range,markedProduct,convolve]
    apply prefix_congr
    intro d _
    by_cases hdiv : d%(k+1)=0
    · simp only [hdiv,ite_true,sum_map,markedKernel,kernel]
      rw [← ih]
      rw [mul_sum]
      apply sum_congr
      intro p hp
      have notmem : k+1 ∉ p := fun h => by have := (parts_bounded _ _ _ hp _ h).2; omega
      simp only [atomTerm,List.count_append,List.count_eq_zero_of_not_mem notmem,
        List.count_replicate_self,Nat.zero_add]
      congr 1
      apply atom_congr
      intro j _ hj
      simp [List.count_replicate,show k+1≠j by omega]
    · simp [hdiv,markedKernel,kernel,sumOn,Rat.mul_zero,Rat.zero_mul]

private theorem degree_cons (i : Nat) (p : Partition) (k : Nat) :
    markedDegree (fun j => (i::p).count j) k =
    markedDegree (fun j => p.count j) k + (if 0<i ∧ i≤k then i else 0) := by
  induction k with
  | zero => simp [markedDegree]; omega
  | succ k ih =>
    by_cases hi : i=k+1
    · subst i
      simp [markedDegree,ih,Nat.mul_add,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]
    · simp [markedDegree,List.count_cons_of_ne hi,ih,show (0<i ∧ i≤k+1) ↔ (0<i ∧ i≤k) by omega,Nat.add_assoc]

theorem degree_bound (p : Partition) (k : Nat) : markedDegree (fun j => p.count j) k ≤ p.sum := by
  induction p with
  | nil =>
    have aux : ∀ k, markedDegree (fun _ => 0) k = 0 := by intro k; induction k <;> simp [markedDegree, *]
    simpa using (show markedDegree (fun _ => 0) k ≤ 0 by rw [aux]; omega)
  | cons i p ih =>
    rw [degree_cons,List.sum_cons]
    split <;> omega

private theorem weight_congr (f g : Nat → Nat) (k : Nat) (h : ∀ j, 0<j → j≤k → f j=g j) :
    markedWeight f k=markedWeight g k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [markedWeight,markedWeight,h _ (by omega) (by omega),ih (fun j a b => h j a (by omega))]

theorem weight_cons (i : Nat) (p : Partition) (k : Nat) (hi : 0<i) (hk : i≤k) :
    markedWeight (fun j => (i::p).count j) k =
    -markedWeight (fun j => p.count j) k / ((i*(p.count i+1) : Nat) : Rat) := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases h : i=k+1
    · subst i
      simp only [markedWeight,List.count_cons_self,cycleWeight]
      rw [weight_congr (fun j => ((k+1)::p).count j) (fun j => p.count j) k (by
        intro j _ hj
        rw [List.count_cons_of_ne (show k+1≠j by omega)])]
      grind only
    · simp only [markedWeight,List.count_cons_of_ne h,ih (by omega)]
      grind only

theorem weight_empty (k : Nat) : markedWeight (fun _ => 0) k = 1 := by
  induction k <;> simp [markedWeight,cycleWeight, *]

end HarmanSieveLP.CycleIndex
