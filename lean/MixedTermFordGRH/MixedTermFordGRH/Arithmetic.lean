import Std

namespace MixedTermFordGRH

def Prime (p : Nat) : Prop := 1 < p ∧ ∀ d, d ∣ p → d = 1 ∨ d = p

theorem Prime.coprime_of_not_dvd (hp : Prime p) (h : ¬p ∣ n) : Nat.Coprime p n := by
  apply Nat.gcd_eq_one_iff.mpr
  intro d hd hn
  rcases hp.2 d hd with e | rfl
  · exact e
  · exact False.elim (h hn)

theorem Prime.dvd_mul (hp : Prime p) : p ∣ a*b ↔ p ∣ a ∨ p ∣ b := by
  constructor
  · intro h
    by_cases ha : p ∣ a
    · exact Or.inl ha
    · exact Or.inr ((hp.coprime_of_not_dvd ha).dvd_of_dvd_mul_left h)
  · rintro (h | h)
    · exact Nat.dvd_mul_right_of_dvd h b
    · exact Nat.dvd_mul_left_of_dvd h a

theorem exists_prime_factor_list (n : Nat) (hn : 0 < n) :
    ∃ ps : List Nat, ps.prod = n ∧ ∀ p ∈ ps, Prime p := by
  classical
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h1 : n = 1
    · exact ⟨[], by simp [h1], by simp⟩
    by_cases hp : Prime n
    · exact ⟨[n], by simp, by simpa using hp⟩
    have hex : ∃ d, d ∣ n ∧ d ≠ 1 ∧ d ≠ n := by
      apply Classical.byContradiction
      intro h
      exact hp ⟨by omega, fun d hd => by
        by_cases e : d = 1
        · exact Or.inl e
        · exact Or.inr (Classical.byContradiction fun e' => h ⟨d,hd,e,e'⟩)⟩
    obtain ⟨d, ⟨k,hk⟩, h₁, h₂⟩ := hex
    have hd := Nat.le_of_dvd hn (show d ∣ n from ⟨_,hk⟩)
    have hdpos : 0 < d := by cases d <;> simp_all
    have hkpos : 0 < k := by cases k <;> simp_all
    have hkl : k < n := by
      have := Nat.mul_lt_mul_of_pos_right (show 1 < d by omega) hkpos
      simpa [hk] using this
    obtain ⟨xs,hx,px⟩ := ih d (by omega) hdpos
    obtain ⟨ys,hy,py⟩ := ih k hkl hkpos
    exact ⟨xs++ys, by simp [hx,hy,hk],
      fun p h => (List.mem_append.mp h).elim (px p) (py p)⟩

theorem prime_dvd_prod_iff (hp : Prime p) {ps : List Nat} (hs : ∀ q ∈ ps, Prime q) :
    p ∣ ps.prod ↔ p ∈ ps := by
  induction ps with
  | nil =>
    simp only [List.prod_nil, List.not_mem_nil, iff_false]
    intro h
    have := Nat.eq_one_of_dvd_one h
    have := hp.1
    omega
  | cons q ps ih =>
    have eq : p ∣ q ↔ p = q := by
      constructor
      · intro h
        exact ((hs q (by simp)).2 p h).resolve_left (by have := hp.1; omega)
      · rintro rfl; exact Nat.dvd_refl _
    simp [List.prod_cons,hp.dvd_mul,eq,ih (fun v hv => hs v (by simp [hv]))]

theorem prime_lists_perm {xs ys : List Nat} (hx : ∀ p ∈ xs, Prime p)
    (hy : ∀ p ∈ ys, Prime p) (e : xs.prod = ys.prod) : xs.Perm ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => exact .nil
    | cons p ps =>
      have := Nat.eq_one_of_mul_eq_one_right e.symm
      have := (hy p (by simp)).1
      omega
  | cons p ps ih =>
    have hp := hx p (by simp)
    have hmem : p ∈ ys := (prime_dvd_prod_iff hp hy).mp (e ▸ Nat.dvd_mul_right p ps.prod)
    obtain ⟨a,b, rfl⟩ := List.append_of_mem hmem
    have perm : (a++p::b).Perm (p::(a++b)) := List.perm_middle
    have prodEq := perm.prod_nat
    have he := Nat.mul_left_cancel (show 0 < p by have := hp.1; omega) (e.trans prodEq)
    exact (List.Perm.cons p (ih (fun v hv => hx v (by simp [hv]))
      (fun v hv => hy v (by simpa using perm.mem_iff.mpr (List.mem_cons_of_mem p hv))) he)).trans perm.symm

noncomputable def factors (n : Nat) : List Nat := if hn : 0 < n then
  Classical.choose (exists_prime_factor_list n hn) else []

theorem factors_spec (hn : 0 < n) : (factors n).prod = n ∧ ∀ p ∈ factors n, Prime p := by
  simpa [factors, hn] using Classical.choose_spec (exists_prime_factor_list n hn)

theorem factors_perm {ps : List Nat} (hp : ∀ p ∈ ps, Prime p) (hn : 0 < n)
    (e : ps.prod = n) : (factors n).Perm ps :=
  prime_lists_perm (factors_spec hn).2 hp ((factors_spec hn).1.trans e.symm)

def divisors (n : Nat) := (List.range (n+1)).filter (fun d => decide (d ∣ n))

theorem mem_divisors (hn : 0 < n) : d ∈ divisors n ↔ d ∣ n := by
  simp only [divisors,List.mem_filter,List.mem_range,decide_eq_true_eq]
  exact ⟨And.right, fun h => ⟨by have := Nat.le_of_dvd hn h; omega,h⟩⟩

theorem divisors_nodup (n : Nat) : (divisors n).Nodup :=
  List.Pairwise.filter _ List.nodup_range

def total (xs : List α) (f : α → Rat) : Rat := (xs.map f).sum

@[simp] theorem total_nil (f : α → Rat) : total [] f = 0 := rfl
@[simp] theorem total_cons (x : α) (xs : List α) (f : α → Rat) :
    total (x::xs) f = f x + total xs f := rfl

theorem total_congr {xs : List α} {f g : α → Rat} (e : ∀ x ∈ xs, f x = g x) :
    total xs f = total xs g := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [e x (by simp), ih (fun y hy => e y (by simp [hy]))]

theorem total_linear (xs : List α) (f g : α → Rat) (a b : Rat) :
    total xs (fun x => a*f x + b*g x) = a*total xs f + b*total xs g := by
  induction xs with
  | nil => simp [Rat.mul_zero,Rat.zero_add]
  | cons x xs ih => simp only [total_cons,ih]; grind

theorem total_scale (xs : List α) (f : α → Rat) (a : Rat) :
    total xs (fun x => a*f x) = a*total xs f := by
  simpa [Rat.zero_mul,Rat.add_zero] using total_linear xs f f a 0

theorem total_swap (xs : List α) (ys : List β) (f : α → β → Rat) :
    total xs (fun x => total ys (f x)) = total ys (fun y => total xs (fun x => f x y)) := by
  induction xs with
  | nil =>
    simp only [total_nil]
    induction ys with
    | nil => rfl
    | cons y ys ih => simpa only [total_cons, Rat.zero_add] using ih
  | cons x xs ih =>
    simp only [total_cons,ih]
    simpa [Rat.one_mul] using (total_linear ys (f x) (fun y => total xs (fun a => f a y)) 1 1).symm

theorem total_single [DecidableEq α] (xs : List α) (hn : xs.Nodup) (v : α) (w : Rat) :
    total xs (fun a => if v = a then w else 0) = if v ∈ xs then w else 0 := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    obtain ⟨ha,ht⟩ := List.nodup_cons.mp hn
    by_cases e : v = a <;> simp_all [Rat.zero_add,Rat.add_zero]

theorem total_append (xs ys : List α) (f : α → Rat) :
    total (xs++ys) f = total xs f + total ys f := by
  induction xs with
  | nil => simp [Rat.zero_add]
  | cons x xs ih => simp [ih,Rat.add_assoc]

theorem total_map (xs : List α) (f : α → β) (g : β → Rat) :
    total (xs.map f) g = total xs (fun x => g (f x)) := by simp [total,List.map_map,Function.comp_def]

theorem total_perm {xs ys : List α} (h : xs.Perm ys) (f : α → Rat) : total xs f = total ys f := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]
  | swap => simp only [total_cons]; grind
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

end MixedTermFordGRH
