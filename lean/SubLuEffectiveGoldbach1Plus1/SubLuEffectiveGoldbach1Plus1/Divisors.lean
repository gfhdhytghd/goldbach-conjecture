import SubLuEffectiveGoldbach1Plus1.PrimePairs

namespace SubLuEffectiveGoldbach1Plus1
open Lean.Grind
attribute [local instance] Semiring.natCast

def residues (n : Nat) := (List.range n).filter fun x => x.gcd n == 1
def phi (n : Nat) := (residues n).length

private def fiber (n k : Nat) :=
  if k ∣ n then (residues k).map ((n/k) * ·) else []

private theorem factor_pos {n k : Nat} (hn : 0 < n) (h : k ∣ n) : 0 < n/k := by
  have eqn := Nat.div_mul_cancel h
  by_cases hz : n/k = 0
  · rw [hz, Nat.zero_mul] at eqn; omega
  · exact Nat.pos_of_ne_zero hz

private theorem fiber_spec {n k x : Nat} (hn : 0 < n) (hx : x ∈ fiber n k) :
    x < n ∧ n / x.gcd n = k := by
  unfold fiber at hx
  split at hx
  next hd =>
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    obtain ⟨hy1, hy2⟩ : y < k ∧ y.gcd k = 1 := by simpa [residues] using hy
    have eqn := Nat.div_mul_cancel hd
    have hpos := factor_pos hn hd
    refine ⟨Nat.lt_of_lt_of_eq (Nat.mul_lt_mul_of_pos_left hy1 hpos) eqn, ?_⟩
    have h : ((n/k)*y).gcd n = n/k := by
      exact (congrArg (Nat.gcd ((n/k)*y)) eqn.symm).trans (by rw [Nat.gcd_mul_left,hy2,Nat.mul_one])
    rw [h]
    exact (congrArg (· / (n/k)) eqn.symm).trans (Nat.mul_div_cancel_left k hpos)
  next => simp at hx

private theorem fiber_unique {n k : Nat} (hn : 0 < n) : (fiber n k).Nodup := by
  unfold fiber
  split
  next hd =>
    apply List.pairwise_map.mpr
    have hu : (residues k).Nodup := List.Pairwise.filter _ List.nodup_range
    exact hu.imp fun h eqn => h (Nat.eq_of_mul_eq_mul_left (factor_pos hn hd) eqn)
  next => simp

/-- Enumerate each residue by the denominator of its reduced fraction x/n. -/
theorem divisor_totient {n P : Nat} (hn : 0 < n) (hP : n ≤ P) :
    ((List.range' 1 P).map (fun k => if k ∣ n then phi k else 0)).sum = n := by
  let ks := List.range' 1 P
  have distinct : (ks.flatMap (fiber n)).Nodup := by
    apply List.pairwise_flatMap.mpr
    refine ⟨fun _ _ => fiber_unique hn, ?_⟩
    exact (List.nodup_range' (s := 1) (n := P) 1).imp fun h x hx y hy eqn =>
      h ((fiber_spec hn hx).2.symm.trans (eqn ▸ (fiber_spec hn hy).2))
  have perm : (ks.flatMap (fiber n)).Perm (List.range n) := by
    apply (List.perm_ext_iff_of_nodup distinct List.nodup_range).mpr
    intro x
    simp only [List.mem_flatMap,List.mem_range]
    constructor
    · rintro ⟨k,_,hx⟩
      exact (fiber_spec hn hx).1
    · intro hx
      let g := x.gcd n
      have hg : 0 < g := Nat.gcd_pos_of_pos_right x hn
      have hgn : g ∣ n := Nat.gcd_dvd_right x n
      have hgx : g ∣ x := Nat.gcd_dvd_left x n
      let k := n / g
      have hk : 0 < k := factor_pos hn hgn
      have eqn : g*k = n := Nat.mul_div_cancel_left' hgn
      have ex : g*(x/g) = x := Nat.mul_div_cancel_left' hgx
      have hd : k ∣ n := ⟨g, by rw [Nat.mul_comm,eqn]⟩
      refine ⟨k, List.mem_range'_1.mpr ⟨hk, by have := Nat.div_le_self n g; dsimp [k]; omega⟩, ?_⟩
      unfold fiber
      rw [ite_eq_left hd]
      apply List.mem_map.mpr
      have lt : x/g < k := Nat.lt_of_mul_lt_mul_left (ex ▸ eqn ▸ hx)
      have cop : (x/g).gcd k = 1 := Nat.gcd_div_gcd_div_gcd_of_pos_right hn
      exact ⟨x/g, by simpa [residues] using And.intro lt cop, by
        have div : n/k = g := by conv => lhs; rw [← eqn, Nat.mul_div_cancel _ hk]
        rw [div,ex]⟩
  have len := perm.length_eq
  simp only [List.length_flatMap,List.length_range] at len
  change (ks.map _).sum = n
  apply Eq.trans _ len
  apply congrArg List.sum
  apply List.map_congr_left
  intro k _
  by_cases h : k ∣ n <;> simp [h, fiber, phi]

theorem common_lcm (k x y : Nat) :
    (k*x).lcm (k*y) * k ≤ (k*x)*(k*y) := by
  cases x with
  | zero => simp
  | succ x =>
    cases y with
    | zero => simp
    | succ y =>
      rw [Nat.lcm_mul_left]
      have h := Nat.mul_le_mul_right k (Nat.mul_le_mul_left k
        (Nat.lcm_le_mul (Nat.succ_pos x) (Nat.succ_pos y)))
      exact Nat.le_trans h (Nat.le_of_eq (by ac_rfl))

section
variable {R : Type} [Field R]

theorem total_add {ι : Type} (xs : List ι) (f g : ι → R) :
    total xs (fun x => f x + g x) = total xs f + total xs g := by
  induction xs with
  | nil => simp [total] <;> grind only
  | cons x xs ih => simp only [total,List.map_cons,List.sum_cons] at *; grind only

theorem total_scale {ι : Type} (xs : List ι) (c : R) (f : ι → R) :
    total xs (fun x => c*f x) = c*total xs f := by
  induction xs with
  | nil => simp [total,Semiring.mul_zero]
  | cons x xs ih => simp only [total,List.map_cons,List.sum_cons] at *; grind only

theorem total_swap {ι κ : Type} (xs : List ι) (ys : List κ) (f : ι → κ → R) :
    total xs (fun x => total ys (f x)) = total ys (fun y => total xs (fun x => f x y)) := by
  induction xs with
  | nil =>
    induction ys with
    | nil => rfl
    | cons y ys ih => simp [total] at *; grind only
  | cons x xs ih =>
    change total ys (f x) + total xs _ = total ys (fun y => f x y + total xs (fun a => f a y))
    rw [total_add,ih]

private theorem nat_total_cast {ι : Type} (xs : List ι) (f : ι → Nat) :
    (((xs.map f).sum : Nat) : R) = total xs (fun x => (f x : R)) := by
  induction xs with
  | nil => simp [total, Semiring.natCast_zero]
  | cons x xs ih => simp only [total,List.map_cons,List.sum_cons,Semiring.natCast_add] at *; rw [ih]

def multiples {ι : Type} (xs : List ι) (d : ι → Nat) (a : ι → R) (k : Nat) :=
  total xs fun x => if k ∣ d x then a x else 0

/-- Bilinear identity for arbitrary finite lists, including repeated conductors. -/
theorem gcd_factorization {ι κ : Type} (xs : List ι) (ys : List κ)
    (d : ι → Nat) (e : κ → Nat) (a : ι → R) (b : κ → R) (P : Nat)
    (hd : ∀ x ∈ xs, 0 < d x ∧ d x ≤ P) :
    total xs (fun x => total ys fun y => (((d x).gcd (e y) : Nat) : R)*a x*b y) =
    total (List.range' 1 P) (fun k => (phi k : R)*multiples xs d a k*multiples ys e b k) := by
  let ks := List.range' 1 P
  let term := fun k x y => if k ∣ d x ∧ k ∣ e y then (phi k : R)*a x*b y else 0
  have point (x) (hx : x ∈ xs) (y) :
      (((d x).gcd (e y) : Nat) : R)*a x*b y = total ks (fun k => term k x y) := by
    have pos := (hd x hx).1
    have h := divisor_totient (Nat.gcd_pos_of_pos_left (e y) pos)
      (Nat.le_trans (Nat.le_of_dvd pos (Nat.gcd_dvd_left (d x) (e y))) (hd x hx).2)
    have hh := congrArg (fun n : Nat => (n : R)) h
    rw [nat_total_cast] at hh
    rw [← hh]
    change total ks _ * a x * b y = _
    rw [show total ks (fun k => ((if k ∣ (d x).gcd (e y) then phi k else 0 : Nat) : R))*a x*b y =
      (a x*b y)*total ks (fun k => ((if k ∣ (d x).gcd (e y) then phi k else 0 : Nat) : R)) by grind only,
      ← total_scale]
    apply congrArg List.sum
    apply List.map_congr_left
    intro k _
    by_cases h : k ∣ d x ∧ k ∣ e y <;> simp [term,Nat.dvd_gcd_iff,h,Semiring.natCast_zero] <;> grind only
  calc
    _ = total xs (fun x => total ys fun y => total ks (fun k => term k x y)) := by
      apply congrArg List.sum; apply List.map_congr_left; intro x hx
      apply congrArg List.sum; apply List.map_congr_left; intro y _; exact point x hx y
    _ = total ks (fun k => total xs fun x => total ys fun y => term k x y) := by
      apply Eq.trans _ (total_swap xs ks (fun x k => total ys (fun y => term k x y)))
      apply congrArg List.sum; apply List.map_congr_left; intro x _
      exact total_swap ys ks _
    _ = _ := by
      apply congrArg List.sum; apply List.map_congr_left; intro k _
      change total xs _ = (phi k : R)*total xs _*multiples ys e b k
      rw [show (phi k : R)*total xs (fun x => if k ∣ d x then a x else 0)*multiples ys e b k =
        ((phi k : R)*multiples ys e b k)*total xs (fun x => if k ∣ d x then a x else 0) by grind only,
        ← total_scale]
      apply congrArg List.sum; apply List.map_congr_left; intro x _
      rw [show ((phi k : R)*multiples ys e b k)*(if k ∣ d x then a x else 0) =
        ((phi k : R)*(if k ∣ d x then a x else 0))*multiples ys e b k by grind only]
      unfold multiples
      rw [← total_scale]
      apply congrArg List.sum; apply List.map_congr_left; intro y _
      by_cases h : k ∣ d x <;> by_cases h' : k ∣ e y <;> simp [term,h,h'] <;> grind only

end
end SubLuEffectiveGoldbach1Plus1
