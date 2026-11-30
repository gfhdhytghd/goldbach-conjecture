import Std

namespace Aquila.Energy
open Std Lean.Grind

/-- Character orthogonality in the form of evaluation at a primitive root. -/
def geom {R : Type} [Semiring R] (z : R) : Nat → R
  | 0 => 0
  | n+1 => geom z n + z^n

theorem geometric_identity {R : Type} [CommRing R] (z : R) (n : Nat) :
    (z-1)*geom z n = z^n-1 := by
  induction n with
  | zero => simp [geom, Semiring.pow_zero]; grind
  | succ n ih => simp only [geom, Semiring.pow_succ]; grind only

theorem nontrivial_character_sum {R : Type} [Field R] {z : R} {n : Nat}
    (period : z^n=1) (nontrivial : z≠1) : geom z n=0 := by
  have h := geometric_identity z n
  rw [period] at h
  have h' : (z-1)*geom z n=0 := by grind only
  rcases (Field.of_mul_eq_zero h') with h | h
  · grind
  · exact h

/-- Summation over an explicit list also handles repeated differences. -/
def sumF {α R : Type} [Zero R] [Add R] (xs : List α) (f : α→R) : R :=
  match xs with
  | [] => 0
  | x::l => f x + sumF l f

private theorem congrF {α R : Type} [Zero R] [Add R] (xs : List α) {f g : α→R}
    (h : ∀ a ∈ xs, f a = g a) : sumF xs f = sumF xs g := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [sumF]
    rw [h x (by simp), ih (fun a ha => h a (by simp [ha]))]

private theorem addF {α R : Type} [CommRing R] (xs : List α) (f g : α→R) :
    sumF xs (fun x => f x + g x) = sumF xs f + sumF xs g := by
  induction xs <;> simp_all [sumF] <;> grind only

private theorem mulF {α R : Type} [CommRing R] (xs : List α) (c : R) (f : α→R) :
    sumF xs (fun x => c*f x) = c*sumF xs f := by
  induction xs <;> simp_all [sumF] <;> grind only

private theorem swapF {α β R : Type} [CommRing R] (xs : List α) (ys : List β) (f : α→β→R) :
    sumF xs (fun x => sumF ys (f x)) = sumF ys (fun y => sumF xs (fun x => f x y)) := by
  induction xs with
  | nil =>
    induction ys with
    | nil => rfl
    | cons y ys ih => simp only [sumF] at *; grind only
  | cons x xs ih =>
    simp only [sumF, addF, ih]

/-- For D, take ds to be the list of all ordered differences. With inverse
characters for 'star', the left side is the cyclic fourth Fourier moment. -/
theorem fourth_moment {α β R : Type} [DecidableEq α] [CommRing R]
    (freq : List β) (ds : List α) (ch star : β→α→R) (vol : R)
    (orth : ∀ d ∈ ds, ∀ e ∈ ds,
      sumF freq (fun r => ch r d*star r e) = if d=e then vol else 0) :
    sumF freq (fun r => sumF ds (ch r)*sumF ds (star r)) =
    sumF ds (fun d => sumF ds (fun e => if d=e then vol else 0)) := by
  have expand (r : β) : sumF ds (ch r)*sumF ds (star r) =
      sumF ds (fun d => sumF ds (fun e => ch r d*star r e)) := by
    simp only [mulF]
    rw [CommSemiring.mul_comm]
    rw [← mulF]
    apply congrF
    intro d _
    grind only
  rw [congrF freq (fun r _ => expand r), swapF freq ds]
  apply congrF
  intro d hd
  rw [swapF freq ds]
  exact congrF ds (fun e he => orth d hd e he)

def histogram (p : Nat) (D : List Nat) : List Nat :=
  let differences := D.flatMap fun i => D.map fun j => (i+p-j)%p
  (List.range p).map differences.count

/-- Finite variance identity; choosing the arithmetic mean gives Cauchy's
bound for the difference histogram even if its support is a proper subset. -/
theorem squares_about (xs : List Int) (a b : Int) :
    (xs.map (fun x => (a*x-b)^2)).sum =
    a^2*(xs.map (fun x => x^2)).sum - 2*a*b*xs.sum + (xs.length:Int)*b^2 := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp only [List.map_cons,List.sum_cons,List.length_cons,
                                 Int.natCast_succ,ih]; grind only

theorem histogram_cauchy (xs : List Int) :
    xs.sum^2 ≤ (xs.length:Int)*(xs.map (fun x => x^2)).sum := by
  cases xs with
  | nil => decide
  | cons x l =>
    let xs := x::l
    have pos : 0<(xs.length:Int) := by simp [xs]
    have aux (ys : List Int) :
        0 ≤ (ys.map (fun v => ((xs.length:Int)*v-xs.sum)^2)).sum := by
      induction ys with
      | nil => simp
      | cons y ys ih =>
        simp only [List.map_cons,List.sum_cons]
        have := Int.sq_nonneg ((xs.length:Int)*y-xs.sum)
        grind only
    have h := aux xs
    rw [squares_about] at h
    change xs.sum^2 ≤ (xs.length:Int)*(xs.map (fun v => v^2)).sum
    apply Classical.byContradiction
    intro bad
    have := Int.mul_lt_mul_of_pos_left (show (xs.length:Int)*(xs.map (fun v => v^2)).sum<xs.sum^2 by omega) pos
    grind only

/-- A signed span modulo p; the empty span contains all multiples of p. -/
inductive Span (p : Int) : List Int → Int → Prop
  | nil (k : Int) : Span p [] (k*p)
  | keep {a x xs} : Span p xs x → Span p (a::xs) x
  | plus {a x xs} : Span p xs x → Span p (a::xs) (x+a)
  | minus {a x xs} : Span p xs x → Span p (a::xs) (x-a)

def Independent (p : Int) : List Int → Prop
  | [] => True
  | x::xs => ¬Span p xs x ∧ Independent p xs

private theorem zeroSpan (p : Int) (xs : List Int) : Span p xs 0 := by
  induction xs with
  | nil => simpa using (Span.nil (p:=p) 0)
  | cons x xs ih => exact .keep ih

/-- Chang's maximal dissociated generator extraction on any finite spectrum. -/
theorem signed_generators (p : Int) (freq : List Int) :
    ∃ gen : List Int, gen.Sublist freq ∧ Independent p gen ∧ ∀ x∈freq, Span p gen x := by
  classical
  induction freq with
  | nil => exact ⟨[],.slnil, trivial,by simp⟩
  | cons a xs ih =>
    obtain ⟨g,sub,ind,h⟩ := ih
    by_cases member : Span p g a
    · refine ⟨g,.cons _ sub,ind,?_⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact member
      · exact h _ hx
    · refine ⟨a::g,.cons_cons _ sub,⟨member,ind⟩,?_⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · simpa using (Span.plus (a:=x) (zeroSpan p g))
      · exact .keep (h _ hx)

/-- Integer simultaneous-approximation pigeonhole step, for any enumeration
of m^d boxes and any assignments to the p points. -/
theorem occupied_box_collision (p m d : Nat) (boxId : Nat→Nat)
    (inside : ∀ x<p, boxId x < m^d) (small : m^d<p) :
    ∃ x<p, ∃ y<p, x≠y ∧ boxId x=boxId y := by
  classical
  apply Classical.byContradiction
  intro h
  have inj : ∀ x∈List.range p, ∀ y∈List.range p, boxId x=boxId y → x=y := by
    intro x hx y hy eq
    exact Classical.byContradiction (fun ne => h ⟨x,List.mem_range.mp hx,y,List.mem_range.mp hy,ne,eq⟩)
  have distinct : ((List.range p).map boxId).Nodup := by
    rw [List.Nodup, List.pairwise_map]
    apply (List.nodup_range (n:=p)).imp_of_mem
    intro a b ha hb ne eq
    exact ne (inj a ha b hb eq)
  have sub : (List.range p).map boxId ⊆ List.range (m^d) := by
    intro v hv
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hv
    exact List.mem_range.mpr (inside _ (List.mem_range.mp hw))
  have cap := distinct.length_le_of_subset sub
  simp at cap
  omega

theorem energy_at_17 : ((histogram 17 [0,1,3,7,8]).map (·^2)).sum=53 := by decide +kernel
end Aquila.Energy
