import Std

namespace Shrinking.Fejer
open Lean.Grind

variable {R : Type} [CommRing R]

def sum {α : Type} (xs : List α) (f : α → R) : R :=
  match xs with
  | [] => 0
  | x::t => f x + sum t f

private theorem same {α : Type} (xs : List α) {f g : α → R}
    (h : ∀ x ∈ xs, f x = g x) : sum xs f = sum xs g := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [sum]
    rw [h x (by simp), ih (fun a ha => h a (by simp [ha]))]

private theorem plus {α : Type} (xs : List α) (f g : α→R) :
    sum xs (fun x => f x + g x) = sum xs f + sum xs g := by
  induction xs <;> simp_all [sum] <;> grind only

private theorem scale {α : Type} (xs : List α) (c : R) (f : α→R) :
    sum xs (fun x => c*f x) = c * sum xs f := by
  induction xs <;> simp_all [sum] <;> grind only

private theorem swap {α β : Type} (xs : List α) (ys : List β) (f : α→β→R) :
    sum xs (fun x => sum ys (f x)) = sum ys (fun y => sum xs (fun x => f x y)) := by
  induction xs with
  | nil =>
    induction ys with
    | nil => rfl
    | cons y ys ih => simp only [sum] at *; grind only
  | cons x xs ih => simp only [sum, plus, ih]

private theorem pick {α : Type} [DecidableEq α] (xs : List α) (x : α) (c : R)
    (hd : xs.Nodup) :
    sum xs (fun a => if x=a then c else 0) = if x ∈ xs then c else 0 := by
  induction xs with
  | nil => simp [sum]
  | cons a xs ih =>
    rw [List.nodup_cons] at hd
    simp only [sum, ih hd.2, List.mem_cons]
    by_cases h : x=a
    · subst x; simp [hd.1, Semiring.add_zero]
    · simp [h] <;> grind only

private theorem expand {α β : Type} (xs : List α) (ys : List β) (f : α→R) (g : β→R) :
    sum xs f * sum ys g = sum xs (fun x => sum ys (fun y => f x * g y)) := by
  simp only [scale]
  induction xs <;> simp_all [sum] <;> grind only

/-- Synthesis of the unnormalized progression multiplier. The same formula
works for an arbitrary finite filter, with arbitrary complex phases. -/
theorem translate_filter {X I K : Type} (freq : List K) (slots : List I)
    (ch : K→X→R) (coeff : K→R) (phase : I→R) (step : K→I→R)
    (shift : X→I→X) (character : ∀ r x i, ch r (shift x i) = ch r x * step r i) (x : X) :
    sum slots (fun i => phase i * sum freq (fun r => coeff r * ch r (shift x i))) =
    sum freq (fun r => (coeff r * sum slots (fun i => phase i * step r i)) * ch r x) := by
  calc
    _ = sum slots (fun i => sum freq (fun r => phase i * (coeff r * ch r (shift x i)))) := by
      simp only [scale]
    _ = _ := by
      rw [swap]
      apply same; intro r _
      calc
        _ = sum slots (fun i => (coeff r * ch r x) * (phase i * step r i)) := by
          apply same; intro i _; rw [character]; grind only
        _ = _ := by rw [scale]; grind only

/-- Parseval in synthesis coordinates, with dual characters supplied as
'star'. Orthogonality is the usual finite geometric-sum identity. -/
theorem parseval {X K : Type} [DecidableEq K] (pos : List X) (freq : List K)
    (distinct : freq.Nodup) (ch star : K→X→R) (vol : R)
    (orth : ∀ r ∈ freq, ∀ s ∈ freq,
      sum pos (fun x => ch r x * star s x) = if r=s then vol else 0)
    (a b : K→R) :
    sum pos (fun x => sum freq (fun r => a r * ch r x) * sum freq (fun s => b s * star s x)) =
    vol * sum freq (fun r => a r * b r) := by
  simp only [expand freq freq]
  rw [swap, ← scale]
  apply same; intro r hr
  rw [swap]
  calc
    _ = sum freq (fun s => if r=s then vol * (a r * b r) else 0) := by
      apply same; intro s hs
      calc
        _ = sum pos (fun x => (a r*b s)*(ch r x*star s x)) := by
          apply same; intro x _; grind only
        _ = _ := by
          rw [scale, orth r hr s hs]
          by_cases e : r=s <;> simp [e] <;> grind only
    _ = _ := by rw [pick _ _ _ distinct, ite_eq_left hr]

/-- Bilinear Fejér–Parseval for finite cyclic translations. Take slots
1,...,T, shift x i = x+q*i, inverse characters and conjugate phases. With
normalized Fourier coefficients division by T^2 gives the averaged identity. -/
theorem progression_identity {X I K : Type} [DecidableEq K]
    (pos : List X) (freq : List K) (slots : List I) (distinct : freq.Nodup)
    (ch star : K→X→R) (vol : R)
    (orth : ∀ r ∈ freq, ∀ s ∈ freq,
      sum pos (fun x => ch r x * star s x) = if r=s then vol else 0)
    (a b : K→R) (w v : I→R) (step invStep : K→I→R) (shift : X→I→X)
    (h1 : ∀ r x i, ch r (shift x i) = ch r x * step r i)
    (h2 : ∀ r x i, star r (shift x i) = star r x * invStep r i) :
    sum pos (fun x =>
      sum slots (fun i => w i * sum freq (fun r => a r * ch r (shift x i))) *
      sum slots (fun i => v i * sum freq (fun r => b r * star r (shift x i)))) =
    vol * sum freq (fun r =>
      (a r * sum slots (fun i => w i * step r i)) *
      (b r * sum slots (fun i => v i * invStep r i))) := by
  simp only [translate_filter freq slots ch a w step shift h1,
             translate_filter freq slots star b v invStep shift h2]
  apply parseval pos freq distinct ch star vol orth

/-- Mass of the normalized Fejér filter after clearing T^2. Distinct slot
characters are essential on a finite group and hold at nonzero stride on Z. -/
theorem fejer_mass {I K : Type} [DecidableEq I]
    (freq : List K) (slots : List I) (hs : slots.Nodup)
    (step inv : I→K→R) (vol : R)
    (orth : ∀ i ∈ slots, ∀ j ∈ slots,
      sum freq (fun r => step i r * inv j r) = if i=j then vol else 0)
    (w v : I→R) (unit : ∀ i ∈ slots, w i*v i=1) :
    sum freq (fun r => sum slots (fun i => w i * step i r) *
      sum slots (fun j => v j * inv j r)) = vol * sum slots (fun _ => (1:R)) := by
  rw [parseval freq slots hs step inv vol orth]
  congr 1
  exact same slots unit


/-- Fourier inversion after clearing the group order, for an arbitrary signal.
Transpose orthogonality is verified by a geometric sum on a cyclic group. -/
theorem inversion {X K : Type} [DecidableEq X]
    (pos : List X) (freq : List K) (distinct : pos.Nodup)
    (ch star : K→X→R) (vol : R) (f : X→R) (x : X) (hx : x∈pos)
    (orth : ∀ y ∈ pos, sum freq (fun r => star r y*ch r x) = if x=y then vol else 0) :
    sum freq (fun r => sum pos (fun y => f y*star r y) * ch r x) = vol*f x := by
  calc
    _ = sum freq (fun r => sum pos (fun y => ch r x*(f y*star r y))) := by
      simp only [scale]; apply same; intro _ _; grind only
    _ = _ := by
      rw [swap]
      calc
        _ = sum pos (fun y => if x=y then vol*f x else 0) := by
          apply same; intro y hy
          calc
            _ = sum freq (fun r => f y*(star r y * ch r x)) := by
              apply same; intro _ _; grind only
            _ = _ := by rw [scale,orth y hy]; by_cases e : x=y <;> simp [e] <;> grind only
        _ = _ := by rw [pick _ _ _ distinct,ite_eq_left hx]

def geometric (z : R) : Nat → R
  | 0 => 0
  | n+1 => geometric z n + z^n

theorem geometric_product (z : R) (n : Nat) : (z-1)*geometric z n=z^n-1 := by
  induction n with
  | zero => simp [geometric,Semiring.pow_zero]; grind
  | succ n ih => simp only [geometric,Semiring.pow_succ]; grind only

theorem cyclic_orthogonality {S : Type} [Field S] {z : S} {n : Nat}
    (root : z^n=1) (nontrivial : z≠1) : geometric z n=0 := by
  have h := geometric_product z n
  rw [root] at h
  rcases Field.of_mul_eq_zero (show (z-1)*geometric z n=0 by grind only) with h|h
  · grind only
  · exact h

end Shrinking.Fejer
