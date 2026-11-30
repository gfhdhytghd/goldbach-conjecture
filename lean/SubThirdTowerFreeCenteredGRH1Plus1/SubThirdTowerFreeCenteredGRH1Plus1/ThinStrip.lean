import Std

namespace SubThird.ThinStrip
open Std Lean.Grind

abbrev Point := Int × Int
def line (u v : Int) (p : Point) := u*p.2-v*p.1
def key (u v : Int) (p : Point) := (line u v p, p.1/u)

private theorem key_injective {u v s t : Int} (hu : 0<u) (bezout : s*u+t*v=1)
    {p q : Point} (eq : key u v p=key u v q) : p=q := by
  obtain ⟨x,y⟩ := p
  obtain ⟨z,w⟩ := q
  have det : u*y-v*x=u*w-v*z := congrArg Prod.fst eq
  have quot : x/u=z/u := congrArg Prod.snd eq
  let k := s*(x-z)+t*(y-w)
  have h1 := congrArg (fun n : Int => n*(x-z)) bezout
  have h2 := congrArg (fun n : Int => t*n) det
  have hx : x=z+k*u := by dsimp [k]; grind only
  have hk := Int.add_mul_ediv_right z k (show u≠0 by omega)
  rw [← hx, quot] at hk
  have zero : k=0 := by omega
  have same : x=z := by simpa [zero] using hx
  subst z
  have yy : y=w := by
    have : u*(y-w)=0 := by grind only
    rcases Int.mul_eq_zero.mp this with a|a <;> omega
  simp [yy]

private def grid (is : List Nat) (J g : Nat) : List Point :=
  is.flatMap fun (i : Nat) => (List.range (g+1)).map fun (k : Nat) => ((i:Int)-J,(k:Int))

private theorem grid_length (is : List Nat) (J g : Nat) :
    (grid is J g).length=is.length*(g+1) := by
  induction is with
  | nil => simp [grid]
  | cons n ns ih =>
    simpa [grid,List.flatMap,Nat.succ_mul,Nat.add_comm] using
        congrArg (fun k : Nat => g+1+k) ih

/-- Integer occupancy of a thin strip. The Bezout identity gives a primitive
direction. A determinant label and the horizontal quotient specify one point. -/
theorem capacity (points : List Point) (distinct : points.Nodup) {u v s t : Int}
    (hu : 0<u) (bezout : s*u+t*v=1) (g J : Nat)
    (bounds : ∀ p ∈ points, 0≤p.1 ∧ p.1≤(g:Int)*u ∧
      -(J:Int)≤line u v p ∧ line u v p≤(J:Int)) :
    points.length ≤ (2*J+1)*(g+1) := by
  have nd : (points.map (key u v)).Nodup :=
    List.Pairwise.map _ (fun _ _ ne eq => ne (key_injective hu bezout eq)) distinct
  have sub : points.map (key u v) ⊆ grid (List.range (2*J+1)) J g := by
    intro z hz
    obtain ⟨p, mem, rfl⟩ := List.mem_map.mp hz
    obtain ⟨lo,hi,jlo,jhi⟩ := bounds p mem
    have klo := Int.ediv_nonneg lo (Int.le_of_lt hu)
    have khi := Int.ediv_le_ediv hu hi
    have gh := Int.add_mul_ediv_right 0 (g:Int) (show u≠0 by omega)
    simp at gh
    rw [gh] at khi
    apply List.mem_flatMap.mpr
    refine ⟨(line u v p+J).toNat,List.mem_range.mpr (by omega),?_⟩
    apply List.mem_map.mpr
    refine ⟨(p.1/u).toNat,List.mem_range.mpr (by omega),?_⟩
    apply Prod.ext <;> simp only [key,Int.toNat_of_nonneg (by omega : 0≤line u v p+J),
      Int.toNat_of_nonneg klo] <;> omega
  simpa only [List.length_map, grid_length, List.length_range] using nd.length_le_of_subset sub

/-- With at least one nonzero determinant level, its integer half-width is
positive. This is the alternative excluded by a dense, sufficiently thin strip. -/
theorem rank_one (points : List Point) (distinct : points.Nodup) {u v s t : Int}
    (hu : 0<u) (bezout : s*u+t*v=1) {g J : Nat} (hg : 0<g)
    (bounds : ∀ p ∈ points, 0≤p.1 ∧ p.1≤(g:Int)*u ∧
      -(J:Int)≤line u v p ∧ line u v p≤(J:Int))
    (dense : 6*J*g < points.length) : ∀ p ∈ points, line u v p=0 := by
  have cap := capacity points distinct hu bezout g J bounds
  have zero : J=0 := by
    apply Classical.byContradiction
    intro h
    have b1 : 2*J+1≤3*J := by omega
    have b2 : g+1≤2*g := by omega
    have := Nat.mul_le_mul b1 b2
    have eq : 3*J*(2*g)=6*J*g := by grind only
    omega
  intro p mem
  have := bounds p mem
  simp [zero] at this
  omega

/-- The lattice slope subtracted in a refinement preserves every original
edge error. The common denominator is still q. -/
theorem subtract_slope (m n f g q slope : Rat) :
    m*(q*f-n*slope)-n*(q*g-m*slope)=q*(m*f-n*g) := by grind only

/-- Recover the error on the real line. Here j is the integer edge branch,
k is the nearest integer to b*omega, and d is the remaining displacement.
The auxiliary multiplier b cancels from the resulting error. -/
theorem unwrap {b n j k : Int} {u F ω d err : Rat}
    (hb : 0<b) (hu : 0<u) (edge : u*F-(n:Rat)*ω=(j:Rat)+err)
    (nearest : (b:Rat)*ω=(k:Rat)+d)
    (row : -1/4<(b:Rat)*u*F ∧ (b:Rat)*u*F<1/4)
    (slope : -1/4<(n:Rat)*d ∧ (n:Rat)*d<1/4)
    (small : -1/4<(b:Rat)*err ∧ (b:Rat)*err<1/4) :
    F-(n:Rat)*d/((b:Rat)*u)=err/u := by
  have mult := congrArg (fun x : Rat => (b:Rat)*x) edge
  have nm := congrArg (fun x : Rat => (n:Rat)*x) nearest
  let z := b*j+n*k
  have hz : (z:Rat)=(b:Rat)*u*F-(n:Rat)*d-(b:Rat)*err := by
    dsimp [z]; simp only [Rat.intCast_add,Rat.intCast_mul]; grind only
  have neg : ((-1:Int):Rat)<(z:Rat) := by grind only
  have pos : (z:Rat)<((1:Int):Rat) := by grind only
  have low := Rat.intCast_lt_intCast.mp neg
  have high := Rat.intCast_lt_intCast.mp pos
  have zero : z=0 := by omega
  rw [zero] at hz
  have bp := Rat.intCast_pos.mpr hb
  have bu := Rat.mul_pos bp hu
  grind only

end SubThird.ThinStrip
