import SubGoldenRoughChowla1Plus1.Quadrature

namespace SubGoldenRoughChowla1Plus1

/-- Integer sums in units of 10⁻⁸. The nodes depend only on their index. -/
structure GridBounds where
  iLo : Int
  iHi : Int
  uLo : Int
  uHi : Int

def GridBounds.decode (v : GridBounds) : Bounds :=
  ⟨(v.iLo : Rat)/100000000,(v.iHi : Rat)/100000000,
   (v.uLo : Rat)/100000000,(v.uHi : Rat)/100000000⟩

def GridBounds.add (v w : GridBounds) : GridBounds :=
  ⟨v.iLo+w.iLo,v.iHi+w.iHi,v.uLo+w.uLo,v.uHi+w.uHi⟩

private theorem decode_add (v w : GridBounds) :
    (v.add w).decode = plusBounds v.decode w.decode := by
  simp only [GridBounds.add,GridBounds.decode,plusBounds,Rat.intCast_add]
  congr 1 <;> grind

def gridNode (start step : Rat) (j : Nat) := start + (j : Rat)*step

def gridSum (p : Profile) (start step : Rat) : Nat → Nat → GridBounds
  | 0,j =>
    let b := scaleBounds step (density p (gridNode start step j) (gridNode start step (j+1)))
    ⟨(b.iLo*100000000).floor,(b.iHi*100000000).ceil,(b.uLo*100000000).floor,(b.uHi*100000000).ceil⟩
  | n+1,j => (gridSum p start step n j).add (gridSum p start step n (j+2^n))

theorem grid_eq (p : Profile) (start step : Rat) (n j : Nat) :
    (gridSum p start step n j).decode =
    quadrature p n (gridNode start step j) (gridNode start step (j+2^n)) := by
  induction n generalizing j with
  | zero =>
    simp only [Nat.pow_zero,gridSum,quadrature,rounded,GridBounds.decode,down,up]
    have same : gridNode start step (j+1) - gridNode start step j = step := by
      simp [gridNode,Rat.natCast_add] <;> grind
    rw [same]
  | succ n ih =>
    simp only [gridSum,decode_add,ih,quadrature]
    have endpoint : j+2^n+2^n = j+2^(n+1) := by rw [Nat.pow_succ]; omega
    have mid : (gridNode start step j + gridNode start step (j+2^(n+1)))/2 =
        gridNode start step (j+2^n) := by
      rw [← endpoint]
      simp only [gridNode,Rat.natCast_add]
      grind
    rw [mid,endpoint]

def gridBox (p : Profile) (n : Nat) (lo hi : Rat) : Bounds :=
  (gridSum p lo ((hi-lo)/(2^n : Nat)) n 0).decode

theorem gridBox_eq (p : Profile) (n : Nat) (lo hi : Rat) :
    gridBox p n lo hi = quadrature p n lo hi := by
  unfold gridBox
  rw [grid_eq]
  have left : gridNode lo ((hi-lo)/(2^n : Nat)) 0 = lo := by simp [gridNode,Rat.add_zero]
  rw [left, Nat.zero_add]
  have hn : 0 < (2^n : Nat) := Nat.pow_pos (by decide)
  have nz : ((2^n : Nat) : Rat) ≠ 0 := Rat.ne_of_gt (Rat.natCast_pos.mpr hn)
  unfold gridNode
  rw [Rat.mul_comm, Rat.div_mul_cancel nz]
  congr 1
  grind

end SubGoldenRoughChowla1Plus1
