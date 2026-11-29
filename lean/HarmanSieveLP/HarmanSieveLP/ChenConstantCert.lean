import HarmanSieveLP.Basic

namespace HarmanSieveLP
namespace Chen

/-- Original-side observables in units K_N/2. Each field carries its published
    direction. These are analytic inputs to the rational LP theorem. -/
structure LiVectorSieveInputs where
  s1 : Rat
  s2 : Rat
  s3 : Rat
  s4 : Rat
  s5 : Rat
  s6 : Rat
  s7 : Rat
  s8 : Rat
  s9 : Rat
  s10 : Rat
  h1 : 12902021/1000000 ≤ s1
  h2 : 6533916/1000000 ≤ s2
  h3 : s3 ≤ 10436523/1000000
  h4 : s4 ≤ 3311305/1000000
  h5 : s5 ≤ 272301/1000000
  h6 : s6 ≤ 5259433/1000000
  h7 : s7 ≤ 2659313/1000000
  h8 : 2421452/1000000 ≤ s8
  h9 : 1382532/1000000 ≤ s9
  h10 : 960457/1000000 ≤ s10

structure Row where
  largeRough : Rat
  singles : Rat
  pairs : Rat
  capacity : Rat

/-- The first feature is 1 in every row. Grouped upper Darboux capacities
    are 4 times the upper endpoints from the 16384-mesh computation. -/
def rows : List Row := [
  ⟨0, -22, 55, 1/6090820312500⟩,
  ⟨0, -20, 45, 4627633/12558164062500000⟩,
  ⟨0, -18, 35, 1/341796875⟩,
  ⟨0, -18, 36, 33847/55371093750⟩,
  ⟨0, -17, 28, 2/3076171875⟩,
  ⟨0, -16, 22, 1/87890625⟩,
  ⟨0, -16, 25, 100363/184570312500⟩,
  ⟨0, -16, 27, 27170761/1107421875000⟩,
  ⟨0, -16, 28, 12908419/184570312500⟩,
  ⟨0, -15, 20, 4/146484375⟩,
  ⟨0, -15, 21, 5176/615234375⟩,
  ⟨0, -14, 11, 4/146484375⟩,
  ⟨0, -14, 15, 448/17578125⟩,
  ⟨0, -14, 18, 3977779/5273437500⟩,
  ⟨0, -14, 20, 232766/146484375⟩,
  ⟨0, -14, 21, 356054/1025390625⟩,
  ⟨0, -13, 12, 16/87890625⟩,
  ⟨0, -13, 14, 214891/2636718750⟩,
  ⟨0, -13, 15, 15345767/8789062500⟩,
  ⟨0, -12, 5, 43757/244140625⟩,
  ⟨0, -12, 9, 451197/97656250⟩,
  ⟨0, -12, 10, 2558/146484375⟩,
  ⟨0, -12, 12, 717152/87890625⟩,
  ⟨0, -12, 14, 492707/439453125⟩,
  ⟨0, -12, 15, 317486/2197265625⟩,
  ⟨0, -11, 4, 8/5859375⟩,
  ⟨0, -11, 7, 288898/146484375⟩,
  ⟨0, -11, 9, 9897358/439453125⟩,
  ⟨0, -11, 10, 936744/48828125⟩,
  ⟨0, -10, 4, 74657/17578125⟩,
  ⟨0, -10, 5, 32/9765625⟩,
  ⟨0, -10, 6, 3945547/439453125⟩,
  ⟨0, -10, 7, 256/1953125⟩,
  ⟨0, -10, 9, 28736/29296875⟩,
  ⟨0, -10, 10, 12819236/732421875⟩,
  ⟨0, -9, 3, 213692/3515625⟩,
  ⟨0, -9, 5, 56542/1171875⟩,
  ⟨0, -9, 6, 790894/439453125⟩,
  ⟨0, -8, 2, 150014/5859375⟩,
  ⟨0, -8, 3, 4620224/29296875⟩,
  ⟨0, -8, 5, 1128712/9765625⟩,
  ⟨0, -8, 6, 3340816/17578125⟩,
  ⟨0, -7, 1, 95928/9765625⟩,
  ⟨0, -7, 2, 1148/29296875⟩,
  ⟨0, -7, 3, 11386508/87890625⟩,
  ⟨0, -6, 1, 314602/9765625⟩,
  ⟨0, -6, 2, 11518096/29296875⟩,
  ⟨0, -6, 3, 69753224/87890625⟩,
  ⟨0, -5, 0, 2859584/29296875⟩,
  ⟨0, -5, 1, 7627856/5859375⟩,
  ⟨0, -4, 0, 3708976/29296875⟩,
  ⟨0, -4, 1, 81156928/29296875⟩,
  ⟨0, -3, 0, 40865872/29296875⟩,
  ⟨0, -2, 0, 13587728/9765625⟩,
  ⟨1, -12, 0, 8/146484375⟩,
  ⟨1, -10, 0, 333244/146484375⟩,
  ⟨1, -9, 0, 110128/29296875⟩,
  ⟨1, -8, 0, 896/9765625⟩,
  ⟨1, -7, 0, 333872/87890625⟩,
  ⟨1, -6, 0, 17097416/87890625⟩,
  ⟨1, -5, 0, 4687472/29296875⟩,
  ⟨1, -4, 0, 4954008/9765625⟩,
  ⟨1, -3, 0, 1967104/1953125⟩,
  ⟨1, -2, 0, 2297792/1953125⟩,
  ⟨1, -1, 0, 2440864/9765625⟩]

def weight4 (r : Row) := 3 + r.largeRough + r.singles + r.pairs
def charge4 (r : Row) := max 0 (weight4 r)
def penalty4 := sumOn rows (fun r => charge4 r * r.capacity)

/-- Feasibility in the conservative version of Track I (10), in K_N units. -/
structure Feasible (s : LiVectorSieveInputs) (good : Rat) (x : Row → Rat) : Prop where
  nonneg : ∀ r ∈ rows, 0 ≤ x r
  cap : ∀ r ∈ rows, x r ≤ r.capacity
  smallRough : s.s1 / 2 ≤ good + sumOn rows x
  largeRough : s.s2 / 2 ≤ good + sumOn rows (fun r => r.largeRough * x r)
  singles : -(2*s.s3+s.s4+s.s5+s.s6+s.s7) / 2 ≤ sumOn rows (fun r => r.singles * x r)
  pairs : (s.s8+s.s9+s.s10) / 2 ≤ sumOn rows (fun r => r.pairs * x r)

/-- The weights are (3,1,1,1)/4. The positive part is their least
    nonnegative pointwise subtraction. -/
theorem charge_bound (s : LiVectorSieveInputs) (good : Rat) (x : Row → Rat)
    (h : Feasible s good x) :
    3*sumOn rows x + sumOn rows (fun r => r.largeRough * x r) +
        sumOn rows (fun r => r.singles * x r) + sumOn rows (fun r => r.pairs * x r) ≤ penalty4 := by
  rw [mul_sum, ← sum_add, ← sum_add, ← sum_add]
  apply sum_mono
  intro r hr
  change _ ≤ charge4 r * r.capacity
  have hw : weight4 r ≤ charge4 r := by unfold charge4; grind
  have hp : 0 ≤ charge4 r := by unfold charge4; grind
  have hl := Rat.mul_le_mul_of_nonneg_right hw (h.nonneg r hr)
  have hu := Rat.mul_le_mul_of_nonneg_left (h.cap r hr) hp
  rw [← Rat.add_mul, ← Rat.add_mul, ← Rat.add_mul]
  exact Rat.le_trans hl hu

/-- This comparison includes every one of the 65 grouped capacity rows. -/
theorem rational_value :
    ((3*12.902021+6.533916-(2*10.436523+3.311305+0.272301+5.259433+2.659313)
        +(2.421452+1.382532+0.960457))/2-penalty4)/4 =
      (116160309433467791/157874062500000000 : Rat) := by decide +kernel

theorem endpoint : (7357783/10000000 : Rat) ≤ 116160309433467791/157874062500000000 := by
  decide +kernel

theorem chen_lower (s : LiVectorSieveInputs) (good : Rat) (x : Row → Rat)
    (h : Feasible s good x) : 7357783/10000000 ≤ good := by
  apply Rat.le_trans endpoint
  rw [← rational_value]
  have hc := charge_bound s good x h
  have ⟨_,_,hA,hB,hM,hP⟩ := h
  obtain ⟨_,_,_,_,_,_,_,_,_,_,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10⟩ := s
  grind only

end Chen
end HarmanSieveLP
