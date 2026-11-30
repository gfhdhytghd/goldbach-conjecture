import ThreeBinSub372RoughChowla1Plus1.SlopeTable

namespace ThreeBinSub372RoughChowla1Plus1.AP3
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def one60 : List Choice := [⟨578,60,0x40d040682010181a0804060083⟩]
def two60 : Array (List Choice) := #[[⟨584,60,0x1034101a080d04012e0b506461704703004b8238180020c28ec3d040087a0814830087a08010f4102906010f410290606830087a08010f4102906010f410290606831e810520c0d060203⟩]]
theorem opts60 : validOptions [geomCell 60] false one60 &&
  (List.range 1).all (fun i => validOptions [geomCell 60,geomCell (60+2*i)] true two60[i]!) := by decide +kernel
def inner60_0 := unpackTriples 1 71 0x70000000000001e73c
def policy60_124500 : Outer := ⟨60,60,578,[⟨60,60,130816,3,inner60_0⟩]⟩
def credit60_124500 : Credit := ⟨5,3,0,0⟩
theorem band60_124500 : policy60_124500.j=60 ∧ outerCredit tables one60 two60 124500 policy60_124500 = credit60_124500 := by decide +kernel
def policy60_125440 : Outer := policy60_124500
def credit60_125440 : Credit := ⟨3,2,0,0⟩
theorem band60_125440 : policy60_125440.j=60 ∧ outerCredit tables one60 two60 125440 policy60_125440 = credit60_125440 := by decide +kernel
def policy60_126784 : Outer := policy60_125440
def credit60_126784 : Credit := ⟨2,1,0,0⟩
theorem band60_126784 : policy60_126784.j=60 ∧ outerCredit tables one60 two60 126784 policy60_126784 = credit60_126784 := by decide +kernel
def policy60_128128 : Outer := ⟨60,60,0,[]⟩
def credit60_128128 : Credit := ⟨0,0,0,0⟩
theorem band60_128128 : policy60_128128.j=60 ∧ outerCredit tables one60 two60 128128 policy60_128128 = credit60_128128 := by decide +kernel
def policy60_129472 : Outer := policy60_128128
def credit60_129472 : Credit := ⟨0,0,0,0⟩
theorem band60_129472 : policy60_129472.j=60 ∧ outerCredit tables one60 two60 129472 policy60_129472 = credit60_129472 := by decide +kernel
def policy60_130816 : Outer := policy60_129472
def credit60_130816 : Credit := ⟨0,0,0,0⟩
theorem band60_130816 : policy60_130816.j=60 ∧ outerCredit tables one60 two60 130816 policy60_130816 = credit60_130816 := by decide +kernel
def policy60_132160 : Outer := policy60_130816
def credit60_132160 : Credit := ⟨0,0,0,0⟩
theorem band60_132160 : policy60_132160.j=60 ∧ outerCredit tables one60 two60 132160 policy60_132160 = credit60_132160 := by decide +kernel
def policy60_133056 : Outer := policy60_132160
def credit60_133056 : Credit := ⟨0,0,0,0⟩
theorem band60_133056 : policy60_133056.j=60 ∧ outerCredit tables one60 two60 133056 policy60_133056 = credit60_133056 := by decide +kernel
def policy60_133952 : Outer := policy60_133056
def credit60_133952 : Credit := ⟨0,0,0,0⟩
theorem band60_133952 : policy60_133952.j=60 ∧ outerCredit tables one60 two60 133952 policy60_133952 = credit60_133952 := by decide +kernel

end ThreeBinSub372RoughChowla1Plus1.AP3
