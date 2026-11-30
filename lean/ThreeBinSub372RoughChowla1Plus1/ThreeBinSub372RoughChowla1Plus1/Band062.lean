import ThreeBinSub372RoughChowla1Plus1.SlopeTable

namespace ThreeBinSub372RoughChowla1Plus1.AP3
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def one62 : List Choice := [⟨578,62,0x40d04068203410080c0d040682010181a0804060083⟩]
def two62 : Array (List Choice) := #[[],[⟨584,62,0x20682034101a080d04012e0b506461704703004b8238180020c28ec3d040087a0814830087a08010f4102906010f410290606830087a08010f4102906010f410290606831e810520c0d060203⟩]]
theorem opts62 : validOptions [geomCell 62] false one62 &&
  (List.range 2).all (fun i => validOptions [geomCell 62,geomCell (60+2*i)] true two62[i]!) := by decide +kernel
def inner62_0 := unpackTriples 2 75 0x3b8000000000000f39f070000000000001e73c
def policy62_124500 : Outer := ⟨62,62,578,[⟨62,60,130816,3,inner62_0⟩]⟩
def credit62_124500 : Credit := ⟨16,4,5,1⟩
theorem band62_124500 : policy62_124500.j=62 ∧ outerCredit tables one62 two62 124500 policy62_124500 = credit62_124500 := by decide +kernel
def policy62_125440 : Outer := policy62_124500
def credit62_125440 : Credit := ⟨11,3,4,1⟩
theorem band62_125440 : policy62_125440.j=62 ∧ outerCredit tables one62 two62 125440 policy62_125440 = credit62_125440 := by decide +kernel
def policy62_126784 : Outer := policy62_125440
def credit62_126784 : Credit := ⟨6,1,3,0⟩
theorem band62_126784 : policy62_126784.j=62 ∧ outerCredit tables one62 two62 126784 policy62_126784 = credit62_126784 := by decide +kernel
def policy62_128128 : Outer := policy62_126784
def credit62_128128 : Credit := ⟨2,1,2,0⟩
theorem band62_128128 : policy62_128128.j=62 ∧ outerCredit tables one62 two62 128128 policy62_128128 = credit62_128128 := by decide +kernel
def policy62_129472 : Outer := ⟨62,62,0,[⟨62,60,130816,3,inner62_0⟩]⟩
def credit62_129472 : Credit := ⟨0,0,1,0⟩
theorem band62_129472 : policy62_129472.j=62 ∧ outerCredit tables one62 two62 129472 policy62_129472 = credit62_129472 := by decide +kernel
def policy62_130816 : Outer := ⟨62,62,0,[]⟩
def credit62_130816 : Credit := ⟨0,0,0,0⟩
theorem band62_130816 : policy62_130816.j=62 ∧ outerCredit tables one62 two62 130816 policy62_130816 = credit62_130816 := by decide +kernel
def policy62_132160 : Outer := policy62_130816
def credit62_132160 : Credit := ⟨0,0,0,0⟩
theorem band62_132160 : policy62_132160.j=62 ∧ outerCredit tables one62 two62 132160 policy62_132160 = credit62_132160 := by decide +kernel
def policy62_133056 : Outer := policy62_132160
def credit62_133056 : Credit := ⟨0,0,0,0⟩
theorem band62_133056 : policy62_133056.j=62 ∧ outerCredit tables one62 two62 133056 policy62_133056 = credit62_133056 := by decide +kernel
def policy62_133952 : Outer := policy62_133056
def credit62_133952 : Credit := ⟨0,0,0,0⟩
theorem band62_133952 : policy62_133952.j=62 ∧ outerCredit tables one62 two62 133952 policy62_133952 = credit62_133952 := by decide +kernel

end ThreeBinSub372RoughChowla1Plus1.AP3
