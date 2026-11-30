import ThreeBinSub372RoughChowla1Plus1.SlopeTable

namespace ThreeBinSub372RoughChowla1Plus1.AP3
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def one64 : List Choice := [⟨580,64,0x20682034101a080d040682010181a080d04068203410080c0d04068203410080c0d04068201018f03d040a4181a0c04060083⟩]
def two64 : Array (List Choice) := #[[],[],[⟨584,64,0x1034101a080d040682034101a08021e820520c0d060203⟩]]
theorem opts64 : validOptions [geomCell 64] false one64 &&
  (List.range 3).all (fun i => validOptions [geomCell 64,geomCell (60+2*i)] true two64[i]!) := by decide +kernel
def inner64_0 := unpackTriples 3 79 0x1c0000000000000081d003ac000000000000f39f0058000000000001e73c
def policy64_124500 : Outer := ⟨64,64,580,[⟨64,60,130816,3,inner64_0⟩]⟩
def credit64_124500 : Credit := ⟨41,4,15,4⟩
theorem band64_124500 : policy64_124500.j=64 ∧ outerCredit tables one64 two64 124500 policy64_124500 = credit64_124500 := by decide +kernel
def policy64_125440 : Outer := policy64_124500
def credit64_125440 : Credit := ⟨29,3,12,3⟩
theorem band64_125440 : policy64_125440.j=64 ∧ outerCredit tables one64 two64 125440 policy64_125440 = credit64_125440 := by decide +kernel
def policy64_126784 : Outer := policy64_125440
def credit64_126784 : Credit := ⟨18,2,9,2⟩
theorem band64_126784 : policy64_126784.j=64 ∧ outerCredit tables one64 two64 126784 policy64_126784 = credit64_126784 := by decide +kernel
def policy64_128128 : Outer := policy64_126784
def credit64_128128 : Credit := ⟨9,1,6,1⟩
theorem band64_128128 : policy64_128128.j=64 ∧ outerCredit tables one64 two64 128128 policy64_128128 = credit64_128128 := by decide +kernel
def policy64_129472 : Outer := policy64_128128
def credit64_129472 : Credit := ⟨1,0,3,1⟩
theorem band64_129472 : policy64_129472.j=64 ∧ outerCredit tables one64 two64 129472 policy64_129472 = credit64_129472 := by decide +kernel
def policy64_130816 : Outer := ⟨64,64,0,[⟨64,60,130816,3,inner64_0⟩]⟩
def credit64_130816 : Credit := ⟨0,0,2,0⟩
theorem band64_130816 : policy64_130816.j=64 ∧ outerCredit tables one64 two64 130816 policy64_130816 = credit64_130816 := by decide +kernel
def policy64_132160 : Outer := ⟨64,64,0,[]⟩
def credit64_132160 : Credit := ⟨0,0,0,0⟩
theorem band64_132160 : policy64_132160.j=64 ∧ outerCredit tables one64 two64 132160 policy64_132160 = credit64_132160 := by decide +kernel
def policy64_133056 : Outer := policy64_132160
def credit64_133056 : Credit := ⟨0,0,0,0⟩
theorem band64_133056 : policy64_133056.j=64 ∧ outerCredit tables one64 two64 133056 policy64_133056 = credit64_133056 := by decide +kernel
def policy64_133952 : Outer := policy64_133056
def credit64_133952 : Credit := ⟨0,0,0,0⟩
theorem band64_133952 : policy64_133952.j=64 ∧ outerCredit tables one64 two64 133952 policy64_133952 = credit64_133952 := by decide +kernel

end ThreeBinSub372RoughChowla1Plus1.AP3
