import ThreeBinSub372RoughChowla1Plus1.SlopeTable

namespace ThreeBinSub372RoughChowla1Plus1.AP3
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def one66 : List Choice := [⟨580,66,0x20682034101a080d040682010181a080d04068203410080c0d04068203410080c0d04068201018f03d040a4181a0c04060083⟩]
def two66 : Array (List Choice) := #[[],[],[],[⟨584,66,0x20682034101a080d040682034101a08021e820520c0d060203⟩]]
theorem opts66 : validOptions [geomCell 66] false one66 &&
  (List.range 4).all (fun i => validOptions [geomCell 66,geomCell (60+2*i)] true two66[i]!) := by decide +kernel
def inner66_0 := unpackTriples 4 83 0xee0000000000000040e841c0000000000000081d0003ac000000000000f39f00058000000000001e73c
def policy66_124500 : Outer := ⟨66,66,580,[⟨66,60,130816,3,inner66_0⟩]⟩
def credit66_124500 : Credit := ⟨95,5,37,11⟩
theorem band66_124500 : policy66_124500.j=66 ∧ outerCredit tables one66 two66 124500 policy66_124500 = credit66_124500 := by decide +kernel
def policy66_125440 : Outer := policy66_124500
def credit66_125440 : Credit := ⟨71,4,29,9⟩
theorem band66_125440 : policy66_125440.j=66 ∧ outerCredit tables one66 two66 125440 policy66_125440 = credit66_125440 := by decide +kernel
def policy66_126784 : Outer := policy66_125440
def credit66_126784 : Credit := ⟨42,2,20,6⟩
theorem band66_126784 : policy66_126784.j=66 ∧ outerCredit tables one66 two66 126784 policy66_126784 = credit66_126784 := by decide +kernel
def inner66_1 := unpackTriples 4 83 0xeeee0000000000003ce841c0000000000000081d0003ac000000000000f39f00058000000000001e73c
def policy66_128128 : Outer := ⟨66,66,580,[⟨66,60,130816,3,inner66_1⟩]⟩
def credit66_128128 : Credit := ⟨21,1,12,4⟩
theorem band66_128128 : policy66_128128.j=66 ∧ outerCredit tables one66 two66 128128 policy66_128128 = credit66_128128 := by decide +kernel
def inner66_2 := unpackTriples 4 83 0xeeeeeeee0000000034e841ddc00000000000079d0003ac000000000000f39f00058000000000001e73c
def policy66_129472 : Outer := ⟨66,66,580,[⟨66,60,130816,3,inner66_2⟩]⟩
def credit66_129472 : Credit := ⟨4,0,7,2⟩
theorem band66_129472 : policy66_129472.j=66 ∧ outerCredit tables one66 two66 129472 policy66_129472 = credit66_129472 := by decide +kernel
def inner66_3 := unpackTriples 4 83 0xeeeeeeeeeeee00002ce841ddddddc0000000069d0003ac000000000000f39f00058000000000001e73c
def policy66_130816 : Outer := ⟨66,66,0,[⟨66,60,130816,3,inner66_3⟩]⟩
def credit66_130816 : Credit := ⟨0,0,2,2⟩
theorem band66_130816 : policy66_130816.j=66 ∧ outerCredit tables one66 two66 130816 policy66_130816 = credit66_130816 := by decide +kernel
def policy66_132160 : Outer := ⟨66,66,0,[]⟩
def credit66_132160 : Credit := ⟨0,0,0,0⟩
theorem band66_132160 : policy66_132160.j=66 ∧ outerCredit tables one66 two66 132160 policy66_132160 = credit66_132160 := by decide +kernel
def policy66_133056 : Outer := policy66_132160
def credit66_133056 : Credit := ⟨0,0,0,0⟩
theorem band66_133056 : policy66_133056.j=66 ∧ outerCredit tables one66 two66 133056 policy66_133056 = credit66_133056 := by decide +kernel
def policy66_133952 : Outer := policy66_133056
def credit66_133952 : Credit := ⟨0,0,0,0⟩
theorem band66_133952 : policy66_133952.j=66 ∧ outerCredit tables one66 two66 133952 policy66_133952 = credit66_133952 := by decide +kernel

end ThreeBinSub372RoughChowla1Plus1.AP3
