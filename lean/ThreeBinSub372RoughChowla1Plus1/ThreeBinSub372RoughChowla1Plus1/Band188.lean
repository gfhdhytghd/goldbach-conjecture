import ThreeBinSub372RoughChowla1Plus1.Band180

namespace ThreeBinSub372RoughChowla1Plus1.AP3
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def one188 : List Choice := []
def two188 : Array (List Choice) := #[[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]
theorem opts188 : validOptions [geomCell 188] false one188 &&
  (List.range 65).all (fun i => validOptions [geomCell 188,geomCell (60+2*i)] true two188[i]!) := by decide +kernel
def inner188_0 := unpackTriples 1 18 0x30660
def inner188_1 := unpackTriples 1 11 0x65e
def inner188_2 := unpackTriples 1 11 0x65c
def inner188_3 := unpackTriples 1 11 0x65a
def inner188_4 := unpackTriples 1 18 0x2c658
def inner188_5 := unpackTriples 1 11 0x656
def inner188_6 := unpackTriples 1 11 0x654
def inner188_7 := unpackTriples 1 18 0x28652
def inner188_8 := unpackTriples 1 18 0x28650
def inner188_9 := unpackTriples 1 11 0x64e
def inner188_10 := unpackTriples 1 11 0x64c
def inner188_11 := unpackTriples 1 11 0x64a
def inner188_12 := unpackTriples 1 18 0x24648
def inner188_13 := unpackTriples 1 11 0x646
def inner188_14 := unpackTriples 1 11 0x644
def inner188_15 := unpackTriples 1 11 0x642
def inner188_16 := unpackTriples 1 18 0x20640
def inner188_17 := unpackTriples 1 11 0x63e
def inner188_18 := unpackTriples 1 17 0x1e63c
def policy188_124500 : Outer := ⟨188,72,0,[⟨96,60,133056,1,inner188_0⟩,⟨98,60,133056,1,inner188_1⟩,⟨100,60,133056,1,inner188_2⟩,⟨102,60,133056,1,inner188_3⟩,⟨104,60,133056,1,inner188_4⟩,⟨106,60,133056,1,inner188_5⟩,⟨108,60,133056,1,inner188_6⟩,⟨110,60,133056,1,inner188_7⟩,⟨112,60,133056,1,inner188_8⟩,⟨114,60,133056,1,inner188_9⟩,⟨116,60,133056,1,inner188_10⟩,⟨118,60,133056,1,inner188_11⟩,⟨120,60,133056,1,inner188_12⟩,⟨122,60,133056,1,inner188_13⟩,⟨124,60,133056,1,inner188_14⟩,⟨126,60,133056,1,inner188_15⟩,⟨128,60,133056,1,inner188_16⟩,⟨130,60,133056,1,inner188_17⟩,⟨132,60,133056,1,inner188_18⟩]⟩
def credit188_124500 : Credit := ⟨0,0,3420,50⟩
theorem band188_124500 : policy188_124500.j=188 ∧ outerCredit tables one188 two188 124500 policy188_124500 = credit188_124500 := by decide +kernel
def policy188_125440 : Outer := policy188_124500
def credit188_125440 : Credit := ⟨0,0,3420,50⟩
theorem band188_125440 : policy188_125440.j=188 ∧ outerCredit tables one188 two188 125440 policy188_125440 = credit188_125440 := by
  rw [same_reference (other := 124500) (by decide +kernel : reference 125440 188=reference 124500 188)]
  exact band188_124500
def policy188_126784 : Outer := policy188_124500
def credit188_126784 : Credit := ⟨0,0,3420,50⟩
theorem band188_126784 : policy188_126784.j=188 ∧ outerCredit tables one188 two188 126784 policy188_126784 = credit188_126784 := by
  rw [same_reference (other := 124500) (by decide +kernel : reference 126784 188=reference 124500 188)]
  exact band188_124500
def policy188_128128 : Outer := policy188_124500
def credit188_128128 : Credit := ⟨0,0,3420,50⟩
theorem band188_128128 : policy188_128128.j=188 ∧ outerCredit tables one188 two188 128128 policy188_128128 = credit188_128128 := by
  rw [same_reference (other := 124500) (by decide +kernel : reference 128128 188=reference 124500 188)]
  exact band188_124500
def policy188_129472 : Outer := policy188_124500
def credit188_129472 : Credit := ⟨0,0,3420,50⟩
theorem band188_129472 : policy188_129472.j=188 ∧ outerCredit tables one188 two188 129472 policy188_129472 = credit188_129472 := by
  rw [same_reference (other := 124500) (by decide +kernel : reference 129472 188=reference 124500 188)]
  exact band188_124500
def policy188_130816 : Outer := policy188_124500
def credit188_130816 : Credit := ⟨0,0,3420,50⟩
theorem band188_130816 : policy188_130816.j=188 ∧ outerCredit tables one188 two188 130816 policy188_130816 = credit188_130816 := by
  rw [same_reference (other := 124500) (by decide +kernel : reference 130816 188=reference 124500 188)]
  exact band188_124500
def policy188_132160 : Outer := policy188_124500
def credit188_132160 : Credit := ⟨0,0,3420,50⟩
theorem band188_132160 : policy188_132160.j=188 ∧ outerCredit tables one188 two188 132160 policy188_132160 = credit188_132160 := by
  rw [same_reference (other := 124500) (by decide +kernel : reference 132160 188=reference 124500 188)]
  exact band188_124500
def policy188_133056 : Outer := policy188_124500
def credit188_133056 : Credit := ⟨0,0,3420,50⟩
theorem band188_133056 : policy188_133056.j=188 ∧ outerCredit tables one188 two188 133056 policy188_133056 = credit188_133056 := by
  rw [same_reference (other := 124500) (by decide +kernel : reference 133056 188=reference 124500 188)]
  exact band188_124500
def policy188_133952 : Outer := ⟨188,188,0,[]⟩
def credit188_133952 : Credit := ⟨0,0,0,0⟩
theorem band188_133952 : policy188_133952.j=188 ∧ outerCredit tables one188 two188 133952 policy188_133952 = credit188_133952 := by decide +kernel

end ThreeBinSub372RoughChowla1Plus1.AP3
