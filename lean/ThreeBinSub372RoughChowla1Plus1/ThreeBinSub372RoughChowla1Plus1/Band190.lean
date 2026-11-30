import ThreeBinSub372RoughChowla1Plus1.Band182

namespace ThreeBinSub372RoughChowla1Plus1.AP3
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def one190 : List Choice := []
def two190 : Array (List Choice) := #[[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]
theorem opts190 : validOptions [geomCell 190] false one190 &&
  (List.range 66).all (fun i => validOptions [geomCell 190,geomCell (60+2*i)] true two190[i]!) := by decide +kernel
def policy190_124500 : Outer := ⟨190,190,0,[]⟩
def credit190_124500 : Credit := ⟨0,0,0,0⟩
theorem band190_124500 : policy190_124500.j=190 ∧ outerCredit tables one190 two190 124500 policy190_124500 = credit190_124500 := by decide +kernel
def policy190_125440 : Outer := policy190_124500
def credit190_125440 : Credit := ⟨0,0,0,0⟩
theorem band190_125440 : policy190_125440.j=190 ∧ outerCredit tables one190 two190 125440 policy190_125440 = credit190_125440 := by
  rw [same_reference (other := 124500) (by decide +kernel : reference 125440 190=reference 124500 190)]
  exact band190_124500
def policy190_126784 : Outer := policy190_124500
def credit190_126784 : Credit := ⟨0,0,0,0⟩
theorem band190_126784 : policy190_126784.j=190 ∧ outerCredit tables one190 two190 126784 policy190_126784 = credit190_126784 := by
  rw [same_reference (other := 124500) (by decide +kernel : reference 126784 190=reference 124500 190)]
  exact band190_124500
def policy190_128128 : Outer := policy190_124500
def credit190_128128 : Credit := ⟨0,0,0,0⟩
theorem band190_128128 : policy190_128128.j=190 ∧ outerCredit tables one190 two190 128128 policy190_128128 = credit190_128128 := by
  rw [same_reference (other := 124500) (by decide +kernel : reference 128128 190=reference 124500 190)]
  exact band190_124500
def policy190_129472 : Outer := policy190_124500
def credit190_129472 : Credit := ⟨0,0,0,0⟩
theorem band190_129472 : policy190_129472.j=190 ∧ outerCredit tables one190 two190 129472 policy190_129472 = credit190_129472 := by
  rw [same_reference (other := 124500) (by decide +kernel : reference 129472 190=reference 124500 190)]
  exact band190_124500
def policy190_130816 : Outer := policy190_124500
def credit190_130816 : Credit := ⟨0,0,0,0⟩
theorem band190_130816 : policy190_130816.j=190 ∧ outerCredit tables one190 two190 130816 policy190_130816 = credit190_130816 := by
  rw [same_reference (other := 124500) (by decide +kernel : reference 130816 190=reference 124500 190)]
  exact band190_124500
def policy190_132160 : Outer := policy190_124500
def credit190_132160 : Credit := ⟨0,0,0,0⟩
theorem band190_132160 : policy190_132160.j=190 ∧ outerCredit tables one190 two190 132160 policy190_132160 = credit190_132160 := by
  rw [same_reference (other := 124500) (by decide +kernel : reference 132160 190=reference 124500 190)]
  exact band190_124500
def policy190_133056 : Outer := policy190_124500
def credit190_133056 : Credit := ⟨0,0,0,0⟩
theorem band190_133056 : policy190_133056.j=190 ∧ outerCredit tables one190 two190 133056 policy190_133056 = credit190_133056 := by
  rw [same_reference (other := 124500) (by decide +kernel : reference 133056 190=reference 124500 190)]
  exact band190_124500
def policy190_133952 : Outer := policy190_124500
def credit190_133952 : Credit := ⟨0,0,0,0⟩
theorem band190_133952 : policy190_133952.j=190 ∧ outerCredit tables one190 two190 133952 policy190_133952 = credit190_133952 := by decide +kernel

end ThreeBinSub372RoughChowla1Plus1.AP3
