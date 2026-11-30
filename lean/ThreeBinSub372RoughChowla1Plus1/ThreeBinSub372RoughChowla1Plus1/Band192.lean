import ThreeBinSub372RoughChowla1Plus1.Band184

namespace ThreeBinSub372RoughChowla1Plus1.AP3
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def one192 : List Choice := []
def two192 : Array (List Choice) := #[[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]
theorem opts192 : validOptions [geomCell 192] false one192 &&
  (List.range 67).all (fun i => validOptions [geomCell 192,geomCell (60+2*i)] true two192[i]!) := by decide +kernel
def policy192_124500 : Outer := ⟨192,192,0,[]⟩
def credit192_124500 : Credit := ⟨0,0,0,0⟩
theorem band192_124500 : policy192_124500.j=192 ∧ outerCredit tables one192 two192 124500 policy192_124500 = credit192_124500 := by decide +kernel
def policy192_125440 : Outer := policy192_124500
def credit192_125440 : Credit := ⟨0,0,0,0⟩
theorem band192_125440 : policy192_125440.j=192 ∧ outerCredit tables one192 two192 125440 policy192_125440 = credit192_125440 := by
  rw [same_reference (other := 124500) (by decide +kernel : reference 125440 192=reference 124500 192)]
  exact band192_124500
def policy192_126784 : Outer := policy192_124500
def credit192_126784 : Credit := ⟨0,0,0,0⟩
theorem band192_126784 : policy192_126784.j=192 ∧ outerCredit tables one192 two192 126784 policy192_126784 = credit192_126784 := by
  rw [same_reference (other := 124500) (by decide +kernel : reference 126784 192=reference 124500 192)]
  exact band192_124500
def policy192_128128 : Outer := policy192_124500
def credit192_128128 : Credit := ⟨0,0,0,0⟩
theorem band192_128128 : policy192_128128.j=192 ∧ outerCredit tables one192 two192 128128 policy192_128128 = credit192_128128 := by
  rw [same_reference (other := 124500) (by decide +kernel : reference 128128 192=reference 124500 192)]
  exact band192_124500
def policy192_129472 : Outer := policy192_124500
def credit192_129472 : Credit := ⟨0,0,0,0⟩
theorem band192_129472 : policy192_129472.j=192 ∧ outerCredit tables one192 two192 129472 policy192_129472 = credit192_129472 := by
  rw [same_reference (other := 124500) (by decide +kernel : reference 129472 192=reference 124500 192)]
  exact band192_124500
def policy192_130816 : Outer := policy192_124500
def credit192_130816 : Credit := ⟨0,0,0,0⟩
theorem band192_130816 : policy192_130816.j=192 ∧ outerCredit tables one192 two192 130816 policy192_130816 = credit192_130816 := by
  rw [same_reference (other := 124500) (by decide +kernel : reference 130816 192=reference 124500 192)]
  exact band192_124500
def policy192_132160 : Outer := policy192_124500
def credit192_132160 : Credit := ⟨0,0,0,0⟩
theorem band192_132160 : policy192_132160.j=192 ∧ outerCredit tables one192 two192 132160 policy192_132160 = credit192_132160 := by
  rw [same_reference (other := 124500) (by decide +kernel : reference 132160 192=reference 124500 192)]
  exact band192_124500
def policy192_133056 : Outer := policy192_124500
def credit192_133056 : Credit := ⟨0,0,0,0⟩
theorem band192_133056 : policy192_133056.j=192 ∧ outerCredit tables one192 two192 133056 policy192_133056 = credit192_133056 := by
  rw [same_reference (other := 124500) (by decide +kernel : reference 133056 192=reference 124500 192)]
  exact band192_124500
def policy192_133952 : Outer := policy192_124500
def credit192_133952 : Credit := ⟨0,0,0,0⟩
theorem band192_133952 : policy192_133952.j=192 ∧ outerCredit tables one192 two192 133952 policy192_133952 = credit192_133952 := by decide +kernel

end ThreeBinSub372RoughChowla1Plus1.AP3
