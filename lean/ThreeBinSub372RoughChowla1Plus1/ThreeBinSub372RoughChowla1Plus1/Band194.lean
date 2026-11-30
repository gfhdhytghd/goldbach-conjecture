import ThreeBinSub372RoughChowla1Plus1.Band186

namespace ThreeBinSub372RoughChowla1Plus1.AP3
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def one194 : List Choice := []
def two194 : Array (List Choice) := #[[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]
theorem opts194 : validOptions [geomCell 194] false one194 &&
  (List.range 68).all (fun i => validOptions [geomCell 194,geomCell (60+2*i)] true two194[i]!) := by decide +kernel
def policy194_124500 : Outer := ⟨194,194,0,[]⟩
def credit194_124500 : Credit := ⟨0,0,0,0⟩
theorem band194_124500 : policy194_124500.j=194 ∧ outerCredit tables one194 two194 124500 policy194_124500 = credit194_124500 := by decide +kernel
def policy194_125440 : Outer := policy194_124500
def credit194_125440 : Credit := ⟨0,0,0,0⟩
theorem band194_125440 : policy194_125440.j=194 ∧ outerCredit tables one194 two194 125440 policy194_125440 = credit194_125440 := by
  rw [same_reference (other := 124500) (by decide +kernel : reference 125440 194=reference 124500 194)]
  exact band194_124500
def policy194_126784 : Outer := policy194_124500
def credit194_126784 : Credit := ⟨0,0,0,0⟩
theorem band194_126784 : policy194_126784.j=194 ∧ outerCredit tables one194 two194 126784 policy194_126784 = credit194_126784 := by
  rw [same_reference (other := 124500) (by decide +kernel : reference 126784 194=reference 124500 194)]
  exact band194_124500
def policy194_128128 : Outer := policy194_124500
def credit194_128128 : Credit := ⟨0,0,0,0⟩
theorem band194_128128 : policy194_128128.j=194 ∧ outerCredit tables one194 two194 128128 policy194_128128 = credit194_128128 := by
  rw [same_reference (other := 124500) (by decide +kernel : reference 128128 194=reference 124500 194)]
  exact band194_124500
def policy194_129472 : Outer := policy194_124500
def credit194_129472 : Credit := ⟨0,0,0,0⟩
theorem band194_129472 : policy194_129472.j=194 ∧ outerCredit tables one194 two194 129472 policy194_129472 = credit194_129472 := by
  rw [same_reference (other := 124500) (by decide +kernel : reference 129472 194=reference 124500 194)]
  exact band194_124500
def policy194_130816 : Outer := policy194_124500
def credit194_130816 : Credit := ⟨0,0,0,0⟩
theorem band194_130816 : policy194_130816.j=194 ∧ outerCredit tables one194 two194 130816 policy194_130816 = credit194_130816 := by
  rw [same_reference (other := 124500) (by decide +kernel : reference 130816 194=reference 124500 194)]
  exact band194_124500
def policy194_132160 : Outer := policy194_124500
def credit194_132160 : Credit := ⟨0,0,0,0⟩
theorem band194_132160 : policy194_132160.j=194 ∧ outerCredit tables one194 two194 132160 policy194_132160 = credit194_132160 := by
  rw [same_reference (other := 124500) (by decide +kernel : reference 132160 194=reference 124500 194)]
  exact band194_124500
def policy194_133056 : Outer := policy194_124500
def credit194_133056 : Credit := ⟨0,0,0,0⟩
theorem band194_133056 : policy194_133056.j=194 ∧ outerCredit tables one194 two194 133056 policy194_133056 = credit194_133056 := by
  rw [same_reference (other := 124500) (by decide +kernel : reference 133056 194=reference 124500 194)]
  exact band194_124500
def policy194_133952 : Outer := policy194_124500
def credit194_133952 : Credit := ⟨0,0,0,0⟩
theorem band194_133952 : policy194_133952.j=194 ∧ outerCredit tables one194 two194 133952 policy194_133952 = credit194_133952 := by decide +kernel

end ThreeBinSub372RoughChowla1Plus1.AP3
