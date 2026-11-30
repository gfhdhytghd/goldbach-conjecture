import ThreeBinSub372RoughChowla1Plus1.Band064

namespace ThreeBinSub372RoughChowla1Plus1.AP3
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def one72 : List Choice := [⟨570,72,0x20083⟩]
def two72 : Array (List Choice) := #[[],[],[],[],[],[],[⟨576,72,0x90c075a826092180eb504c1216016bca3220fd5e5010c0210c260703aba13038a6bca3218f55e5010c0210c26070087d1dc30b63e8be180113028580eaf2b0883d57946431eabca0218042184c0e3a8fa3b8616c7d17c300226051b47d1c430b63e8be1801130284a148403818ea3e8ee18021f4770c2d8fa2f860044c0a368fa388616c7d17c3000260509429080703094290801052100e0601052100e060203⟩,⟨586,64,0x2010fa3b8616c7d17c30043e8be18021f45f0c010fa2f860088317c3004418be1802274670c2a93a1000130284a148400829080105210020a420041484008290801062103104070309429080105210020a42004148400829080106210020c42062080e060105210020a42004148400831080106210310418820381804148400831080106210310418820c4101c0c0d040682034101a080d040203⟩]]
theorem opts72 : validOptions [geomCell 72] false one72 &&
  (List.range 7).all (fun i => validOptions [geomCell 72,geomCell (60+2*i)] true two72[i]!) := by decide +kernel
def inner72_0 := unpackTriples 1 95 0x600000000000000000024648
def policy72_124500 : Outer := ⟨72,72,570,[⟨72,72,129024,3,inner72_0⟩]⟩
def credit72_124500 : Credit := ⟨631,237,31,4⟩
theorem band72_124500 : policy72_124500.j=72 ∧ outerCredit tables one72 two72 124500 policy72_124500 = credit72_124500 := by decide +kernel
def policy72_125440 : Outer := policy72_124500
def credit72_125440 : Credit := ⟨407,176,22,3⟩
theorem band72_125440 : policy72_125440.j=72 ∧ outerCredit tables one72 two72 125440 policy72_125440 = credit72_125440 := by decide +kernel
def policy72_126784 : Outer := policy72_125440
def credit72_126784 : Credit := ⟨146,99,10,1⟩
theorem band72_126784 : policy72_126784.j=72 ∧ outerCredit tables one72 two72 126784 policy72_126784 = credit72_126784 := by decide +kernel
def inner72_1 := unpackTriples 1 67 0x77777777777012648
def policy72_128128 : Outer := ⟨72,72,0,[⟨72,72,129024,3,inner72_1⟩]⟩
def credit72_128128 : Credit := ⟨0,36,0,0⟩
theorem band72_128128 : policy72_128128.j=72 ∧ outerCredit tables one72 two72 128128 policy72_128128 = credit72_128128 := by decide +kernel
def inner72_2 := unpackTriples 7 75 0x1ddddddddc04992003bbbbbbaeeec091a30077777775ddd812344eeeeeeeeebbbb024685ddddddddd7760048d03bbbbbbbaeeec00939f077777775ddd801273c
def policy72_129472 : Outer := ⟨72,72,0,[⟨72,60,131264,3,inner72_2⟩]⟩
def credit72_129472 : Credit := ⟨0,1,0,9⟩
theorem band72_129472 : policy72_129472.j=72 ∧ outerCredit tables one72 two72 129472 policy72_129472 = credit72_129472 := by decide +kernel
def inner72_3 := unpackTriples 7 75 0x1dddddc00499200003bbbbaeec0091a30000777775dd801234400eeeeeeebbb002468401ddddddd7760048d03bbbbbbbaeeec00939f077777775ddd801273c
def policy72_130816 : Outer := ⟨72,72,0,[⟨72,60,131264,3,inner72_3⟩]⟩
def credit72_130816 : Credit := ⟨0,0,0,2⟩
theorem band72_130816 : policy72_130816.j=72 ∧ outerCredit tables one72 two72 130816 policy72_130816 = credit72_130816 := by decide +kernel
def policy72_132160 : Outer := ⟨72,72,0,[]⟩
def credit72_132160 : Credit := ⟨0,0,0,0⟩
theorem band72_132160 : policy72_132160.j=72 ∧ outerCredit tables one72 two72 132160 policy72_132160 = credit72_132160 := by decide +kernel
def policy72_133056 : Outer := policy72_132160
def credit72_133056 : Credit := ⟨0,0,0,0⟩
theorem band72_133056 : policy72_133056.j=72 ∧ outerCredit tables one72 two72 133056 policy72_133056 = credit72_133056 := by decide +kernel
def policy72_133952 : Outer := policy72_133056
def credit72_133952 : Credit := ⟨0,0,0,0⟩
theorem band72_133952 : policy72_133952.j=72 ∧ outerCredit tables one72 two72 133952 policy72_133952 = credit72_133952 := by decide +kernel

end ThreeBinSub372RoughChowla1Plus1.AP3
