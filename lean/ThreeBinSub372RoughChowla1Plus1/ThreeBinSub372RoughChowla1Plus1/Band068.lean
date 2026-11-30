import ThreeBinSub372RoughChowla1Plus1.Band060

namespace ThreeBinSub372RoughChowla1Plus1.AP3
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def one68 : List Choice := [⟨582,68,0x84e148400829080105210020a420041484008290801052100e060682034101a080d04068203410080c0d040682034101a080d040682010181a080d040682034101a0804060682034101a08021e820520c0d06020303410043d040087a0814830087a08148303418043d040a4181a0c0406010f410021e820520c021e820520c0d06010f4102906068301018043d040a4181a0c04060083⟩]
def two68 : Array (List Choice) := #[[],[],[],[],[⟨584,68,0x11d47d1dc30b63e8be18021f45f0c010fa2f860087d17c30043e8be18021f45f0c011062f860004c0a1285210020a42004148400829080105210020a4200414840381804148400829080105210020a42004148400829081882038181a080d040682034101a080d040203⟩]]
theorem opts68 : validOptions [geomCell 68] false one68 &&
  (List.range 5).all (fun i => validOptions [geomCell 68,geomCell (60+2*i)] true two68[i]!) := by decide +kernel
def inner68_0 := unpackTriples 5 87 0x77700000000000000207440ee0000000000000040e8401c0000000000000081d00003b8000000000000f39f000070000000000001e73c
def policy68_124500 : Outer := ⟨68,68,582,[⟨68,60,130816,3,inner68_0⟩]⟩
def credit68_124500 : Credit := ⟨217,6,73,19⟩
theorem band68_124500 : policy68_124500.j=68 ∧ outerCredit tables one68 two68 124500 policy68_124500 = credit68_124500 := by decide +kernel
def inner68_1 := unpackTriples 1 87 0x7770000000000000020744
def policy68_125440 : Outer := ⟨68,68,582,[⟨68,68,130816,3,inner68_1⟩]⟩
def credit68_125440 : Credit := ⟨164,66,10,0⟩
theorem band68_125440 : policy68_125440.j=68 ∧ outerCredit tables one68 two68 125440 policy68_125440 = credit68_125440 := by decide +kernel
def inner68_2 := unpackTriples 1 87 0x7777777777777000016744
def policy68_126784 : Outer := ⟨68,68,582,[⟨68,68,130816,3,inner68_2⟩]⟩
def credit68_126784 : Credit := ⟨104,43,5,0⟩
theorem band68_126784 : policy68_126784.j=68 ∧ outerCredit tables one68 two68 126784 policy68_126784 = credit68_126784 := by decide +kernel
def inner68_3 := unpackTriples 1 83 0x777777777777770012744
def policy68_128128 : Outer := ⟨68,68,582,[⟨68,68,130816,3,inner68_3⟩]⟩
def credit68_128128 : Credit := ⟨58,25,1,0⟩
theorem band68_128128 : policy68_128128.j=68 ∧ outerCredit tables one68 two68 128128 policy68_128128 = credit68_128128 := by decide +kernel
def inner68_4 := unpackTriples 5 83 0x7777777777770012744eeeeeeebbbbbbb0024e841dddddd77777760049d0003bbbbaeeeec0000b39f00070000000000001e73c
def policy68_129472 : Outer := ⟨68,68,582,[⟨68,60,130816,3,inner68_4⟩]⟩
def credit68_129472 : Credit := ⟨20,0,4,7⟩
theorem band68_129472 : policy68_129472.j=68 ∧ outerCredit tables one68 two68 129472 policy68_129472 = credit68_129472 := by decide +kernel
def inner68_5 := unpackTriples 5 75 0x77777777770012744eeeeebbbbbbb0024e85ddddd77777760049d03bbbbaeeeeeec00939f077775ddddd8001273c
def policy68_130816 : Outer := ⟨68,68,0,[⟨68,60,130816,3,inner68_5⟩]⟩
def credit68_130816 : Credit := ⟨0,0,0,3⟩
theorem band68_130816 : policy68_130816.j=68 ∧ outerCredit tables one68 two68 130816 policy68_130816 = credit68_130816 := by decide +kernel
def policy68_132160 : Outer := ⟨68,68,0,[]⟩
def credit68_132160 : Credit := ⟨0,0,0,0⟩
theorem band68_132160 : policy68_132160.j=68 ∧ outerCredit tables one68 two68 132160 policy68_132160 = credit68_132160 := by decide +kernel
def policy68_133056 : Outer := policy68_132160
def credit68_133056 : Credit := ⟨0,0,0,0⟩
theorem band68_133056 : policy68_133056.j=68 ∧ outerCredit tables one68 two68 133056 policy68_133056 = credit68_133056 := by decide +kernel
def policy68_133952 : Outer := policy68_133056
def credit68_133952 : Credit := ⟨0,0,0,0⟩
theorem band68_133952 : policy68_133952.j=68 ∧ outerCredit tables one68 two68 133952 policy68_133952 = credit68_133952 := by decide +kernel

end ThreeBinSub372RoughChowla1Plus1.AP3
