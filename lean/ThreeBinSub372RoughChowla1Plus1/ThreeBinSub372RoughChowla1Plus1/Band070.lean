import ThreeBinSub372RoughChowla1Plus1.Band062

namespace ThreeBinSub372RoughChowla1Plus1.AP3
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def one70 : List Choice := [⟨576,70,0x200808790a0081401a0e1747d17c30043e8be18021f45f0c0006814270a4200414840082908070309c29080105210020a4201c0c0d040682010184e1484008290801052100e06068203410080c0d040682010181a0804060083⟩]
def two70 : Array (List Choice) := #[[],[],[],[],[],[⟨584,64,0x804148400829080105210020a42004148400829081882038181a080d040682034101a080d040203⟩]]
theorem opts70 : validOptions [geomCell 70] false one70 &&
  (List.range 6).all (fun i => validOptions [geomCell 70,geomCell (60+2*i)] true two70[i]!) := by decide +kernel
def inner70_0 := unpackTriples 6 91 0x33bbbbbbbb800000000d3230777777777000000001a34400eeeeeeeb0000000034e84001c0000000000000081d000003b8000000000000f39f0000070000000000001e73c
def policy70_124500 : Outer := ⟨70,70,576,[⟨70,60,130816,3,inner70_0⟩]⟩
def credit70_124500 : Credit := ⟨393,7,116,42⟩
theorem band70_124500 : policy70_124500.j=70 ∧ outerCredit tables one70 two70 124500 policy70_124500 = credit70_124500 := by decide +kernel
def inner70_1 := unpackTriples 6 91 0x33bbbbbbbbbbbb80000b3230777777777777700001634400eeeeeeeb0000000034e84001dddddd60000000069d000003b8000000000000f39f0000070000000000001e73c
def policy70_125440 : Outer := ⟨70,70,576,[⟨70,60,130816,3,inner70_1⟩]⟩
def credit70_125440 : Credit := ⟨288,6,80,37⟩
theorem band70_125440 : policy70_125440.j=70 ∧ outerCredit tables one70 two70 125440 policy70_125440 = credit70_125440 := by decide +kernel
def inner70_2 := unpackTriples 6 91 0x33bbbbbbbbbbbbbbb8093230777777777777777701234400eeeeeeebbbbb00002ce84001dddddd77776000059d000003bbbbac00000000d39f0000070000000000001e73c
def policy70_126784 : Outer := ⟨70,70,576,[⟨70,60,130816,3,inner70_2⟩]⟩
def credit70_126784 : Credit := ⟨160,3,36,35⟩
theorem band70_126784 : policy70_126784.j=70 ∧ outerCredit tables one70 two70 126784 policy70_126784 = credit70_126784 := by decide +kernel
def inner70_3 := unpackTriples 6 83 0x3bbbbbbbbbbbbbb809323777777777777777012344eeeeeeebbbbbbbb024e841dddddd77777760049d0003bbbbaeeeec0000b39f00077775800000001a73c
def policy70_128128 : Outer := ⟨70,70,576,[⟨70,60,130816,3,inner70_3⟩]⟩
def credit70_128128 : Credit := ⟨57,2,6,29⟩
theorem band70_128128 : policy70_128128.j=70 ∧ outerCredit tables one70 two70 128128 policy70_128128 = credit70_128128 := by decide +kernel
def inner70_4 := unpackTriples 6 83 0x3bbbbbbbbbbb8009323007777777777770012344eeeeeeebbbbbbb0024e841dddddd77777760049d0003bbbbaeeeeeec00939f00077775dddddd801273c
def policy70_129472 : Outer := ⟨70,70,0,[⟨70,60,130816,3,inner70_4⟩]⟩
def credit70_129472 : Credit := ⟨0,0,0,14⟩
theorem band70_129472 : policy70_129472.j=70 ∧ outerCredit tables one70 two70 129472 policy70_129472 = credit70_129472 := by decide +kernel
def inner70_5 := unpackTriples 6 75 0x3bbbbbbbbb80093230077777777770012344eeeeebbbbbbb0024e85ddddd77777760049d03bbbbaeeeeeec00939f077775dddddd801273c
def policy70_130816 : Outer := ⟨70,70,0,[⟨70,60,130816,3,inner70_5⟩]⟩
def credit70_130816 : Credit := ⟨0,0,0,4⟩
theorem band70_130816 : policy70_130816.j=70 ∧ outerCredit tables one70 two70 130816 policy70_130816 = credit70_130816 := by decide +kernel
def policy70_132160 : Outer := ⟨70,70,0,[]⟩
def credit70_132160 : Credit := ⟨0,0,0,0⟩
theorem band70_132160 : policy70_132160.j=70 ∧ outerCredit tables one70 two70 132160 policy70_132160 = credit70_132160 := by decide +kernel
def policy70_133056 : Outer := policy70_132160
def credit70_133056 : Credit := ⟨0,0,0,0⟩
theorem band70_133056 : policy70_133056.j=70 ∧ outerCredit tables one70 two70 133056 policy70_133056 = credit70_133056 := by decide +kernel
def policy70_133952 : Outer := policy70_133056
def credit70_133952 : Credit := ⟨0,0,0,0⟩
theorem band70_133952 : policy70_133952.j=70 ∧ outerCredit tables one70 two70 133952 policy70_133952 = credit70_133952 := by decide +kernel

end ThreeBinSub372RoughChowla1Plus1.AP3
