import Sub38PubSub370RoughChowla1Plus1.Grid

namespace Sub38PubSub370RoughChowla1Plus1
open Grid
set_option maxHeartbeats 100000000
set_option maxRecDepth 131072


structure PinBox where
  q : Nat
  r : Nat
  choices : List (Nat × Nat)

def PinBox.valid (publicInput : Bool) (b : PinBox) :=
  b.choices.all fun (t,d) => Grid.support publicInput true t b.q b.r d


def pubBox92 : List PinBox := [
  ⟨92,92,[(570,96)]⟩]

theorem pubBox92_ok : pubBox92.all (PinBox.valid true) := by decide +kernel

def pubBox96 : List PinBox := [
  ⟨96,92,[(570,96)]⟩,
  ⟨96,96,[(570,100)]⟩]

theorem pubBox96_ok : pubBox96.all (PinBox.valid true) := by decide +kernel

def pubBox100 : List PinBox := [
  ⟨100,92,[(572,96)]⟩,
  ⟨100,96,[(572,100)]⟩,
  ⟨100,100,[(572,102)]⟩]

theorem pubBox100_ok : pubBox100.all (PinBox.valid true) := by decide +kernel

def pubBox104 : List PinBox := [
  ⟨104,92,[(572,96), (574,94)]⟩,
  ⟨104,96,[(572,100)]⟩,
  ⟨104,100,[(566,104), (572,100)]⟩,
  ⟨104,104,[(566,106)]⟩]

theorem pubBox104_ok : pubBox104.all (PinBox.valid true) := by decide +kernel

def pubBox108 : List PinBox := [
  ⟨108,92,[(574,96), (576,94)]⟩,
  ⟨108,96,[(574,100)]⟩,
  ⟨108,100,[(566,104), (574,100)]⟩,
  ⟨108,104,[(566,106)]⟩,
  ⟨108,108,[(566,106)]⟩]

theorem pubBox108_ok : pubBox108.all (PinBox.valid true) := by decide +kernel

def pubBox112 : List PinBox := [
  ⟨112,92,[(574,96), (576,94)]⟩,
  ⟨112,96,[(574,100)]⟩,
  ⟨112,100,[(566,104)]⟩,
  ⟨112,104,[(566,106)]⟩,
  ⟨112,108,[(568,106)]⟩,
  ⟨112,112,[(566,106)]⟩]

theorem pubBox112_ok : pubBox112.all (PinBox.valid true) := by decide +kernel

def pubBox116 : List PinBox := [
  ⟨116,92,[(574,96), (576,94)]⟩,
  ⟨116,96,[(566,100), (574,98)]⟩,
  ⟨116,100,[(566,104)]⟩,
  ⟨116,104,[(568,106)]⟩,
  ⟨116,108,[(568,106)]⟩,
  ⟨116,112,[(566,106), (568,104)]⟩,
  ⟨116,116,[(568,104)]⟩]

theorem pubBox116_ok : pubBox116.all (PinBox.valid true) := by decide +kernel

def pubBox120 : List PinBox := [
  ⟨120,92,[(576,96)]⟩,
  ⟨120,96,[(576,98)]⟩,
  ⟨120,100,[(568,104)]⟩,
  ⟨120,104,[(568,106)]⟩,
  ⟨120,108,[(568,106)]⟩,
  ⟨120,112,[(566,106), (568,104)]⟩,
  ⟨120,116,[(568,104)]⟩,
  ⟨120,120,[(568,102)]⟩]

theorem pubBox120_ok : pubBox120.all (PinBox.valid true) := by decide +kernel

def pubBox124 : List PinBox := [
  ⟨124,92,[(574,96), (576,92)]⟩,
  ⟨124,96,[(576,98)]⟩,
  ⟨124,100,[(568,104)]⟩,
  ⟨124,104,[(568,106)]⟩,
  ⟨124,108,[(568,106)]⟩,
  ⟨124,112,[(568,104)]⟩,
  ⟨124,116,[(568,104)]⟩,
  ⟨124,120,[(568,102)]⟩,
  ⟨124,124,[(566,102)]⟩]

theorem pubBox124_ok : pubBox124.all (PinBox.valid true) := by decide +kernel

def pubBox128 : List PinBox := [
  ⟨128,92,[(572,96), (576,92)]⟩,
  ⟨128,96,[(568,100), (574,96)]⟩,
  ⟨128,100,[(568,104)]⟩,
  ⟨128,104,[(568,106)]⟩,
  ⟨128,108,[(568,106)]⟩,
  ⟨128,112,[(568,104)]⟩,
  ⟨128,116,[(570,102)]⟩,
  ⟨128,120,[(570,102)]⟩,
  ⟨128,124,[(566,102)]⟩]

theorem pubBox128_ok : pubBox128.all (PinBox.valid true) := by decide +kernel

def pubBox132 : List PinBox := [
  ⟨132,92,[(572,94), (574,92)]⟩,
  ⟨132,100,[(568,104)]⟩,
  ⟨132,104,[(568,106)]⟩,
  ⟨132,108,[(568,106)]⟩,
  ⟨132,112,[(570,104)]⟩,
  ⟨132,116,[(570,102)]⟩,
  ⟨132,120,[(570,102)]⟩,
  ⟨132,124,[(568,100)]⟩]

theorem pubBox132_ok : pubBox132.all (PinBox.valid true) := by decide +kernel

def pubBox136 : List PinBox := [
  ⟨136,108,[(570,106)]⟩,
  ⟨136,112,[(570,104)]⟩,
  ⟨136,116,[(570,102)]⟩,
  ⟨136,120,[(572,100)]⟩]

theorem pubBox136_ok : pubBox136.all (PinBox.valid true) := by decide +kernel

def pubBox140 : List PinBox := [
  ⟨140,116,[(572,102)]⟩,
  ⟨140,120,[(572,100)]⟩]

theorem pubBox140_ok : pubBox140.all (PinBox.valid true) := by decide +kernel

def pubBox144 : List PinBox := [
  ]

theorem pubBox144_ok : pubBox144.all (PinBox.valid true) := by decide +kernel

def pubBox148 : List PinBox := [
  ]

theorem pubBox148_ok : pubBox148.all (PinBox.valid true) := by decide +kernel

def pubBox152 : List PinBox := [
  ]

theorem pubBox152_ok : pubBox152.all (PinBox.valid true) := by decide +kernel

def pubBox156 : List PinBox := [
  ]

theorem pubBox156_ok : pubBox156.all (PinBox.valid true) := by decide +kernel

def pubBox160 : List PinBox := [
  ]

theorem pubBox160_ok : pubBox160.all (PinBox.valid true) := by decide +kernel

def pubBoxes : List PinBox := pubBox92 ++ pubBox96 ++ pubBox100 ++ pubBox104 ++ pubBox108 ++ pubBox112 ++ pubBox116 ++ pubBox120 ++ pubBox124 ++ pubBox128 ++ pubBox132 ++ pubBox136 ++ pubBox140 ++ pubBox144 ++ pubBox148 ++ pubBox152 ++ pubBox156 ++ pubBox160

theorem pub_boxes_checked : pubBoxes.all (PinBox.valid true) := by
  simp only [pubBoxes,List.all_append,pubBox92_ok,
    pubBox96_ok,
    pubBox100_ok,
    pubBox104_ok,
    pubBox108_ok,
    pubBox112_ok,
    pubBox116_ok,
    pubBox120_ok,
    pubBox124_ok,
    pubBox128_ok,
    pubBox132_ok,
    pubBox136_ok,
    pubBox140_ok,
    pubBox144_ok,
    pubBox148_ok,
    pubBox152_ok,
    pubBox156_ok,
    pubBox160_ok,Bool.and_true]

def pubSeeds : List (Nat × Nat) := [(84,570), (88,570), (92,570), (96,570), (100,570), (104,574), (108,574), (112,574), (116,566), (120,566), (124,566), (128,566), (132,566), (136,566), (140,570), (144,570), (148,574), (152,574), (156,574), (160,574)]

theorem pub_seeds_checked : pubSeeds.all (fun (q,t) => Grid.support true false t q 0 (min 92 (q+4))) := by decide +kernel

def v1Box96 : List PinBox := [
  ]

theorem v1Box96_ok : v1Box96.all (PinBox.valid false) := by decide +kernel

def v1Box100 : List PinBox := [
  ]

theorem v1Box100_ok : v1Box100.all (PinBox.valid false) := by decide +kernel

def v1Box104 : List PinBox := [
  ⟨104,100,[(578,104)]⟩,
  ⟨104,104,[(574,106), (578,104)]⟩]

theorem v1Box104_ok : v1Box104.all (PinBox.valid false) := by decide +kernel

def v1Box108 : List PinBox := [
  ⟨108,96,[(578,100)]⟩,
  ⟨108,100,[(578,104)]⟩,
  ⟨108,104,[(574,106), (578,104)]⟩,
  ⟨108,108,[(578,104)]⟩]

theorem v1Box108_ok : v1Box108.all (PinBox.valid false) := by decide +kernel

def v1Box112 : List PinBox := [
  ⟨112,96,[(580,100)]⟩,
  ⟨112,100,[(578,104), (580,102)]⟩,
  ⟨112,104,[(574,106), (578,104)]⟩,
  ⟨112,108,[(578,104)]⟩,
  ⟨112,112,[(578,104)]⟩]

theorem v1Box112_ok : v1Box112.all (PinBox.valid false) := by decide +kernel

def v1Box116 : List PinBox := [
  ⟨116,96,[(584,100)]⟩,
  ⟨116,100,[(578,104), (582,102)]⟩,
  ⟨116,104,[(574,106), (578,104)]⟩,
  ⟨116,108,[(578,104)]⟩,
  ⟨116,112,[(578,104)]⟩,
  ⟨116,116,[(578,104)]⟩]

theorem v1Box116_ok : v1Box116.all (PinBox.valid false) := by decide +kernel

def v1Box120 : List PinBox := [
  ⟨120,96,[(584,100)]⟩,
  ⟨120,100,[(584,102)]⟩,
  ⟨120,104,[(574,106), (578,104), (584,102)]⟩,
  ⟨120,108,[(578,104), (584,102)]⟩,
  ⟨120,112,[(584,102)]⟩,
  ⟨120,116,[(578,104), (582,102)]⟩,
  ⟨120,120,[(578,104)]⟩]

theorem v1Box120_ok : v1Box120.all (PinBox.valid false) := by decide +kernel

def v1Box124 : List PinBox := [
  ⟨124,96,[(584,100)]⟩,
  ⟨124,100,[(584,102)]⟩,
  ⟨124,104,[(578,104), (584,102)]⟩,
  ⟨124,108,[(584,102)]⟩,
  ⟨124,112,[(584,102)]⟩,
  ⟨124,116,[(582,102)]⟩,
  ⟨124,120,[(582,102)]⟩,
  ⟨124,124,[(582,102)]⟩]

theorem v1Box124_ok : v1Box124.all (PinBox.valid false) := by decide +kernel

def v1Box128 : List PinBox := [
  ⟨128,96,[(584,100)]⟩,
  ⟨128,100,[(584,102)]⟩,
  ⟨128,104,[(584,102)]⟩,
  ⟨128,108,[(584,102)]⟩,
  ⟨128,112,[(584,102)]⟩,
  ⟨128,116,[(584,102)]⟩,
  ⟨128,120,[(584,102)]⟩,
  ⟨128,124,[(582,102)]⟩,
  ⟨128,128,[(582,102)]⟩]

theorem v1Box128_ok : v1Box128.all (PinBox.valid false) := by decide +kernel

def v1Box132 : List PinBox := [
  ⟨132,96,[(582,100)]⟩,
  ⟨132,100,[(584,102)]⟩,
  ⟨132,104,[(580,104), (584,102)]⟩,
  ⟨132,108,[(584,102)]⟩,
  ⟨132,112,[(584,102)]⟩,
  ⟨132,116,[(584,102)]⟩,
  ⟨132,120,[(584,102)]⟩,
  ⟨132,124,[(584,102)]⟩,
  ⟨132,128,[(584,102)]⟩,
  ⟨132,132,[(584,102)]⟩]

theorem v1Box132_ok : v1Box132.all (PinBox.valid false) := by decide +kernel

def v1Box136 : List PinBox := [
  ⟨136,96,[(580,100)]⟩,
  ⟨136,100,[(584,102)]⟩,
  ⟨136,104,[(580,104), (584,102)]⟩,
  ⟨136,108,[(584,102)]⟩,
  ⟨136,112,[(584,102)]⟩,
  ⟨136,116,[(584,102)]⟩,
  ⟨136,120,[(584,102)]⟩,
  ⟨136,124,[(584,102)]⟩,
  ⟨136,128,[(584,102)]⟩,
  ⟨136,132,[(584,102)]⟩,
  ⟨136,136,[(580,100)]⟩]

theorem v1Box136_ok : v1Box136.all (PinBox.valid false) := by decide +kernel

def v1Box140 : List PinBox := [
  ⟨140,96,[(580,100)]⟩,
  ⟨140,100,[(580,104), (582,102), (584,100)]⟩,
  ⟨140,104,[(580,104)]⟩,
  ⟨140,108,[(584,102)]⟩,
  ⟨140,112,[(584,102)]⟩,
  ⟨140,116,[(584,102)]⟩,
  ⟨140,120,[(584,102)]⟩,
  ⟨140,124,[(584,102)]⟩,
  ⟨140,128,[(584,102)]⟩,
  ⟨140,132,[(580,100)]⟩,
  ⟨140,136,[(578,98)]⟩,
  ⟨140,140,[(578,96)]⟩]

theorem v1Box140_ok : v1Box140.all (PinBox.valid false) := by decide +kernel

def v1Box144 : List PinBox := [
  ⟨144,96,[(580,100)]⟩,
  ⟨144,100,[(580,104), (584,100)]⟩,
  ⟨144,104,[(580,104)]⟩,
  ⟨144,108,[(582,102)]⟩,
  ⟨144,112,[(584,102)]⟩,
  ⟨144,116,[(584,102)]⟩,
  ⟨144,120,[(584,102)]⟩,
  ⟨144,124,[(584,102)]⟩,
  ⟨144,128,[(580,100)]⟩,
  ⟨144,132,[(578,98)]⟩,
  ⟨144,136,[(578,96)]⟩,
  ⟨144,140,[(578,94)]⟩,
  ⟨144,144,[(578,94)]⟩]

theorem v1Box144_ok : v1Box144.all (PinBox.valid false) := by decide +kernel

def v1Box148 : List PinBox := [
  ⟨148,96,[(580,100)]⟩,
  ⟨148,100,[(584,100)]⟩,
  ⟨148,104,[(578,104)]⟩,
  ⟨148,108,[(580,102)]⟩,
  ⟨148,112,[(582,102)]⟩,
  ⟨148,116,[(584,102)]⟩,
  ⟨148,120,[(584,102)]⟩,
  ⟨148,124,[(580,100)]⟩,
  ⟨148,128,[(578,98)]⟩,
  ⟨148,132,[(578,96)]⟩,
  ⟨148,136,[(578,94)]⟩,
  ⟨148,140,[(578,94)]⟩,
  ⟨148,144,[(580,92)]⟩]

theorem v1Box148_ok : v1Box148.all (PinBox.valid false) := by decide +kernel

def v1Box152 : List PinBox := [
  ⟨152,96,[(580,100)]⟩,
  ⟨152,100,[(580,102), (582,100)]⟩,
  ⟨152,104,[(578,104)]⟩,
  ⟨152,108,[(578,102)]⟩,
  ⟨152,112,[(580,102)]⟩,
  ⟨152,116,[(584,100)]⟩,
  ⟨152,120,[(580,100)]⟩,
  ⟨152,124,[(578,98)]⟩,
  ⟨152,128,[(578,96)]⟩,
  ⟨152,132,[(578,94)]⟩,
  ⟨152,136,[(578,94)]⟩,
  ⟨152,140,[(580,92)]⟩,
  ⟨152,144,[(580,92)]⟩,
  ⟨152,148,[(578,90)]⟩]

theorem v1Box152_ok : v1Box152.all (PinBox.valid false) := by decide +kernel

def v1Box156 : List PinBox := [
  ⟨156,96,[(582,100)]⟩,
  ⟨156,100,[(580,102), (582,100)]⟩,
  ⟨156,112,[(580,100)]⟩,
  ⟨156,116,[(582,100)]⟩,
  ⟨156,120,[(580,98)]⟩,
  ⟨156,136,[(580,92)]⟩,
  ⟨156,140,[(580,92)]⟩,
  ⟨156,144,[(580,90)]⟩]

theorem v1Box156_ok : v1Box156.all (PinBox.valid false) := by decide +kernel

def v1Box160 : List PinBox := [
  ⟨160,96,[(582,100)]⟩,
  ⟨160,100,[(582,100)]⟩]

theorem v1Box160_ok : v1Box160.all (PinBox.valid false) := by decide +kernel

def v1Boxes : List PinBox := v1Box96 ++ v1Box100 ++ v1Box104 ++ v1Box108 ++ v1Box112 ++ v1Box116 ++ v1Box120 ++ v1Box124 ++ v1Box128 ++ v1Box132 ++ v1Box136 ++ v1Box140 ++ v1Box144 ++ v1Box148 ++ v1Box152 ++ v1Box156 ++ v1Box160

theorem v1_boxes_checked : v1Boxes.all (PinBox.valid false) := by
  simp only [v1Boxes,List.all_append,v1Box96_ok,
    v1Box100_ok,
    v1Box104_ok,
    v1Box108_ok,
    v1Box112_ok,
    v1Box116_ok,
    v1Box120_ok,
    v1Box124_ok,
    v1Box128_ok,
    v1Box132_ok,
    v1Box136_ok,
    v1Box140_ok,
    v1Box144_ok,
    v1Box148_ok,
    v1Box152_ok,
    v1Box156_ok,
    v1Box160_ok,Bool.and_true]

def v1Seeds : List (Nat × Nat) := [(84,578), (88,578), (92,578), (96,578), (100,578), (104,578), (108,578), (112,578), (116,582), (120,578), (124,582), (128,578), (132,574), (136,570), (140,570), (144,570), (148,574), (152,574), (156,578), (160,578)]

theorem v1_seeds_checked : v1Seeds.all (fun (q,t) => Grid.support false false t q 0 (min 96 (q+4))) := by decide +kernel

end Sub38PubSub370RoughChowla1Plus1
