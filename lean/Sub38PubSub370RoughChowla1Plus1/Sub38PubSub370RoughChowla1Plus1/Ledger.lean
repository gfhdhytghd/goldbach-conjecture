import Sub38PubSub370RoughChowla1Plus1.Cells

namespace Sub38PubSub370RoughChowla1Plus1.Cells

set_option maxHeartbeats 100000000
set_option maxRecDepth 262144

structure Band where
  q : Nat
  amounts : List (Nat × Nat)

def Band.checked (p : Bool) (b : Band) :=
  b.amounts.all fun (cap,amount) => decide (amount ≤ smallBand p b.q cap)

def pubSavings92 : Band := ⟨92, [(0,1770267332511173)]⟩
theorem pubSavings92_checked : pubSavings92.checked true := by decide +kernel

def pubSavings96 : Band := ⟨96, [(0,9395016160218583)]⟩
theorem pubSavings96_checked : pubSavings96.checked true := by decide +kernel

def pubSavings100 : Band := ⟨100, [(0,27581320255898474)]⟩
theorem pubSavings100_checked : pubSavings100.checked true := by decide +kernel

def pubSavings104 : Band := ⟨104, [(0,39427803245269343)]⟩
theorem pubSavings104_checked : pubSavings104.checked true := by decide +kernel

def pubSavings108 : Band := ⟨108, [(0,52060094811756965)]⟩
theorem pubSavings108_checked : pubSavings108.checked true := by decide +kernel

def pubSavings112 : Band := ⟨112, [(0,58098839719915229)]⟩
theorem pubSavings112_checked : pubSavings112.checked true := by decide +kernel

def pubSavings116 : Band := ⟨116, [(0,61031673849389275)]⟩
theorem pubSavings116_checked : pubSavings116.checked true := by decide +kernel

def pubSavings120 : Band := ⟨120, [(0,63037220396998670)]⟩
theorem pubSavings120_checked : pubSavings120.checked true := by decide +kernel

def pubSavings124 : Band := ⟨124, [(0,52086195587993572)]⟩
theorem pubSavings124_checked : pubSavings124.checked true := by decide +kernel

def pubSavings128 : Band := ⟨128, [(0,31174292914751380)]⟩
theorem pubSavings128_checked : pubSavings128.checked true := by decide +kernel

def pubSavings132 : Band := ⟨132, [(0,15339817740989029)]⟩
theorem pubSavings132_checked : pubSavings132.checked true := by decide +kernel

def pubSavings136 : Band := ⟨136, [(0,6817296091794023)]⟩
theorem pubSavings136_checked : pubSavings136.checked true := by decide +kernel

def pubSavings140 : Band := ⟨140, [(0,1888969432160174)]⟩
theorem pubSavings140_checked : pubSavings140.checked true := by decide +kernel

def pubBands := [pubSavings92, pubSavings96, pubSavings100, pubSavings104, pubSavings108, pubSavings112, pubSavings116, pubSavings120, pubSavings124, pubSavings128, pubSavings132, pubSavings136, pubSavings140]
theorem pub_bands_checked : pubBands.all (Band.checked true) := by
  simp only [pubBands,List.all_cons,List.all_nil,pubSavings92_checked,
    pubSavings96_checked,
    pubSavings100_checked,
    pubSavings104_checked,
    pubSavings108_checked,
    pubSavings112_checked,
    pubSavings116_checked,
    pubSavings120_checked,
    pubSavings124_checked,
    pubSavings128_checked,
    pubSavings132_checked,
    pubSavings136_checked,
    pubSavings140_checked,Bool.and_true]

def v1Savings96 : Band := ⟨96, [(556,7739034478729352), (560,6191025324589745), (564,4763498650234865), (568,3464924426155480), (572,2265054349594364), (576,1168743934910598), (580,182955207987449)]⟩
theorem v1Savings96_checked : v1Savings96.checked false := by decide +kernel

def v1Savings100 : Band := ⟨100, [(556,27374369107446239), (560,21434771385072874), (564,15964301565554995), (568,10911313030736846), (572,6268904759076036), (576,2051108161987209), (580,16266842024987)]⟩
theorem v1Savings100_checked : v1Savings100.checked false := by decide +kernel

def v1Savings104 : Band := ⟨104, [(556,46600524653230771), (560,34626790944930322), (564,23607662058132685), (568,13433997612178693), (572,4261597858115952), (576,53973124533838)]⟩
theorem v1Savings104_checked : v1Savings104.checked false := by decide +kernel

def v1Savings108 : Band := ⟨108, [(556,68482684488511665), (560,48494145500902026), (564,30029109635882548), (568,13858896524399663), (572,2442867671589466)]⟩
theorem v1Savings108_checked : v1Savings108.checked false := by decide +kernel

def v1Savings112 : Band := ⟨112, [(556,92892193743181136), (560,72080204773165313), (564,44297096396124559), (568,18981186821146343), (572,5344922969646198), (576,12672339397386)]⟩
theorem v1Savings112_checked : v1Savings112.checked false := by decide +kernel

def v1Savings116 : Band := ⟨116, [(556,116298582241378908), (560,108213784474280494), (564,70794081876416316), (568,35520415955718276), (572,11057758612176529), (576,2229109682923441)]⟩
theorem v1Savings116_checked : v1Savings116.checked false := by decide +kernel

def v1Savings120 : Band := ⟨120, [(556,138320672371225574), (560,138320672371225574), (564,105317985133746291), (568,60846501453972933), (572,20870345289497992), (576,4709366707911501), (580,100495012320484)]⟩
theorem v1Savings120_checked : v1Savings120.checked false := by decide +kernel

def v1Savings124 : Band := ⟨124, [(556,159901810460591139), (560,159901810460591139), (564,148241368551050901), (568,94819028982707214), (572,43820154453295574), (576,8860728186083045), (580,286946642823522)]⟩
theorem v1Savings124_checked : v1Savings124.checked false := by decide +kernel

def v1Savings128 : Band := ⟨128, [(556,183887073411971403), (560,183887073411971403), (564,183887073411971403), (568,139758659449181963), (572,80125299447147076), (576,27180555508655448), (580,774553593022133)]⟩
theorem v1Savings128_checked : v1Savings128.checked false := by decide +kernel

def v1Savings132 : Band := ⟨132, [(556,203883744600384750), (560,203883744600384750), (564,203883744600384750), (568,188921750856642697), (572,120758747541070850), (576,55611652507287823), (580,11940835905317896)]⟩
theorem v1Savings132_checked : v1Savings132.checked false := by decide +kernel

def v1Savings136 : Band := ⟨136, [(556,208658027466505264), (560,208658027466505264), (564,208658027466505264), (568,208658027466505264), (572,154170833556545687), (576,80499234064238954), (580,22185896847511136)]⟩
theorem v1Savings136_checked : v1Savings136.checked false := by decide +kernel

def v1Savings140 : Band := ⟨140, [(556,186022513454608454), (560,186022513454608454), (564,186022513454608454), (568,186022513454608454), (572,167982457605938442), (576,85975900451235991), (580,21323027771397284)]⟩
theorem v1Savings140_checked : v1Savings140.checked false := by decide +kernel

def v1Savings144 : Band := ⟨144, [(556,148977156976580712), (560,148977156976580712), (564,148977156976580712), (568,148977156976580712), (572,148977156976580712), (576,84723975676906367), (580,20396212655931442)]⟩
theorem v1Savings144_checked : v1Savings144.checked false := by decide +kernel

def v1Savings148 : Band := ⟨148, [(556,98135147226572734), (560,98135147226572734), (564,98135147226572734), (568,98135147226572734), (572,98135147226572734), (576,77567920372726725), (580,14792796734937342)]⟩
theorem v1Savings148_checked : v1Savings148.checked false := by decide +kernel

def v1Savings152 : Band := ⟨152, [(556,41500786310862789), (560,41500786310862789), (564,41500786310862789), (568,41500786310862789), (572,41500786310862789), (576,41500786310862789), (580,5333248179727467)]⟩
theorem v1Savings152_checked : v1Savings152.checked false := by decide +kernel

def v1Savings156 : Band := ⟨156, [(556,11799008312770847), (560,11799008312770847), (564,11799008312770847), (568,11799008312770847), (572,11799008312770847), (576,11799008312770847), (580,3699060611553144)]⟩
theorem v1Savings156_checked : v1Savings156.checked false := by decide +kernel

def v1Savings160 : Band := ⟨160, [(556,114218207935916), (560,114218207935916), (564,114218207935916), (568,114218207935916), (572,114218207935916), (576,114218207935916), (580,114218207935916)]⟩
theorem v1Savings160_checked : v1Savings160.checked false := by decide +kernel

def v1Bands := [v1Savings96, v1Savings100, v1Savings104, v1Savings108, v1Savings112, v1Savings116, v1Savings120, v1Savings124, v1Savings128, v1Savings132, v1Savings136, v1Savings140, v1Savings144, v1Savings148, v1Savings152, v1Savings156, v1Savings160]
theorem v1_bands_checked : v1Bands.all (Band.checked false) := by
  simp only [v1Bands,List.all_cons,List.all_nil,v1Savings96_checked,
    v1Savings100_checked,
    v1Savings104_checked,
    v1Savings108_checked,
    v1Savings112_checked,
    v1Savings116_checked,
    v1Savings120_checked,
    v1Savings124_checked,
    v1Savings128_checked,
    v1Savings132_checked,
    v1Savings136_checked,
    v1Savings140_checked,
    v1Savings144_checked,
    v1Savings148_checked,
    v1Savings152_checked,
    v1Savings156_checked,
    v1Savings160_checked,Bool.and_true]


def bandTotal (bands : List Band) (cap : Nat) :=
  (bands.map fun b => ((b.amounts.find? fun (i,_) => i == cap).map Prod.snd).getD 0).sum

def creditVerified (p : Bool) (c : Credit) : Bool :=
  let cap := if p && c.cap == 27/49 then 0 else (1000*c.cap).floor.toNat
  let bands := if p then pubBands else v1Bands
  decide ((capTicks p cap : Rat)/unit = c.cap ∧
    (c.seed = 0 ∨ c.seed ≤ seedSum p cap) ∧
    c.doubleUpper*scale ≤ (bandTotal bands cap : Nat) ∧
    (c.swapped = 0 ∨ c.swapped*scale ≤ (highSum p cap : Nat)) ∧
    (c.beyond = 0 ∨ (p = false ∧ cap ≤ 590 ∧ c.beyond ≤ pastCredit)))

theorem published_credits_checked : publishedCredits.all (creditVerified true) := by decide +kernel
theorem preprint_credits_checked : preprintCredits.all (creditVerified false) := by decide +kernel

def disjointBands (c : Nat) (bs : List Band) : Bool :=
  decide ((bs.map Band.q).Nodup) &&
    bs.all (fun b => decide (c ≤ b.q ∧ b.q+4 ≤ 164 ∧ b.q % 4 = 0))

theorem band_domains_checked : disjointBands 92 pubBands ∧ disjointBands 96 v1Bands := by
  decide +kernel

end Sub38PubSub370RoughChowla1Plus1.Cells
