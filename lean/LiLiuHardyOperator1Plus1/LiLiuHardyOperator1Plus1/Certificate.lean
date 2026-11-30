import LiLiuHardyOperator1Plus1.Spectral
import LiLiuHardyOperator1Plus1.Arithmetic

namespace LiLiu.Certificate

/-- Positive fixed-point intervals, in units of 10^-15. -/
def S : Nat := 10^15
structure Box where
  lo : Nat
  hi : Nat
  deriving Repr, DecidableEq

private def ceilDiv (a b : Nat) := (a+b-1)/b
private def zero : Box := ⟨0,0⟩
private def add (a b : Box) : Box := ⟨a.lo+b.lo,a.hi+b.hi⟩
private def gap (a b : Box) : Box := ⟨a.lo-b.hi,a.hi-b.lo⟩
private def mul (a b : Box) : Box := ⟨a.lo*b.lo/S, ceilDiv (a.hi*b.hi) S⟩
private def scale (a : Box) (p q : Nat) : Box := ⟨a.lo*p/q,ceilDiv (a.hi*p) q⟩
private def floorBox (n : Nat) : Box := ⟨n,n+1⟩
private def sqrtNat (a : Nat) : Box := floorBox (a*S^2).sqrt

/-- Six rational atanh terms, with six rounding ticks and a geometric tail.
The argument a/b ranges from zero to one third. -/
private def smallLog (a b : Nat) : Box :=
  let l := ((List.range 6).map fun k =>
    2*S*a^(2*k+1)/((2*k+1)*b^(2*k+1))).sum
  ⟨l,l+6+S/10^6+1⟩

def logBox (p : Nat) : Box :=
  if p<2 then zero else
    let e := p.log2
    add (scale (smallLog 1 3) e 1) (smallLog (p-2^e) (p+2^e))

private def smallDivisor (n d : Nat) := decide (2≤d) && n%d==0
private def firstDivisor (n : Nat) := (List.range (n.sqrt+1)).find? (smallDivisor n)

/-- First divisor trial, followed by an exact pure-power test. -/
def mangoldtBase (n : Nat) : Nat :=
  if n<2 ∨ Nat.gcd n 33646 ≠ 1 then 0 else
    match firstDivisor n with
    | none => n
    | some p => if (List.range (n.log2+1)).any (fun e => p^e==n) then p else 0

private theorem first_divisor_prime {n d : Nat} (found : firstDivisor n=some d) :
    Nat.Prime d ∧ d ∣ n := by
  obtain ⟨tested,_,first⟩ := List.find?_range_eq_some.mp found
  have test : 2≤d ∧ n%d=0 := by simpa [smallDivisor] using tested
  have dd := Nat.dvd_of_mod_eq_zero test.2
  refine ⟨⟨test.1,?_⟩,dd⟩
  intro a ad
  by_cases unit : a=1
  · exact .inl unit
  right
  have ap : 0<a := by
    apply Classical.byContradiction
    intro h
    have z : a=0 := by omega
    simp [z] at ad
    omega
  have le := Nat.le_of_dvd (show 0<d by omega) ad
  apply Classical.byContradiction
  intro h
  have early := first a (by omega)
  have a2 : 2≤a := by omega
  have rem := Nat.mod_eq_zero_of_dvd (Nat.dvd_trans ad dd)
  simp [smallDivisor,a2,rem] at early

private theorem no_divisor_prime {n : Nat} (hn : 2≤n) (found : firstDivisor n=none) :
    Nat.Prime n := by
  apply prime_of_trial
  simp only [trialPrime,hn,decide_true,Bool.true_and,List.all_eq_true]
  intro d hd
  have tested := List.find?_range_eq_none.mp found d (List.mem_range.mp hd)
  by_cases h : d<2
  · simp [h]
  · have hd2 : 2≤d := by omega
    simpa [smallDivisor,hd2,h] using tested

private theorem prime_divisor_of_power {p q e : Nat} (pp : Nat.Prime p) (pq : Nat.Prime q)
    (d : p ∣ q^e) : p=q := by
  by_cases hd : p ∣ q
  · rcases pq.2 p hd with h | h
    · have := pp.1; omega
    · exact h
  · have cp : Nat.Coprime p q := by
      rcases pp.2 (Nat.gcd p q) (Nat.gcd_dvd_left p q) with h | h
      · exact h
      · have dv := Nat.gcd_dvd_right p q
        exact (hd (h ▸ dv)).elim
    have one := (cp.pow_right e).eq_one_of_dvd d
    have := pp.1; omega

/-- Exact support and base of the arithmetic weights used by the small certificate. -/
theorem mangoldtBase_spec {n p : Nat} (hp : 0<p) :
    mangoldtBase n=p ↔ Nat.Coprime n 33646 ∧ Nat.Prime p ∧ ∃ e, 1≤e ∧ n=p^e := by
  constructor
  · intro h
    by_cases bad : n<2 ∨ Nat.gcd n 33646 ≠ 1
    · simp [mangoldtBase,bad] at h; omega
    have hn : 2≤n := by omega
    have cp : Nat.Coprime n 33646 := by change Nat.gcd n 33646=1; omega
    refine ⟨cp,?_⟩
    cases fd : firstDivisor n with
    | none =>
      have np : n=p := by simpa [mangoldtBase,bad,fd] using h
      rw [← np]
      exact ⟨no_divisor_prime hn fd,1,by decide,by simp⟩
    | some d =>
      by_cases good : (List.range (n.log2+1)).any (fun e => d^e==n)=true
      · have dp : d=p := by simpa [mangoldtBase,bad,fd,good] using h
        rw [← dp]
        obtain ⟨e,_,v⟩ := List.any_eq_true.mp good
        have val : d^e=n := by simpa using v
        cases e with
        | zero => simp at val; omega
        | succ e => exact ⟨(first_divisor_prime fd).1,e+1,by omega,val.symm⟩
      · simp [mangoldtBase,bad,fd,good] at h; omega
  · rintro ⟨cp,pp,e,ep,val⟩
    have pn : p≤n := by
      have t := Nat.pow_le_pow_right (n:=p) hp ep
      simpa [←val] using t
    have p2 := pp.1
    have hn : 2≤n := by omega
    have bad : ¬(n<2 ∨ Nat.gcd n 33646 ≠ 1) := by
      change Nat.gcd n 33646=1 at cp
      omega
    cases fd : firstDivisor n with
    | none =>
      have pd : p ∣ n := by
        rw [val]; cases e with
        | zero => omega
        | succ e => exact ⟨p^e, by simp [Nat.pow_succ,Nat.mul_comm]⟩
      have np := no_divisor_prime hn fd
      rcases np.2 p pd with h | h
      · omega
      · simpa [mangoldtBase,bad,fd] using h.symm
    | some d =>
      obtain ⟨prim,dv⟩ := first_divisor_prime fd
      have dp := prime_divisor_of_power prim pp (val ▸ dv)
      subst d
      have limit : e≤n.log2 := (Nat.le_log2 (by omega)).mpr (val ▸ Nat.pow_le_pow_left p2 e)
      have good : (List.range (n.log2+1)).any (fun j => p^j==n)=true :=
        List.any_eq_true.mpr ⟨e,List.mem_range.mpr (by omega),by simp [val]⟩
      simp [mangoldtBase,bad,fd,good]

/-- Integer lower endpoints for x^(-j/1024) at j=196,197,256.
Each adjacent upper endpoint is proved by integer powering below. -/
structure Powers where
  x : Nat
  light : Nat
  heavy : Nat
  quarter : Nat
  deriving Repr

def table : List Powers := [
  ⟨1,1000000000000000,1000000000000000,1000000000000000⟩
  ,⟨2,875751676515939,875159079441933,840896415253714⟩
  ,⟨3,810356294418174,809487358884706,759835685651592⟩
  ,⟨4,766940998920478,765903414329652,707106781186547⟩
  ,⟨5,734873814524767,733719708271361,668740304976422⟩
  ,⟨6,709670883411960,708430211821421,638943104246272⟩
  ,⟨7,689037650400757,687729513491141,614788152951264⟩
  ,⟨8,671649865593417,670287327026171,594603557501360⟩
  ,⟨9,656677323903155,655269784194137,577350269189625⟩
  ,⟨10,643566975097728,642121464459168,562341325190349⟩
  ,⟨11,631932849002271,630454786521603,549100486776112⟩
  ,⟨12,621495465922571,619989132026489,537284965911770⟩
  ,⟨13,612046304764784,610515149209962,526640387847926⟩
  ,⟨14,603425877521067,601872727931955,516973153957170⟩
  ,⟨15,595509621203239,593936828810241,508132748154614⟩
  ,⟨16,588198495825140,586608040081818,500000000000000⟩
  ,⟨17,581412528852432,579806094282297,492479060505452⟩
  ,⟨18,575086267338188,573465301121455,485491771707323⟩
  ,⟨19,569165501497876,567531257387381,478973625443574⟩
  ,⟨20,563604857392127,561958429725992,472870804501587⟩
  ,⟨21,558365997093363,556708347503008,467137977728200⟩
  ,⟨22,553416251959232,551748230602007,461736630944102⟩
  ,⟨23,548727570206169,547049932833974,456633785496731⟩
  ,⟨24,544275696228747,542589118048305,451801001804922⟩
  ,⟨25,540039523274182,538344610305812,447213595499957⟩
  ,⟨26,536000577503145,534297875967944,442850014269147⟩
  ,⟨27,532142602826604,530432606964264,438691337650830⟩
  ,⟨28,528451223892176,526734382518135,434720871944991⟩
  ,⟨29,524913670288087,523190392329515,430923819458906⟩
  ,⟨30,521518549150109,519789208348232,427287006396234⟩
  ,⟨31,518255656370865,516520595297814,423798657415021⟩
  ,⟨32,515115818843020,513375352351241,420448207626857⟩
  ,⟨33,512090761838600,510345180037594,417226144861150⟩
  ,⟨34,509172996889889,507422567726918,414123876566552⟩
  ,⟨35,506355726501188,504600698008325,411133616900519⟩
  ,⟨36,503632762762712,501873365021344,408248290463863⟩
  ,⟨37,500998457513661,499234904378559,405461449838769⟩
  ,⟨38,498447642151800,496680132769664,402767204636577⟩
  ,⟨39,495975575541527,494204295693074,400160160192249⟩
  ,⟨40,493577898753682,491803022043633,397635364383525⟩
  ,⟨41,491250595594830,489472284510260,395188261324404⟩
  ,⟨42,488989958064007,487208364918372,392814650900513⟩
  ,⟨43,486792556020502,485007823798021,390510653289516⟩
  ,⟨44,484655210464465,482867473577367,388272677752223⟩
  ,⟨45,482574969928628,480784354897960,386097395096089⟩
  ,⟨46,480549089558570,478755715627752,383981713307934⟩
  ,⟨47,478575012524212,476778992213243,381922755930953⟩
  ,⟨48,476650353459205,474851793066365,379917842825796⟩
  ,⟨49,474772883669797,472971883726762,377964473009227⟩
  ,⟨50,472940517892234,471137173577760,376060309308639⟩
  ,⟨51,471151302409156,469345703925834,374203164608212⟩
  ,⟨52,469403404361891,467595637279886,372390989493982⟩
  ,⟨53,467695102117822,465885247689073,370621861131651⟩
  ,⟨54,466024776570954,464212912016830,368893973233440⟩
  ,⟨55,464390903269803,462577102044914,367205626989359⟩
  ,⟨56,462792045280473,460976377314986,365555222854512⟩
  ,⟨57,461226846704481,459409378627028,363941253097947⟩
  ,⟨58,459694026780927,457874822123963,362362295030432⟩
  ,⟨59,458192374511266,456371493900524,360817004838774⟩
  ,⟨60,456720743752368,454898245081890,359304111963084⟩
  ,⟨61,455278048730030,453453987324069,357822413961026⟩
  ,⟨62,453863259930654,452037688693635,356370771809628⟩
  ,⟨63,452475400333687,450648369889279,354948105601005⟩
  ,⟨64,451113541951655,449285100771890,353553390593273⟩
  ,⟨65,449776802648285,447946997173580,352185653582323⟩
  ,⟨66,448464343208478,446633217959328,350843969563868⟩
  ,⟨67,447175364636716,445342962317743,349527458658551⟩
  ,⟨68,445909105662965,444075467259951,348235283275785⟩
  ,⟨69,444664840437360,442830005307829,346966645494591⟩
  ,⟨70,443441876396862,441605882354723,345720784641941⟩
  ,⟨71,442239552288810,440402435683525,344496975051139⟩
  ,⟨72,441057236337799,439219032128505,343294523984519⟩
  ,⟨73,439894324543657,438055066368613,342112769706321⟩
  ,⟨74,438750239099488,436909959341221,340951079692995⟩
  ,⟨75,437624426919824,435783156766268,339808848969424⟩
  ,⟨76,436516358269856,434674127771796,338685498560657⟩
  ,⟨77,435425525487581,433582363612663,337580474049726⟩
  ,⟨78,434351441791450,432507376475000,336493244233015⟩
  ,⟨79,433293640166769,431448698359651,335423299865412⟩
  ,⟨80,432251672324751,430405880038467,334370152488211⟩
  ,⟨81,431225107728609,429378490077831,333333333333333⟩
  ,⟨82,430213532681626,428366113924339,332312392298040⟩
  ,⟨83,429216549472540,427368353047951,331306896984790⟩
  ,⟨84,428233775574013,426384824138372,330316431801380⟩
  ,⟨85,427264842890278,425415158350764,329340597116917⟩
  ,⟨86,426309397050434,424459000597212,328379008469540⟩
  ,⟨87,425367096744098,423516008880673,327431295822160⟩
  ,⟨88,424437613096441,422585853668421,326497102862805⟩
  ,⟨89,423520629079839,421668217302202,325576086346396⟩
  ,⟨90,422615838959625,420762793442583,324667915475098⟩
  ,⟨91,421722947771593,419869286545138,323772271314564⟩
  ,⟨92,420841670829126,418987411366347,322888846243622⟩
  ,⟨93,419971733257953,418116892497184,322017343435167⟩
  ,⟨94,419112869556715,417257463922594,321157476366158⟩
  ,⟨95,418264823181647,416408868605148,320308968354798⟩
  ,⟨96,417427346153813,415570858091311,319471552123136⟩
  ,⟨97,416600198687461,414743192138878,318644969383421⟩
  ,⟨98,415783148838131,413925638364230,317828970446718⟩
  ,⟨99,414975972169308,413117971908172,317023313852343⟩
  ,⟨100,414178451436440,412319975119187,316227766016837⟩
  ,⟨101,413390376287272,411531437253044,315442100901257⟩
  ,⟨102,412611542977487,410752154187759,314666099695641⟩
  ,⟨103,411841754100739,409981928152977,313899550519635⟩
  ,⟨104,411080818332215,409220567472929,313142248138273⟩
  ,⟨105,410328550184925,408467886322139,312393993692025⟩
  ,⟨106,409584769777976,407723704493146,311654594440265⟩
  ,⟨107,408849302616125,406987847175550,310923863517367⟩
  ,⟨108,408121979379979,406260144745708,310201619700699⟩
  ,⟨109,407402635726218,405540432566494,309487687189838⟩
  ,⟨110,406691112097281,404828550796544,308781895396344⟩
  ,⟨111,405987253539992,404124344208459,308084078743530⟩
  ,⟨112,405290909532614,403427662015461,307394076475632⟩
  ,⟨113,404601933819890,402738357706051,306711732475886⟩
  ,⟨114,403920184255609,402056288886220,306036895093009⟩
  ,⟨115,403245522652315,401381317128811,305369416975622⟩
  ,⟨116,402577814637760,400713307829646,304709154914199⟩
  ,⟨117,401916929517753,400052130070063,304055969690129⟩
  ,⟨118,401262740145060,399397656485522,303409725931507⟩
  ,⟨119,400615122794042,398749763139963,302770291975321⟩
  ,⟨120,399973957040743,398108329405618,302137539735676⟩
  ,⟨121,399339125648127,397473237848000,301511344577763⟩
  ,⟨122,398710514456229,396844374115806,300891585197257⟩
  ,⟨123,398088012276948,396221626835474,300278143504889⟩
  ,⟨124,397471510793259,395604887510180,299670904515916⟩
  ,⟨125,396860904462635,394994050423040,299069756244244⟩
  ,⟨126,396256090424447,394389012544309,298474589600982⟩
  ,⟨127,395656968411171,393789673442399,297885298297199⟩
  ,⟨128,395063440663206,393195935198503,297301778750680⟩
  ,⟨33774,135894226508447,134517430251988,73765684242857⟩
  ,⟨67164,119139533200528,117853339605645,62117770772595⟩
  ,⟨67420,119052810867857,117767115976424,62058719886991⟩
  ,⟨100810,110229575833803,108996336807184,56120831409136⟩
  ,⟨101066,110176078228213,108943167900789,56085259110289⟩
  ,⟨134456,104317626838643,103121523237577,52222174693501⟩
]

def powerCheck (x j lo : Nat) : Bool :=
  lo^1024*x^j ≤ S^1024 && S^1024 ≤ (lo+1)^1024*x^j

def rowCheck (a : Powers) : Bool :=
  powerCheck a.x 196 a.light && powerCheck a.x 197 a.heavy &&
  a.quarter^4*a.x ≤ S^4 && S^4 ≤ (a.quarter+1)^4*a.x

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

theorem table_valid : table.all rowCheck = true := by decide +kernel

private def atX (x j : Nat) : Box :=
  match table.find? (fun a => a.x==x) with
  | none => zero
  | some a => floorBox (if j==196 then a.light else if j==197 then a.heavy else a.quarter)

private def term (x j e : Nat) : Box := scale (atX x j) 1 (x^e)

private def momentAt (l r e j : Nat) : Box :=
  scale (gap (term l j e) (term r j e)) 1024 (j+1024*e)

/-- e=0 gives the mass. e=1 gives the transform primitive.
The integral decreases with the exponent since all endpoints are at least one. -/
def moment (l r e : Nat) : Box :=
  if r≤l then zero else
    let b := momentAt l r e 256
    add b ⟨(momentAt l r e 197).lo,(momentAt l r e 196).hi⟩

def low : List (Nat × Nat × Nat) := [(5,17,1),(17,32,2),(32,128,3)]

def high : List (Nat × Nat × Nat) := [(33774,67164,8),(67420,100810,8),(101066,134456,5)]

private def total (xs : List Box) := xs.foldl add zero

def masses := total ((low++high).map fun (l,r,c) => scale (moment l r 0) (c*c) 1)

private def weight (a : Nat) := mul (sqrtNat a) (logBox (mangoldtBase a))

private def lowWeight (a : Nat) := mul (weight a)
  (total (low.map fun (l,r,c) => scale (moment (max a l) r 1) c 1))

private def side (k : Nat) (minus : Bool) := total ((List.range 128).map fun a =>
  if mangoldtBase a == 0 then zero else
    mul (lowWeight a) (weight (if minus then k*33646-a else k*33646+a)))

private def bands (minus : Bool) :=
  let a := side 1 minus
  let b := add a (side 2 minus)
  let c := add b (side 3 minus)
  total ((high.zip [a,b,c]).map fun ((l,r,w),v) => mul (scale (moment l r 1) w 1) v)

def mixedLower := (scale (gap (bands true) (bands false)) 628 100).lo

theorem all_endpoints_present :
    ((List.range 128).map (·+1) ++ [33774,67164,67420,100810,101066,134456]).all
      (fun x => table.any (fun a => a.x==x)) = true := by decide +kernel

theorem exponent_bracket :
    10*S < (logBox 33646).lo ∧ 196*(logBox 33646).hi ≤ 2048*S ∧
    2048*S ≤ 197*(logBox 33646).lo ∧ 100*(logBox 33646).hi < 1043*S := by decide +kernel

theorem auxiliary_prime : mangoldtBase 16823=0 ∧
    ((List.range (Nat.sqrt 16823+1)).any (fun d => d≥2 && 16823%d==0))=false ∧
    33646=2*16823 := by decide +kernel

theorem mixed_lower_checked : 314*S < 100*mixedLower := by decide +kernel
theorem mass_upper_checked : 10*masses.hi < 285*S := by decide +kernel

/-- Upper Euler product through 31. The omitted factors are at most one. -/
def densityUpper : Rat :=
  2*(16822/16821:Rat)*([3,5,7,11,13,17,19,23,29,31] : List Nat).foldl
    (fun (v : Rat) (p : Nat) => v*(1 - 1/((p:Rat)-1)^2)) 1

theorem delta_upper_checked : densityUpper*(1043/100)^3/33646 < (212/1000:Rat)^2 := by
  decide +kernel

theorem mixed_margin : (212/1000:Rat)*(285/10) < 2*(314/100) := by decide +kernel

/-- The eight interval endpoints in this test are integer billionths from the
independent dyadic enclosure. No approximate eigenvalue is used here. -/
theorem dyadic_witness_margin :
    (1876784962703:Int)-2019758305403+202193855471 ≥ 59220512771 ∧
    (59220512771:Nat)*10^12 > 1093*212810202*254488037193 ∧
    (1093:Nat)^2*84 > 100*1000^2 := by decide +kernel

open Std Lean.Grind
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

theorem mixed_alternative {b c cap : R} (gap : cap < 2*b) :
    cap < c+2*b ∨ c-2*b < -cap := by grind

/-- Analytic inputs expressed explicitly in integer units. -/
theorem dyadic_rayleigh {proj diag model mass delta : R}
    (p : 1876784962703 ≤ 1000000000*proj) (d : 1000000000*diag ≤ 2019758305403)
    (k : 1000000000*model ≤ -202193855471) (w : 1000000000*mass ≤ 254488037193)
    (e : 1000000000*delta ≤ 212810202) (ep : 0 ≤ delta) :
    1093*delta*mass < 1000*(proj-diag-model) := by
  have a := OrderedRing.mul_le_mul_of_nonneg_left w ep
  have b := OrderedRing.mul_le_mul_of_nonneg_right e (show (0:R)≤254488037193 by grind)
  grind

/-- Pass from an enclosed Rayleigh form to the two off-line zeros, taking
rho as the actual absolute top eigenvalue divided by delta. -/
theorem dyadic_exceptional_zeros {spec : R→Prop} (roots : HasRoots R)
    {rho proj diag model mass delta : R} (wpos : 0<mass) (ep : 0<delta)
    (top : spec (rho^2)) (variational : proj-diag-model≤rho*delta*mass)
    (p : 1876784962703 ≤ 1000000000*proj) (d : 1000000000*diag ≤ 2019758305403)
    (k : 1000000000*model ≤ -202193855471) (w : 1000000000*mass ≤ 254488037193)
    (e : 1000000000*delta ≤ 212810202) :
    ∃ u : R, 2<5*u ∧ u<1 ∧ ProductZero spec u 0 ∧ ProductZero spec (-u) 0 := by
  have gap := dyadic_rayleigh p d k w e (Std.le_of_lt ep)
  have pos := OrderedRing.mul_pos ep wpos
  have big : (1093:R)<1000*rho := by
    apply Classical.byContradiction
    intro hn
    have := OrderedRing.mul_le_mul_of_nonneg_right (show 1000*rho≤1093 by grind) (Std.le_of_lt pos)
    grind
  have stronger := OrderedRing.mul_pos (a:=1000*rho-1093) (b:=1000*rho+1093) (by grind) (by grind)
  obtain ⟨u,hp,hu,z,z'⟩ := exceptional_pair roots (show (1:R)<rho^2 by grind)
  have eq := z.1
  have far : 2<5*u := by
    apply Classical.byContradiction
    intro hn
    have t := OrderedRing.mul_nonneg (a:=2-5*u) (b:=2+5*u) (by grind) (by grind)
    have uu : 25*u^2≤4 := by grind
    have := OrderedRing.mul_le_mul_of_nonneg_left uu (OrderedRing.sq_nonneg (a:=rho))
    grind
  exact ⟨u,far,hu,⟨_,top,z⟩,⟨_,top,z'⟩⟩

attribute [local instance] Semiring.natCast

/-- A real number enclosed in a nonnegative rational fixed-point box. -/
def Holds (b : Box) (x : R) := (b.lo:R)≤(1000000000000000:R)*x ∧
    (1000000000000000:R)*x≤(b.hi:R)

private theorem ceil_sound (a b : Nat) (hb : 0<b) : a≤ceilDiv a b*b := by
  have eq := Nat.mod_add_div (a+b-1) b
  have rem := Nat.mod_lt (a+b-1) hb
  rw [Nat.mul_comm b] at eq
  unfold ceilDiv
  omega

private theorem add_sound {a b : Box} {x y : R} (ax : Holds a x) (byy : Holds b y) :
    Holds (add a b) (x+y) := by
  simp only [Holds,add,Semiring.natCast_add] at *
  grind

private theorem mul_sound {a b : Box} {x y : R} (ax : Holds a x) (byy : Holds b y) :
    Holds (mul a b) (x*y) := by
  obtain ⟨ax,ax'⟩ := ax
  obtain ⟨byy,by'⟩ := byy
  have h1 := OrderedRing.natCast_le_natCast_of_le (R:=R) _ _ (Nat.div_mul_le_self (a.lo*b.lo) S)
  have h2 := OrderedRing.natCast_le_natCast_of_le (R:=R) _ _ (ceil_sound (a.hi*b.hi) S (by decide))
  simp only [Semiring.natCast_mul] at h1 h2
  have scal : (S:R)=1000000000000000 := by
    change ((1000000000000000:Nat):R)=1000000000000000
    exact (Semiring.ofNat_eq_natCast (α:=R) 1000000000000000).symm
  rw [scal] at h1 h2
  have p := OrderedRing.natCast_nonneg (R:=R) (a:=a.lo)
  have q := OrderedRing.natCast_nonneg (R:=R) (a:=b.lo)
  have a1 := OrderedRing.mul_le_mul_of_nonneg_right ax q
  have a2 := OrderedRing.mul_le_mul_of_nonneg_left byy (show 0≤1000000000000000*x by grind)
  have b1 := OrderedRing.mul_le_mul_of_nonneg_right ax' (show 0≤1000000000000000*y by grind)
  have b2 := OrderedRing.mul_le_mul_of_nonneg_left by' (OrderedRing.natCast_nonneg (R:=R) (a:=a.hi))
  change (↑(a.lo*b.lo/S):R) ≤ _ ∧ _ ≤ (↑(ceilDiv (a.hi*b.hi) S):R)
  grind

private theorem scale_int_sound {a : Box} {x : R} (ax : Holds a x) (n : Nat) :
    Holds (scale a n 1) ((n:R)*x) := by
  obtain ⟨ax,ax'⟩ := ax
  have h1 := OrderedRing.mul_le_mul_of_nonneg_left ax (OrderedRing.natCast_nonneg (R:=R) (a:=n))
  have h2 := OrderedRing.mul_le_mul_of_nonneg_left ax' (OrderedRing.natCast_nonneg (R:=R) (a:=n))
  simp [Holds,scale,ceilDiv,Semiring.natCast_mul]
  grind

/-- The leaves have explicit analytic meanings: Lambda(a)*sqrt(a) on units
and the two elementary endpoint integrals. All sums and products above
these leaves are checked by proof-producing interval arithmetic. -/
inductive Leaf
  | ar (n : Nat)
  | integral (l r e : Nat)

private def leafBox : Leaf → Box
  | .ar n => weight n
  | .integral l r e => moment l r e

inductive Expr
  | atom (leaf : Leaf)
  | zero
  | add (a b : Expr)
  | mul (a b : Expr)
  | times (n : Nat) (a : Expr)

def evalBox : Expr→Box
  | .atom a => leafBox a
  | .zero => zero
  | .add a b => add (evalBox a) (evalBox b)
  | .mul a b => mul (evalBox a) (evalBox b)
  | .times n a => scale (evalBox a) n 1

def evalForm (v : Leaf→R) : Expr→R
  | .atom a => v a
  | .zero => 0
  | .add a b => evalForm v a+evalForm v b
  | .mul a b => evalForm v a*evalForm v b
  | .times n a => (n:R)*evalForm v a

def EnclosedLeaves (v : Leaf→R) : Expr→Prop
  | .atom l => Holds (leafBox l) (v l)
  | .zero => True
  | .add a b | .mul a b => EnclosedLeaves v a ∧ EnclosedLeaves v b
  | .times _ a => EnclosedLeaves v a

theorem interval_sound (v : Leaf→R) (e : Expr) (cert : EnclosedLeaves v e) :
    Holds (evalBox e) (evalForm v e) := by
  induction e with
  | atom a => exact cert
  | zero => simp [evalForm,evalBox,Holds,zero,Semiring.natCast_zero]; grind
  | add _ _ ih jh => exact add_sound (ih cert.1) (jh cert.2)
  | mul _ _ ih jh => exact mul_sound (ih cert.1) (jh cert.2)
  | times n _ ih => exact scale_int_sound (ih cert) n

private def sumExpr (xs : List Expr) := xs.foldl Expr.add .zero

private def lowExpr (a : Nat) : Expr := .mul (.atom (.ar a))
  (sumExpr (low.map fun (l,r,c) => .times c (.atom (.integral (max a l) r 1))))

private def sideExpr (k : Nat) (minus : Bool) := sumExpr ((List.range 128).map fun a =>
  if mangoldtBase a == 0 then .zero else
    .mul (lowExpr a) (.atom (.ar (if minus then k*33646-a else k*33646+a))))

def mixedExpr (minus : Bool) :=
  let a := sideExpr 1 minus
  let b := Expr.add a (sideExpr 2 minus)
  let c := Expr.add b (sideExpr 3 minus)
  sumExpr ((high.zip [a,b,c]).map fun ((l,r,w),v) =>
    .mul (.times w (.atom (.integral l r 1))) v)

def massExpr := sumExpr ((low++high).map fun (l,r,c) => .times (c*c) (.atom (.integral l r 0)))

/-- Verify the endpoints on the actual expression tree, including the sign
orientation, both step supports, and every prime and proper power tested. -/
theorem expression_endpoints :
    628*((evalBox (mixedExpr true)).lo) >
      314*S+628*((evalBox (mixedExpr false)).hi) ∧
    10*(evalBox massExpr).hi < 285*S := by decide +kernel

theorem small_step_margin (v : Leaf→R) (cert : ∀ s, EnclosedLeaves v (mixedExpr s))
    (mcert : EnclosedLeaves v massExpr)
    {delta mixed : R} (ds : 1000*delta≤212) (dp : 0≤delta)
    (model_sign : 100*mixed ≥
       628*(evalForm v (mixedExpr true)-evalForm v (mixedExpr false))) :
    delta*evalForm v massExpr < 2*mixed := by
  have a := (interval_sound v (mixedExpr true) (cert true)).1
  have b := (interval_sound v (mixedExpr false) (cert false)).2
  have c := (interval_sound v massExpr mcert).2
  have lower := OrderedRing.natCast_lt_natCast_of_lt (R:=R) _ _ expression_endpoints.1
  have upper := OrderedRing.natCast_lt_natCast_of_lt (R:=R) _ _ expression_endpoints.2
  simp only [Semiring.natCast_add,Semiring.natCast_mul] at lower upper
  have sc : (S:R)=1000000000000000 := by
    change ((1000000000000000:Nat):R)=1000000000000000
    exact (Semiring.ofNat_eq_natCast (α:=R) 1000000000000000).symm
  rw [sc] at lower upper
  have lm : (evalForm v massExpr)*10 ≤ 285 := by grind
  have h1 := OrderedRing.mul_le_mul_of_nonneg_left lm dp
  have h2 := OrderedRing.mul_le_mul_of_nonneg_right ds (show (0:R)≤285 by grind)
  grind

/-- The two orthogonally supported vectors f+g and f-g have the same mass.
Their variational bounds control their mixed form, without a high-high estimate. -/
theorem small_step_exceptional {spec : R→Prop} (roots : HasRoots R)
    (v : Leaf→R) (cert : ∀ s, EnclosedLeaves v (mixedExpr s))
    (mcert : EnclosedLeaves v massExpr) {rho delta mixed average : R}
    (dp : 0<delta) (ds : 1000*delta≤212) (mp : 0<evalForm v massExpr)
    (model_sign : 100*mixed ≥
      628*(evalForm v (mixedExpr true)-evalForm v (mixedExpr false)))
    (upper : average+2*mixed ≤ rho*(delta*evalForm v massExpr))
    (lower : -(rho*(delta*evalForm v massExpr)) ≤ average-2*mixed)
    (top : spec (rho^2)) :
    ∃ u : R, 0<u ∧ u<1 ∧ ProductZero spec u 0 ∧ ProductZero spec (-u) 0 := by
  have gap := small_step_margin v cert mcert ds (Std.le_of_lt dp) model_sign
  have mass_pos := OrderedRing.mul_pos dp mp
  have large : 1<rho := by
    apply Classical.byContradiction
    intro h
    have := OrderedRing.mul_le_mul_of_nonneg_right (show rho≤1 by grind) (Std.le_of_lt mass_pos)
    grind
  have := OrderedRing.mul_pos (a:=rho-1) (b:=rho+1) (by grind) (by grind)
  obtain ⟨u,hp,hu,z,z'⟩ := exceptional_pair roots (show (1:R)<rho^2 by grind)
  exact ⟨u,hp,hu,⟨_,top,z⟩,⟨_,top,z'⟩⟩

end LiLiu.Certificate
