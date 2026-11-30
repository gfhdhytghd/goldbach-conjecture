import Std

namespace AO2Sieve.Levels
theorem affine {l h t a b : Rat} (lt : l≤t) (th : t≤h) (left : a*l≤b) (right : a*h≤b) :
    a*t≤b := by
  by_cases pos : 0≤a
  · exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_left th pos) right
  · have h' := Rat.mul_le_mul_of_nonneg_left lt (show 0≤ -a by grind)
    grind
end AO2Sieve.Levels

namespace AO2Sieve.Buchstab
set_option maxHeartbeats 2000000

/-- A predicate on rational strict lower tests for a real value. -/
abbrev Cut := Rat → Prop
def Within (f : Cut) (l h : Rat) := (∀ x, x<l → f x) ∧ (∀ x, f x → x≤h)
def point (a : Rat) : Cut := (· < a)
def plus (f g : Cut) : Cut := fun q => ∃ v, f v ∧ g (q-v)
def over (f : Cut) (m : Rat) : Cut := fun q => f (m*q)
def times (m : Rat) (f : Cut) : Cut := fun q => f (q/m)

theorem weaken {f : Cut} {a b c d : Rat} (h : Within f b c) (l : a≤b) (u : c≤d) :
    Within f a d := ⟨fun x hx => h.1 x (by grind),fun x hx => Rat.le_trans (h.2 x hx) u⟩
theorem known (v : Rat) : Within (point v) v v := ⟨fun _ h => h,fun _ h => Rat.le_of_lt h⟩
theorem added {f g : Cut} {a b c d : Rat} (hf : Within f a b) (hg : Within g c d) :
    Within (plus f g) (a+c) (b+d) := by
  constructor
  · intro q h
    exact ⟨(a+q-c)/2,hf.1 _ (by grind),hg.1 _ (by grind)⟩
  · rintro q ⟨v,h,k⟩
    have := hf.2 v h
    have := hg.2 (q-v) k
    grind

theorem divide_bounds {f : Cut} {a b l h m : Rat} (H : Within f a b) (p : 0<m)
    (lo : m*l≤a) (hi : b≤m*h) : Within (over f m) l h := by
  constructor
  · intro x hx
    exact H.1 _ (Std.lt_of_lt_of_le (Rat.mul_lt_mul_of_pos_left hx p) lo)
  · intro x hx
    exact Rat.le_of_mul_le_mul_left (Rat.le_trans (H.2 _ hx) hi) p

theorem multiply_bounds {f : Cut} {a b m : Rat} (H : Within f a b) (p : 0<m) :
    Within (times m f) (m*a) (m*b) := by
  have hm := Rat.mul_inv_cancel m (Rat.ne_of_gt p)
  have hp := Rat.inv_pos.mpr p
  constructor
  · intro q h
    have := Rat.mul_lt_mul_of_pos_right h hp
    apply H.1
    rw [Rat.div_def]
    grind
  · intro q h
    have h' := H.2 (q/m) h
    have h'' := Rat.mul_le_mul_of_nonneg_right h' (Rat.le_of_lt p)
    rw [Rat.div_def] at h''
    grind

/-- Lower step integrals. The partition can have arbitrary rational breakpoints. -/
inductive LowerSum (f : Rat → Cut) : Rat → Rat → Rat → Prop where
  | nil (a : Rat) : LowerSum f a a 0
  | cons {a b c v w : Rat} (ab : a<b) (below : ∀ t, a≤t → t≤b → f t v)
    (rest : LowerSum f b c w) : LowerSum f a c ((b-a)*v+w)

def integral (f : Rat → Cut) (t : Rat) : Cut := fun q => ∃ v, LowerSum f 0 t v ∧ q<v

private theorem ordered {f : Rat → Cut} {a b v : Rat} (h : LowerSum f a b v) : a≤b := by
  induction h with
  | nil => exact Rat.le_refl
  | cons ab _ _ ih => exact Rat.le_trans (Rat.le_of_lt ab) ih

private theorem upper_sum {f : Rat → Cut} {a b v u : Rat} (h : LowerSum f a b v)
    (bound : ∀ t, a≤t → t≤b → ∀ q, f t q → q≤u) : v≤(b-a)*u := by
  induction h with
  | nil => grind
  | @cons a x b v w ax below rest ih =>
    have xb := ordered rest
    have hv := bound a (Rat.le_refl) (by grind) v (below a (Rat.le_refl) (by grind))
    have hw := ih (fun t l r => bound t (by grind) r)
    have := Rat.mul_le_mul_of_nonneg_left hv (show 0≤x-a by grind)
    grind

theorem integral_bounds {f : Rat → Cut} {t l u : Rat} (nn : 0≤t)
    (H : ∀ x, 0≤x → x≤t → Within (f x) l u) : Within (integral f t) (t*l) (t*u) := by
  constructor
  · intro q hq
    by_cases ht : t=0
    · subst t; exact ⟨0,.nil _,by grind⟩
    have tp : 0<t := by grind
    have ip := Rat.inv_pos.mpr tp
    have inv := Rat.mul_inv_cancel t ht
    let v := (q*t⁻¹+l)/2
    have less := Rat.mul_lt_mul_of_pos_right hq ip
    have vl : v<l := by dsimp [v]; grind
    have hv := Rat.mul_lt_mul_of_pos_left (show q*t⁻¹<v by dsimp [v]; grind) tp
    exact ⟨(t-0)*v+0,.cons tp (fun x a b => (H x a b).1 v vl) (.nil _),by grind⟩
  · rintro q ⟨w,ws,hw⟩
    have := upper_sum ws (fun x a b => (H x a b).2)
    grind

def part (t : Rat) : Nat → Rat
  | 0 => 0
  | n+1 => part t n + 2*t^(2*n+1)/((2*n+1:Nat):Rat)
def rem10 (t : Rat) (n : Nat) := 2*t^(2*n+1)/(21*(1-t*t))
def logCut (t : Rat) : Cut := fun q => ∃ n, q<part t n

private theorem tail_algebra (A p t k : Rat) (pn : 0≤p) (kl : 21≤k)
    (dp : 0<21*(1-t*t)) :
    A+2*p/k+2*(p*t*t)/(21*(1-t*t)) ≤ A+2*p/(21*(1-t*t)) := by
  have kp : 0<k := by grind
  have inv := Rat.mul_inv_cancel k (Rat.ne_of_gt kp)
  have kd := Rat.mul_le_mul_of_nonneg_right kl (Rat.le_of_lt (Rat.inv_pos.mpr kp))
  have bound := Rat.mul_le_mul_of_nonneg_left kd pn
  have dk := Rat.mul_inv_cancel _ (Rat.ne_of_gt dp)
  have eq : 2*p/(21*(1-t*t)) = 2*p/21 + 2*(p*t*t)/(21*(1-t*t)) := by
    rw [Rat.div_def,Rat.div_def,Rat.div_def]
    calc
      _ = (2*p/21)*(21*t*t*(21*(1-t*t))⁻¹+1) := by grind
      _ = _ := by grind
  rw [eq]
  have main : 2*p/k≤2*p/21 := by
    apply Rat.le_of_mul_le_mul_right (c:=21) _ (by decide)
    rw [Rat.div_mul_cancel (by decide : (21:Rat)≠0), Rat.div_def]
    rw [inv] at bound
    grind
  grind

private theorem tail_step {t : Rat} (ht : 0≤t) (cap : t≤1/3) (n : Nat) (hn : 10≤n) :
    part t (n+1)+rem10 t (n+1) ≤ part t n+rem10 t n := by
  have pn : 0≤t^(2*n+1) := Rat.pow_nonneg ht
  have tt := Rat.mul_le_mul_of_nonneg_right cap ht
  have d : 0<21*(1-t*t) := by grind
  have k := Rat.natCast_le_natCast.mpr (show (21:Nat)≤2*n+1 by omega)
  have pow : t^(2*(n+1)+1)=t^(2*n+1)*t*t := by
    rw [show 2*(n+1)+1=(2*n+1)+1+1 by omega]
    simp only [Rat.pow_succ]
  simpa only [part,rem10,pow] using tail_algebra (part t n) (t^(2*n+1)) t ((2*n+1:Nat):Rat) pn k d

theorem log_enclosure {t : Rat} (ht : 0≤t) (cap : t≤1/3) :
    Within (logCut t) (part t 10) (part t 10+rem10 t 10) := by
  have mono (j : Nat) : part t j ≤ part t (j+1) := by
    have hv := (show 0≤t^(2*j+1) from Rat.pow_nonneg ht)
    have kp := Rat.natCast_pos.mpr (show 0<2*j+1 by omega)
    have nn := Rat.mul_nonneg (show 0 ≤ 2*t^(2*j+1) by grind) (Rat.le_of_lt (Rat.inv_pos.mpr kp))
    simp only [part,Rat.div_def]; grind
  have pos : 0<21*(1-t*t) := by have := Rat.mul_le_mul_of_nonneg_right cap ht; grind
  have tail (n : Nat) : 0≤rem10 t n := by
    apply Rat.mul_nonneg _ (Rat.le_of_lt (Rat.inv_pos.mpr pos))
    have := (show 0≤t^(2*n+1) from Rat.pow_nonneg ht)
    grind
  constructor
  · exact fun q h => ⟨10,h⟩
  · rintro q ⟨n,h⟩
    by_cases big : 10≤n
    · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le big
      have bound (i : Nat) : part t (10+i)+rem10 t (10+i) ≤ part t 10+rem10 t 10 := by
        induction i with
        | zero => exact Rat.le_refl
        | succ i ih => exact Rat.le_trans (tail_step ht cap (10+i) (by omega)) ih
      have := bound k
      have := tail (10+k)
      grind
    · have reach (j k : Nat) : part t j ≤ part t (j+k) := by
        induction k with
        | zero => exact Rat.le_refl
        | succ k ih => exact Rat.le_trans ih (mono _)
      have h' := reach n (10-n)
      rw [show n+(10-n)=10 by omega] at h'
      have := tail 10
      grind

def N : Nat := 64
def Q : Nat := 1000000
def shift (j : Nat) : Rat := ((j:Rat)-2*N)/(j:Rat)
def anchor (j : Nat) := times ((N*Q:Nat):Rat) (plus (point 1) (logCut (shift j)))

/-- NQ times u omega(u) at u=(j+t)/N. The integrals are actual suprema
of rational lower sums. No analytic estimate is a field of this definition. -/
def mass (j : Nat) (t : Rat) : Cut :=
  if j<2*N then point ((N*Q:Nat):Rat)
  else
    let a := if j≤3*N then anchor j else mass (j-1) 1
    plus a (integral (fun v => over (mass (j-N) v) (((j-N:Nat):Rat)+v)) t)
termination_by j
decreasing_by all_goals unfold N at *; omega

def value (j : Nat) (t : Rat) := over (mass j t) ((j:Rat)+t)

end AO2Sieve.Buchstab

namespace AO2Sieve.Buchstab
set_option maxHeartbeats 0
set_option maxRecDepth 20000

structure Row where
  lo : Nat
  hi : Nat
  left : Nat
  right : Nat
deriving Inhabited

def rows : Array Row := #[
  ⟨984615,1000000,64000000,64000000⟩,
  ⟨969696,984616,64000000,64000000⟩,
  ⟨955223,969697,64000000,64000000⟩,
  ⟨941176,955224,64000000,64000000⟩,
  ⟨927536,941177,64000000,64000000⟩,
  ⟨914285,927537,64000000,64000000⟩,
  ⟨901408,914286,64000000,64000000⟩,
  ⟨888888,901409,64000000,64000000⟩,
  ⟨876712,888889,64000000,64000000⟩,
  ⟨864864,876713,64000000,64000000⟩,
  ⟨853333,864865,64000000,64000000⟩,
  ⟨842105,853334,64000000,64000000⟩,
  ⟨831168,842106,64000000,64000000⟩,
  ⟨820512,831169,64000000,64000000⟩,
  ⟨810126,820513,64000000,64000000⟩,
  ⟨800000,810127,64000000,64000000⟩,
  ⟨790123,800000,64000000,64000000⟩,
  ⟨780487,790124,64000000,64000000⟩,
  ⟨771084,780488,64000000,64000000⟩,
  ⟨761904,771085,64000000,64000000⟩,
  ⟨752941,761905,64000000,64000000⟩,
  ⟨744186,752942,64000000,64000000⟩,
  ⟨735632,744187,64000000,64000000⟩,
  ⟨727272,735633,64000000,64000000⟩,
  ⟨719101,727273,64000000,64000000⟩,
  ⟨711111,719102,64000000,64000000⟩,
  ⟨703296,711112,64000000,64000000⟩,
  ⟨695652,703297,64000000,64000000⟩,
  ⟨688172,695653,64000000,64000000⟩,
  ⟨680851,688173,64000000,64000000⟩,
  ⟨673684,680852,64000000,64000000⟩,
  ⟨666666,673685,64000000,64000000⟩,
  ⟨659793,666667,64000000,64000000⟩,
  ⟨653061,659794,64000000,64000000⟩,
  ⟨646464,653062,64000000,64000000⟩,
  ⟨640000,646465,64000000,64000000⟩,
  ⟨633663,640000,64000000,64000000⟩,
  ⟨627450,633664,64000000,64000000⟩,
  ⟨621359,627451,64000000,64000000⟩,
  ⟨615384,621360,64000000,64000000⟩,
  ⟨609523,615385,64000000,64000000⟩,
  ⟨603773,609524,64000000,64000000⟩,
  ⟨598130,603774,64000000,64000000⟩,
  ⟨592592,598131,64000000,64000000⟩,
  ⟨587155,592593,64000000,64000000⟩,
  ⟨581818,587156,64000000,64000000⟩,
  ⟨576576,581819,64000000,64000000⟩,
  ⟨571428,576577,64000000,64000000⟩,
  ⟨566371,571429,64000000,64000000⟩,
  ⟨561403,566372,64000000,64000000⟩,
  ⟨556521,561404,64000000,64000000⟩,
  ⟨551724,556522,64000000,64000000⟩,
  ⟨547008,551725,64000000,64000000⟩,
  ⟨542372,547009,64000000,64000000⟩,
  ⟨537815,542373,64000000,64000000⟩,
  ⟨533333,537816,64000000,64000000⟩,
  ⟨528925,533334,64000000,64000000⟩,
  ⟨524590,528926,64000000,64000000⟩,
  ⟨520325,524591,64000000,64000000⟩,
  ⟨516129,520326,64000000,64000000⟩,
  ⟨512000,516130,64000000,64000000⟩,
  ⟨507936,512000,64000000,64000000⟩,
  ⟨503937,507937,64000000,64000000⟩,
  ⟨500000,503938,64000000,64000000⟩,
  ⟨500000,503876,64000000,64000000⟩,
  ⟨503816,507515,64992267,64992268⟩,
  ⟨507456,510986,65969386,65969387⟩,
  ⟨510929,514296,66931810,66931811⟩,
  ⟨514242,517453,67879975,67879976⟩,
  ⟨517400,520462,68814298,68814299⟩,
  ⟨520411,523330,69735178,69735179⟩,
  ⟨523281,526062,70642994,70642995⟩,
  ⟨526015,528665,71538114,71538115⟩,
  ⟨528619,531143,72420886,72420887⟩,
  ⟨531098,533501,73291648,73291649⟩,
  ⟨533458,535744,74150721,74150722⟩,
  ⟨535702,537877,74998416,74998417⟩,
  ⟨537837,539903,75835029,75835030⟩,
  ⟨539865,541828,76660847,76660848⟩,
  ⟨541791,543655,77476145,77476146⟩,
  ⟨543619,545388,78281187,78281188⟩,
  ⟨545353,547030,79076228,79076229⟩,
  ⟨546996,548586,79861514,79861515⟩,
  ⟨548552,550057,80637281,80637282⟩,
  ⟨550025,551448,81403757,81403758⟩,
  ⟨551417,552761,82161163,82161164⟩,
  ⟨552731,554000,82909709,82909710⟩,
  ⟨553970,555167,83649602,83649603⟩,
  ⟨555138,556264,84381038,84381039⟩,
  ⟨556236,557295,85104210,85104211⟩,
  ⟨557268,558261,85819301,85819302⟩,
  ⟨558235,559166,86526491,86526492⟩,
  ⟨559140,560011,87225951,87225952⟩,
  ⟨559986,560798,87917850,87917851⟩,
  ⟨560774,561530,88602348,88602349⟩,
  ⟨561506,562209,89279603,89279604⟩,
  ⟨562186,562835,89949766,89949767⟩,
  ⟨562813,563413,90612985,90612986⟩,
  ⟨563391,563942,91269401,91269402⟩,
  ⟨563921,564425,91919153,91919154⟩,
  ⟨564404,564863,92562374,92562375⟩,
  ⟨564843,565259,93199195,93199196⟩,
  ⟨565239,565612,93829742,93829743⟩,
  ⟨565593,565926,94454137,94454138⟩,
  ⟨565907,566201,95072500,95072501⟩,
  ⟨566183,566439,95684945,95684946⟩,
  ⟨566421,566640,96291584,96291585⟩,
  ⟨566622,566807,96892528,96892529⟩,
  ⟨566790,566940,97487881,97487882⟩,
  ⟨566923,567040,98077747,98077748⟩,
  ⟨567024,567109,98662226,98662227⟩,
  ⟨567093,567148,99241415,99241416⟩,
  ⟨567128,567158,99815410,99815411⟩,
  ⟨567110,567143,100384303,100384304⟩,
  ⟨567065,567125,100948183,100948184⟩,
  ⟨566993,567079,101507138,101507139⟩,
  ⟨566896,567007,102061254,102061255⟩,
  ⟨566774,566910,102610614,102610615⟩,
  ⟨566629,566788,103155298,103155299⟩,
  ⟨566460,566642,103695386,103695387⟩,
  ⟨566269,566473,104230954,104230955⟩,
  ⟨566057,566282,104762077,104762078⟩,
  ⟨565824,566069,105288829,105288830⟩,
  ⟨565571,565836,105811281,105811282⟩,
  ⟨565298,565583,106329502,106329503⟩,
  ⟨565007,565310,106843561,106843562⟩,
  ⟨564698,565019,107353524,107353525⟩,
  ⟨564372,564710,107859456,107859457⟩,
  ⟨564048,564383,108361419,108361420⟩,
  ⟨563738,564069,108861419,108865296⟩,
  ⟨563449,563778,109365235,109372811⟩,
  ⟨563181,563507,109872691,109883797⟩,
  ⟨562933,563256,110383620,110398093⟩,
  ⟨562703,563024,110897862,110915546⟩,
  ⟨562490,562809,111415262,111436008⟩,
  ⟨562294,562610,111935673,111959338⟩,
  ⟨562114,562427,112458954,112485400⟩,
  ⟨561948,562260,112984969,113014065⟩,
  ⟨561796,562105,113513588,113545208⟩,
  ⟨561657,561965,114044686,114078709⟩,
  ⟨561530,561836,114578144,114614453⟩,
  ⟨561415,561719,115113846,115152330⟩,
  ⟨561311,561613,115651683,115692233⟩,
  ⟨561217,561518,116191548,116234061⟩,
  ⟨561133,561432,116733339,116777716⟩,
  ⟨561058,561355,117276958,117323104⟩,
  ⟨560991,561287,117822311,117870134⟩,
  ⟨560933,561227,118369307,118418720⟩,
  ⟨560882,561174,118917859,118968777⟩,
  ⟨560837,561128,119467884,119520225⟩,
  ⟨560800,561089,120019301,120072986⟩,
  ⟨560768,561056,120572032,120626986⟩,
  ⟨560742,561029,121126002,121182153⟩,
  ⟨560721,561007,121681140,121738417⟩,
  ⟨560706,560990,122237376,122295712⟩,
  ⟨560694,560978,122794644,122853973⟩,
  ⟨560687,560969,123352879,123413139⟩,
  ⟨560684,560965,123912019,123973150⟩,
  ⟨560684,560967,124472005,124533948⟩,
  ⟨560685,560972,125032779,125095478⟩,
  ⟨560688,560981,125594285,125657687⟩,
  ⟨560695,560991,126156471,126220522⟩,
  ⟨560704,561004,126719284,126783935⟩,
  ⟨560716,561019,127282675,127347877⟩,
  ⟨560730,561036,127846596,127912302⟩,
  ⟨560746,561055,128411000,128477165⟩,
  ⟨560764,561074,128975843,129042424⟩,
  ⟨560783,561095,129541082,129608036⟩,
  ⟨560804,561117,130106675,130173962⟩,
  ⟨560826,561140,130672582,130740163⟩,
  ⟨560849,561163,131238765,131306602⟩,
  ⟨560873,561187,131805186,131873242⟩,
  ⟨560897,561211,132371808,132440049⟩,
  ⟨560922,561236,132938598,133006989⟩,
  ⟨560947,561260,133505521,133574029⟩,
  ⟨560972,561285,134072545,134141138⟩,
  ⟨560998,561309,134639638,134708286⟩,
  ⟨561023,561334,135206766,135275444⟩,
  ⟨561049,561357,135773876,135842587⟩,
  ⟨561073,561381,136340941,136409712⟩,
  ⟨561098,561404,136907934,136976791⟩,
  ⟨561121,561426,137474830,137543798⟩,
  ⟨561144,561448,138041604,138110708⟩,
  ⟨561166,561469,138608233,138677496⟩,
  ⟨561188,561489,139174693,139244138⟩,
  ⟨561208,561508,139740962,139810611⟩,
  ⟨561228,561526,140307019,140376893⟩,
  ⟨561246,561543,140872843,140942962⟩,
  ⟨561263,561559,141438414,141508798⟩,
  ⟨561279,561574,142003712,142074381⟩,
  ⟨561294,561588,142568719,142639691⟩,
  ⟨561307,561600,143133417,143204710⟩,
  ⟨561319,561611,143697789,143769420⟩,
  ⟨561330,561620,144261837,144333803⟩,
  ⟨561339,561628,144825575,144897872⟩,
  ⟨561347,561636,145389024,145461650⟩,
  ⟨561354,561642,145952205,146025157⟩,
  ⟨561360,561647,146515138,146588413⟩,
  ⟨561365,561652,147077841,147151437⟩,
  ⟨561370,561655,147640331,147714246⟩,
  ⟨561373,561658,148202625,148276856⟩,
  ⟨561376,561660,148764739,148839283⟩,
  ⟨561378,561662,149326687,149401543⟩,
  ⟨561380,561663,149888483,149963648⟩,
  ⟨561381,561664,150450140,150525613⟩,
  ⟨561381,561664,151011670,151087449⟩,
  ⟨561381,561664,151573085,151649168⟩,
  ⟨561380,561664,152134396,152210781⟩,
  ⟨561380,561663,152695613,152772299⟩,
  ⟨561378,561663,153256746,153333731⟩,
  ⟨561377,561661,153817804,153895086⟩,
  ⟨561375,561660,154378795,154456373⟩,
  ⟨561374,561658,154939728,155017600⟩,
  ⟨561372,561657,155500610,155578774⟩,
  ⟨561370,561655,156061447,156139902⟩,
  ⟨561367,561653,156622247,156700991⟩,
  ⟨561365,561651,157183015,157262047⟩,
  ⟨561363,561648,157743757,157823076⟩,
  ⟨561361,561646,158304478,158384083⟩,
  ⟨561358,561644,158865184,158945073⟩,
  ⟨561356,561642,159425878,159506051⟩,
  ⟨561354,561639,159986565,160067020⟩,
  ⟨561351,561637,160547249,160627985⟩,
  ⟨561349,561634,161107933,161188952⟩,
  ⟨560688,561664,0,0⟩]
def row (j : Nat) : Row := rows[min 288 j - 64]!
def ends (lo hi cut : Nat) := min 288 (max (cut*64) (lo*64/hi))
def fastHi (i : Nat) := (0x89200891e2891e5891e7891ea891ec891ee891f0891f3891f5891f7891f9891fa891fc891fd891ff891ff89200892008920089200891ff891fe891fc891fa891f7891f4891ef891ea891e4891dc891d4891cb891c0891b4891a689197891878917689164891518913d8912889112890fc890e5890cd890b68909d890858906c890548903b890238900b88ff488fdd88fc788fb288f9f88f8c88f7b88f6c88f5f88f5588f4c88f4788f4588f4988f5288f5e88f6f88f8588fa088fc188fe8890168904b89087890cb891188916e891cd89237892ac8932d893b989454894fb895b28967989750898388993389a4289b6589c9f89de689f1b8a03e8a14f8a24c8a3358a40a8a4c98a5728a6048a67e8a6df8a7278a7558a7678a7768a76c8a7458a7008a69c8a6178a5708a4a78a3b98a2a68a16c8a00b89e7f89cc989ae6898d589693894218917a88e9e88b8b8883e884b5880ef87ce88789f8741086f3986a18864a985eea858d68526c84ba78448483cff8351582cc0823fd81ac781119806ee7fc427f10e7e54d7d8f87cc0a7be7b7b0447b0827c0217d0007e0227f0868012f8121e82356834d8846a5858c186b2d87dea890fc8a4648b8258cc418e0bb8f59490ad1920739367e94cf4963d997b30992fb9ab409c4009dd419f706a1152a2c2ba4795a6394a802da9d65abb41ad9c8af8feb18e9b3991b5afbb7d2eba031bc40dbe8c8c0e6cc3500c5c8fc8521caec1cd97ad0556d3261d60a9d9039dc121df36ee2731e5c79e9358ecbe1f0628f4240 >>> (20*(i-64))) % 1048576
def fastLo (i : Nat) := (0x88e30890c5890c7890ca890cc890ce890d1890d3890d5890d7890da890dc890de890df890e1890e2890e4890e4890e5890e5890e5890e4890e2890e0890dd890da890d5890d0890ca890c3890bb890b2890a78909b8908e8907f8906f8905e8904c89038890248900e88ff888fe188fca88fb188f9988f7f88f6688f4c88f3388f1a88f0188ee988ed188eba88ea488e8f88e7c88e6a88e5a88e4c88e4088e3788e3088e2d88e2c88e2c88e2f88e3688e4288e5188e6688e8088ea088ec588ef288f2588f5f88fa288fed890418909f891078917a891f9892848931c893c2894768953a8960f896f5897ed898f989a1a89b5089c9489dda89f0f8a0328a1438a2408a3298a3fd8a4bc8a5658a5f68a6708a6d18a7198a7468a7588a7358a6f08a68b8a6068a55e8a4958a3a78a2938a15989ff789e6b89cb489ad1898bf8967d8940a8916288e8688b72888248849b880d487ccc87882873f286f1b869f98648985ec8858b48524984b838445f83cd9834ed82c96823d281a9a810eb806bf7fc117f0db7e5187d8c27cbd17be407b0087a1207a1207b0817c0207d0007e0217f0858012e8121d82355834d7846a4858c086b2c87de9890fb8a4638b8248cc408e0ba8f59390ad0920729367d94cf3963d897b2f992fa9ab3f9c4009dd409f705a1151a2c2aa4794a6393a802ca9d64abb40ad9c7af8fdb18e8b3990b5afab7d2dba030bc40cbe8c7c0e6bc3500c5c8ec8520caec0cd979d0555d3260d60a8d9038dc120df36de2730e5c78e9357ecbe0f0627 >>> (20*(i-64))) % 1048576
def maxOn (lo hi : Nat) := max (max (fastHi lo) (fastHi hi)) (max (if lo≤176 && 176≤hi then 567158 else 0) (if lo≤271 && 271≤hi then 561664 else 0))
def minOn (lo hi : Nat) := min (min (fastLo lo) (fastLo hi)) (min (if lo≤128 && 128≤hi then 500000 else 1000000) (if lo≤222 && 222≤hi then 560684 else 1000000))
def cap (a b c d cut : Nat) := maxOn (ends a b cut) (ends c d cut)
def floorCap (a b c d cut : Nat) := minOn (ends a b cut) (ends c d cut)

end AO2Sieve.Buchstab

namespace AO2Sieve.Buchstab
set_option maxHeartbeats 0
set_option maxRecDepth 20000

def low (j : Nat) : Rat := (row j).lo
def high (j : Nat) : Rat := (row j).hi
def left (j : Nat) : Rat := if j<288 then (row j).left else (j:Rat)*low 288
def right (j : Nat) : Rat := if j<288 then (row j).right else (j:Rat)*high 288
def lagL (j : Nat) : Rat := if j<128 then 0 else low (j-64)
def lagH (j : Nat) : Rat := if j<128 then 0 else high (j-64)

def StartRule (j : Nat) : Prop :=
  if j<128 then left j ≤ ((N*Q:Nat):Rat) ∧ ((N*Q:Nat):Rat) ≤ right j
  else if j≤192 then
    0≤shift j ∧ shift j≤1/3 ∧ left j≤((N*Q:Nat):Rat)*(1+part (shift j) 10) ∧
      ((N*Q:Nat):Rat)*(1+(part (shift j) 10+rem10 (shift j) 10))≤right j
  else left j ≤ left (j-1)+lagL (j-1) ∧ right (j-1)+lagH (j-1)≤right j
instance (j : Nat) : Decidable (StartRule j) := by
  unfold StartRule; repeat' split; all_goals infer_instance

def CellRule (j : Nat) : Prop :=
  (j:Rat)*low j≤left j ∧ ((j:Rat)+1)*low j≤left j+lagL j ∧
    right j≤(j:Rat)*high j ∧ right j+lagH j≤((j:Rat)+1)*high j
instance (j : Nat) : Decidable (CellRule j) := by unfold CellRule; infer_instance

theorem finite_rules : ∀ i : Fin 225, StartRule (64+i.val) ∧ CellRule (64+i.val) := by decide +kernel
theorem last_unit : ∀ i : Fin 65, low 288≤low (224+i.val) ∧ high (224+i.val)≤high 288 := by decide +kernel

private theorem tailRow {j : Nat} (h : 288≤j) : row j=row 288 := by
  simp only [row,Nat.min_eq_left h,Nat.min_self]

private theorem tailLag {j : Nat} (h : 224≤j) : low 288≤low j ∧ high j≤high 288 := by
  by_cases cap : j≤288
  · have f := last_unit ⟨j-224,by omega⟩
    simpa only [show 224+(j-224)=j by omega] using f
  · simp only [low,high,tailRow (by omega : 288≤j),Rat.le_refl,and_self]

theorem rules {j : Nat} (lo : 64≤j) : StartRule j ∧ CellRule j := by
  by_cases cap : j≤288
  · have f := finite_rules ⟨j-64,by omega⟩
    simpa only [show 64+(j-64)=j by omega] using f
  · have h0 : ¬j<128 := by omega
    have h1 : ¬j≤192 := by omega
    have h2 : ¬j-1<128 := by omega
    have h3 : ¬j<288 := by omega
    have h4 : ¬j-1<288 := by omega
    have a := tailLag (j:=j-64) (by omega)
    have b := tailLag (j:=j-1-64) (by omega)
    have j1 := Rat.natCast_add (j-1) 1
    rw [show j-1+1=j by omega] at j1
    have hh : high j=high 288 := congrArg (fun r : Row => (r.hi:Rat)) (tailRow (by omega : 288≤j))
    have ll : low j=low 288 := congrArg (fun r : Row => (r.lo:Rat)) (tailRow (by omega : 288≤j))
    have jl := congrArg (· * low 288) j1
    have jh := congrArg (· * high 288) j1
    simp only [StartRule,CellRule,left,right,lagL,lagH,h0,h1,h2,h3,h4,↓reduceIte,ll,hh]
    grind

/-- At every rational offset of every cell, including the infinite tail,
the actual lower-sum construction satisfies the stored bounds. -/
theorem mass_and_value (j : Nat) (valid : 64≤j) (t : Rat) (pos : 0≤t) (endp : t≤1) :
    Within (mass j t) (left j+t*lagL j) (right j+t*lagH j) ∧ Within (value j t) (low j) (high j) := by
  induction j using Nat.strongRecOn generalizing t with
  | ind j ih =>
    obtain ⟨start,cell⟩ := rules valid
    have mm : Within (mass j t) (left j+t*lagL j) (right j+t*lagH j) := by
      rw [mass]
      by_cases first : j<128
      · have h : j<2*N := first
        simp only [h,↓reduceIte]
        simp only [StartRule,first,↓reduceIte] at start
        simp only [lagL,lagH,first,↓reduceIte,Rat.mul_zero,Rat.add_zero]
        exact weaken (known _) start.1 start.2
      · have h : ¬j<2*N := first
        simp only [h,↓reduceIte]
        have leftBound : Within (if j≤3*N then anchor j else mass (j-1) 1) (left j) (right j) := by
          by_cases explicit : j≤192
          · have h' : j≤3*N := explicit
            simp only [h',↓reduceIte]
            simp only [StartRule,first,explicit,↓reduceIte] at start
            exact weaken (multiply_bounds (added (known 1) (log_enclosure start.1 start.2.1))
              (by decide : 0<((N*Q:Nat):Rat))) start.2.2.1 start.2.2.2
          · have h' : ¬j≤3*N := explicit
            simp only [h',↓reduceIte]
            simp only [StartRule,first,explicit,↓reduceIte] at start
            have prev := (ih (j-1) (by omega) (by omega) 1 (by decide) (by decide)).1
            simp only [Rat.one_mul] at prev
            exact weaken prev start.1 start.2
        apply added leftBound
        apply integral_bounds pos
        intro v vp ve
        have lag := (ih (j-64) (by omega) (by omega) v vp (by grind)).2
        simpa only [lagL,lagH,first,↓reduceIte,value,N] using lag
    refine ⟨mm,?_⟩
    have cp : (0:Rat)<(j:Rat)+t := by have := Rat.natCast_pos.mpr (show 0<j by omega); grind
    apply divide_bounds mm cp
    · have a := Levels.affine (a:=low j-lagL j) (b:=left j-(j:Rat)*low j) pos endp
          (by have := cell.1; grind) (by have := cell.2.1; grind)
      grind
    · have a := Levels.affine (a:=lagH j-high j) (b:=(j:Rat)*high j-right j) pos endp
          (by have := cell.2.2.1; grind) (by have := cell.2.2.2; grind)
      grind

theorem fine_envelope (j : Nat) (hj : 64≤j) (t : Rat) (ht : 0≤t) (hu : t≤1) :
    Within (value j t) (low j) (high j) := (mass_and_value j hj t ht hu).2

/-- Lower limit along rational offsets. In particular it gives the same closed
enclosure at every real offset approximated from inside this cell. -/
def limitValue (j : Nat) (a : Nat → Rat) : Cut := fun q =>
  ∃ z, q<z ∧ ∃ k, ∀ n, k≤n → value j (a n) z

theorem closed_envelope (j : Nat) (hj : 64≤j) (a : Nat → Rat)
    (inside : ∀ n, 0≤a n ∧ a n≤1) :
    Within (limitValue j a) (low j) (high j) := by
  constructor
  · intro q h
    refine ⟨(q+low j)/2,by grind,0,?_⟩
    intro n _
    exact (fine_envelope j hj (a n) (inside n).1 (inside n).2).1 _ (by grind)
  · rintro q ⟨z,qz,k,H⟩
    have h := (fine_envelope j hj (a k) (inside k).1 (inside k).2).2 z (H k (Nat.le_refl _))
    exact Rat.le_trans (Rat.le_of_lt qz) h

end AO2Sieve.Buchstab

namespace AO2Sieve.Buchstab
set_option maxHeartbeats 0
set_option maxRecDepth 20000

private theorem fast_rows : ∀ i : Fin 225, fastLo (64+i.val)=(row (64+i.val)).lo ∧
    fastHi (64+i.val)=(row (64+i.val)).hi := by decide +kernel

private def grows (a b : Nat) : Prop := a<b →
    minOn (64+a) (64+b)≤minOn (64+a) (63+b) ∧ maxOn (64+a) (63+b)≤maxOn (64+a) (64+b)
private instance (a b : Nat) : Decidable (grows a b) := by unfold grows; infer_instance

private theorem extension_check : ∀ a b : Fin 225, grows a.val b.val := by decide +kernel

theorem range_rows {lo j hi : Nat} (first : 64≤lo) (lt : lo≤j) (jt : j≤hi) (last : hi≤288) :
    minOn lo hi ≤ (row j).lo ∧ (row j).hi ≤ maxOn lo hi := by
  induction hi with
  | zero => omega
  | succ hi ih =>
    by_cases eq : j=hi+1
    · have e := fast_rows ⟨j-64,by omega⟩
      simp only [show 64+(j-64)=j by omega] at e
      subst j
      unfold minOn maxOn
      omega
    · have prev := ih (by omega) (by omega)
      have ext := extension_check ⟨lo-64,by omega⟩ ⟨hi+1-64,by omega⟩ (by change lo-64<hi+1-64; omega)
      simp only [show 64+(lo-64)=lo by omega,show 64+(hi+1-64)=hi+1 by omega,
        show 63+(hi+1-64)=hi by omega] at ext
      exact ⟨Nat.le_trans ext.1 prev.1,Nat.le_trans prev.2 ext.2⟩

theorem bracket_envelope {lo j hi : Nat} (first : 64≤lo) (lt : lo≤min 288 j)
    (jt : min 288 j≤hi) (last : hi≤288) {t : Rat} (t0 : 0≤t) (t1 : t≤1) :
    Within (value j t) (minOn lo hi:Rat) (maxOn lo hi:Rat) := by
  have r := range_rows first lt jt last
  have same : row (min 288 j)=row j := by simp [row]
  rw [same] at r
  exact weaken (fine_envelope j (by omega) t t0 t1)
    (Rat.natCast_le_natCast.mpr r.1) (Rat.natCast_le_natCast.mpr r.2)

end AO2Sieve.Buchstab

namespace AO2Sieve.Quadrature

/-- Secant domination for the reciprocal measure on a positive axis. -/
theorem reciprocal_chord {l r h : Rat} (lr : l≤r) (rh : r≤h) :
    (h-l)*l*h ≤ r*((h-r)*h+(r-l)*l) := by
  have gain := Rat.mul_nonneg
    (Rat.mul_nonneg (show 0≤h-l by grind) (show 0≤h-r by grind))
    (show 0≤r-l by grind)
  grind

theorem reciprocal_drop {l h : Rat} (positive : 0<l) (hi : l≤h) :
    (1/l-1/h)*(l*h)=h-l := by
  have hl : l≠0 := by grind
  have hh : h≠0 := by grind
  have a := Rat.inv_mul_cancel (a:=l) hl
  have b := Rat.inv_mul_cancel (a:=h) hh
  grind

/-- Cross-multiplied secant bound for the reciprocal quadratic density
1/(r*(c-r)). The two endpoint values can therefore be averaged on an
entire slab. Mixed prime/rough slabs retain the uniform old bound. -/
theorem terminal_chord {l r h c : Rat} (lp : 0<l) (lr : l≤r) (rh : r≤h) (hc : h<c) :
    (h-l)*l*(c-l)*h*(c-h) ≤ r*(c-r)*((h-r)*h*(c-h)+(r-l)*l*(c-l)) := by
  have rp : 0≤r := by grind
  have hp : 0≤h := by grind
  have cp : 0<c := by grind
  have u := Rat.mul_nonneg (Rat.mul_nonneg (show 0≤c-r by grind) (show 0≤c-l by grind)) (show 0≤c-h by grind)
  have v := Rat.mul_nonneg (Rat.mul_nonneg rp (Rat.le_of_lt lp)) hp
  have w := Rat.mul_nonneg (Rat.mul_nonneg (show 0≤h-l by grind) (show 0≤r-l by grind)) (show 0≤h-r by grind)
  have pos := Rat.mul_nonneg w (show 0≤(c-r)*(c-l)*(c-h)+r*l*h by grind)
  apply Rat.le_of_mul_le_mul_left (c:=c) _ cp
  grind

/-- Distinct integer numerators in the comparison of two rational centres
differ by at least one. This form allows real applications by clearing the
denominators in the triangle inequality first. -/
theorem renewed_denominator {a b q v : Int} {A B : Rat}
    (distinct : a*v≠b*q) (lower : -(A+B)≤((a*v-b*q : Int):Rat))
    (upper : ((a*v-b*q : Int):Rat)≤A+B) : 1≤A+B := by
  by_cases h : 1≤a*v-b*q
  · have t := Rat.intCast_le_intCast.mpr h
    grind
  · have le : a*v-b*q≤ -1 := by omega
    have t := Rat.intCast_le_intCast.mpr le
    grind

/-- With x=u^20, beta=1/u^4 lies strictly between x^(-1/4) and
x^(-1/10), yet the multiplier u^4 gives an exact integer phase. -/
theorem high_offset_alias {u : Nat} (big : 1<u) :
    u^2<u^4 ∧ u^4<u^5 ∧ (u^4)%(u^4)=0 := by
  exact ⟨Nat.pow_lt_pow_right big (by decide),Nat.pow_lt_pow_right big (by decide),Nat.mod_self _⟩

end AO2Sieve.Quadrature
