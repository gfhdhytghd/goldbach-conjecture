import Sub120AlmostAllShort1Plus1.DivisorLevel
import Sub120AlmostAllShort1Plus1.Certificates

namespace Sub120AlmostAllShort1Plus1.Harman

def blind (ps : List Nat) (D n : Nat) : Bool :=
  ps.all fun s => decide (s≤D → ¬s∣n)

private theorem flagged (ps : List Nat) (D n : Nat) (ok : blind ps D n = true)
    (sizes : ∀ p∈ps, 1<p) : 1≤envelope true D n ps := by
  apply invisible_upper ps D n sizes
  intro p hp
  exact of_decide_eq_true (List.all_eq_true.mp ok p hp)

theorem invisible_sum (ds ps : List Nat) (D : Nat → Nat) (n : Nat) (sizes : ∀ p∈ps, 1<p) :
    (((ds.filter (fun p => blind ps (D p) n)).length:Int)) ≤
      (ds.map (fun p => envelope true (D p) n ps)).sum := by
  induction ds with
  | nil => simp
  | cons p ds ih =>
    have nn := Int.le_trans (sift_bounds ps n).1 (envelope_sandwich ps (D p) n).2
    cases b : blind ps (D p) n with
    | false => simp [b]; omega
    | true => have pos := flagged ps (D p) n b sizes; simp [b]; omega

def penalty (Y z n : Nat) (D : Nat → Nat) : Int :=
  if 2≤n ∧ Y<n ∧ n≤2*Y then
    let ps := smallPrimes z
    let ds := (divisors Y n).filter (fun p => decide (z≤p))
    if sift ps n=0 then ((ds.filter fun p => blind ps (D p) n).length:Int) else 0
  else 0

/-- Each invisible occurrence subtracts a full unit on nonrough sites.
Several different outer primes at the same integer all count. -/
theorem full_recovery_penalty (Y z D n : Nat) (levels : Nat → Nat) (keep : Nat → Nat → Bool) :
    comparison Y z D n levels keep ≤ target Y n-penalty Y z n levels := by
  have base := comparison_minorant Y z D n levels keep
  by_cases iv : 2≤n ∧ Y<n ∧ n≤2*Y
  · by_cases zero : sift (smallPrimes z) n=0
    · have sizes (p : Nat) (hp : p∈smallPrimes z) : 1<p := by
        simp [smallPrimes] at hp; exact hp.2.1
      have charge := invisible_sum ((divisors Y n).filter (fun p => decide (z≤p)))
        (smallPrimes z) levels n sizes
      have low := (envelope_sandwich (smallPrimes z) D n).1
      have targetNonneg : 0≤target Y n := by unfold target; split <;> decide
      simp [comparison,penalty,iv,zero] at charge ⊢
      omega
    · simpa [penalty,iv,zero] using base
  · simpa [penalty,iv] using base

end Sub120AlmostAllShort1Plus1.Harman

namespace Sub120AlmostAllShort1Plus1.Certificates
set_option maxRecDepth 16000
set_option maxHeartbeats 0
def buffered : Rat := 19/36+1/1000
def invisibleCell (i : Nat) : Tick × Bool :=
  let bounds := box (1/3) (1/2) i 128
  let l := bounds.1
  let h := bounds.2
  let w := h-l
  (((scale*w*((13/24)/(h*(buffered-l))-3/l)).floor,
    (scale*w*((13/24)/(l*(buffered-h))-3/h)).ceil),
   (ends bounds).all fun u => decide (0<buffered-u ∧ buffered-u<sigma ∧
     3*(buffered-u)≤1-u ∧ 2*sigma≤1-u))

def invisibleTable : List Tick := [
  (-9348549,-7745235),(-8590091,-6983832),(-7827811,-6218390),(-7061558,-5448753),(-6291174,-4674761),(-5516501,-3896253),
  (-4737376,-3113062),(-3953634,-2325018),(-3165105,-1531949),(-2371616,-733676),(-1572990,69981),(-769046,879209),
  (40401,1694197),(855541,2515139),(1676567,3342234),(2503679,4175688),(3337080,5015709),(4176979,5862512),
  (5023591,6716318),(5877134,7577351),(6737834,8445846),(7605923,9322040),(8481639,10206178),(9365226,11098512),
  (10256936,11999302),(11157025,12908814),(12065761,13827322),(12983417,14755109),(13910274,15692466),(14846622,16639693),
  (15792760,17597098),(16748995,18565001),(17715646,19543729),(18693039,20533623),(19681512,21535031),(20681415,22548316),
  (21693107,23573852),(22716960,24612024),(23753360,25663232),(24802703,26727888),(25865400,27806419),(26941878,28899269),
  (28032576,30006895),(29137951,31129771),(30258476,32268390),(31394639,33423261),(32546949,34594913),(33715933,35783896),
  (34902137,36990780),(36106129,38216155),(37328497,39460639),(38569855,40724869),(39830839,42009512),(41112112,43315259),
  (42414362,44642832),(43738306,45992980),(45084692,47366485),(46454298,48764163),(47847936,50186864),(49266452,51635476),
  (50710729,53110924),(52181690,54614178),(53680297,56146248),(55207559,57708193),(56764528,59301120),(58352305,60926188),
  (59972045,62584611),(61624956,64277661),(63312305,66006674),(65035419,67773050),(66795694,69578261),(68594593,71423850),
  (70433653,73311445),(72314493,75242754),(74238814,77219578),(76208408,79243814),(78225162,81317461),(80291067,83442630),
  (82408223,85621549),(84578847,87856572),(86805282,90150191),(89090007,92505041),(91435645,94923915),(93844976,97409773),
  (96320945,99965758),(98866679,102595207),(101485500,105301668),(104180939,108088919),(106956754,110960981),(109816948,113922144),
  (112765790,116976990),(115807837,120130410),(118947961,123387643),(122191371,126754297),(125543649,130236388),(129010782,133840376),
  (132599198,137573206),(136315809,141442356),(140168056,145455890),(144163962,149622513),(148312192,153951641),(152622113,158453468),
  (157103872,163139059),(161768477,168020433),(166627890,173110677),(171695133,178424063),(176984410,183976189),(182511239,189784132),
  (188292615,195866630),(194347185,202244292),(200695454,208939831),(207360027,215978345),(214365878,223387640),(221740674,231198597),
  (229515148,239445620),(237723532,248167144),(246404074,257406250),(255599644,267211386),(265358450,277637229),(275734902,288745722),
  (286790639,300607320),(298595770,313302508),(311230383,326923647),(324786387,341577253),(339369773,357386812),(355103424,374496306),
  (372130612,393074647),(390619419,413321314)]

theorem all_invisible_cells :
    (((List.range 128).map invisibleCell).map Prod.fst)=invisibleTable ∧
    (((List.range 128).map invisibleCell).all Prod.snd)=true ∧
    sumTicks invisibleTable = (11333163285,11897919895) := by decide +kernel

theorem full_ceiling : 1-11333163285/scale = (-266632657/2000000000:Rat) ∧
    (-266632657/2000000000:Rat)< -13/100 := by decide +kernel

end Sub120AlmostAllShort1Plus1.Certificates
