import Sub370RoughChowla1Plus1.Budgets
import Sub370RoughChowla1Plus1.Sieve

namespace Sub370RoughChowla1Plus1
set_option maxRecDepth 65536
set_option maxHeartbeats 8000000

/-- Rational slope lower bounds, verified once for each occupied argument bin. -/
def slopeTable : Array Rat := #[453633/10000000, 41817/1000000, 192257/5000000, 88141/2500000, 161111/5000000, 293401/10000000, 266647/10000000, 121193/5000000,
  220369/10000000, 50093/2500000, 36439/2000000, 165657/10000000, 150597/10000000, 136869/10000000, 124339/10000000, 112889/10000000,
  102411/10000000, 46403/5000000, 16797/2000000, 75867/10000000, 68379/10000000, 30727/5000000, 55031/10000000, 24527/5000000,
  43473/10000000, 38241/10000000, 16951/5000000, 30561/10000000, 13759/5000000, 4949/2000000, 1111/500000, 9961/5000000,
  17831/10000000, 1593/1000000, 14203/10000000, 6317/5000000, 1121/1000000, 4959/5000000, 2187/2500000, 7689/10000000,
  673/1000000, 733/1250000, 2541/5000000, 547/1250000, 3741/10000000, 3169/10000000, 531/2000000, 1097/5000000,
  1781/10000000, 1411/10000000, 27/250000, 157/2000000]

def tableSlope (j : Nat) := slopeTable[j-95]?.getD 0

theorem slopes_checked : (List.range 52).all (fun i => decide (tableSlope (i+95) = slopeAt (i+95))) := by decide +kernel

theorem lift_indices_valid : (List.range 80).all (fun j => decide
    (95 ≤ seedIndex j ∧ seedIndex j ≤ 146 ∧ seedL j < seedL (j+1))) := by decide +kernel

def seedCredit (t : Rat) : Rat :=
  if seedT ≤ t then 0 else roundLo (10^20) (((List.range 80).map (liftCell tableSlope t)).sum)

def admissibleCharge (r : Rat × Rat) : Bool := decide
  (2/r.1-onePin r.1 false-seedCredit r.1 ≤ r.2)

def publicCharge : Rat := 17388199/5000000
theorem pub_charge_checked : 2/(11/20)-onePin (11/20) true ≤ publicCharge := by decide +kernel

theorem delay_ceiling : (2+(gBox 4).hi)/5 < 9/16 := by decide +kernel


def block00 : List (Rat × Rat) :=
  [(249/448,34348077/10000000),
   (139/250,8586969/2500000),
   (1391/2500,8586861/2500000),
   (348/625,34346981/10000000),
   (1393/2500,34346483/10000000),
   (697/1250,34345947/10000000),
   (279/500,3434537/1000000),
   (349/625,34344749/10000000)]

theorem block00_checked : block00.all admissibleCharge := by decide +kernel

def block01 : List (Rat × Rat) :=
  [(1397/2500,34344081/10000000),
   (699/1250,17171683/5000000),
   (1399/2500,17171301/5000000),
   (14/25,6868357/2000000),
   (1401/2500,3434091/1000000),
   (701/1250,34339977/10000000),
   (1403/2500,1716949/500000),
   (351/625,8584481/2500000)]

theorem block01_checked : block01.all admissibleCharge := by decide +kernel

def block02 : List (Rat × Rat) :=
  [(281/500,6867361/2000000),
   (703/1250,34335619/10000000),
   (1407/2500,34334361/10000000),
   (352/625,34333029/10000000),
   (1409/2500,4291453/1250000),
   (141/250,17165073/5000000),
   (1411/2500,2145537/625000),
   (353/625,17163479/5000000)]

theorem block02_checked : block02.all admissibleCharge := by decide +kernel

def block03 : List (Rat × Rat) :=
  [(1413/2500,34325239/10000000),
   (707/1250,8580859/2500000),
   (283/500,8580387/2500000),
   (354/625,17159787/5000000),
   (1417/2500,17158757/5000000),
   (709/1250,214471/62500),
   (1419/2500,3431311/1000000),
   (71/125,8577691/2500000)]

theorem block03_checked : block03.all admissibleCharge := by decide +kernel

def block04 : List (Rat × Rat) :=
  [(1421/2500,17154161/5000000),
   (711/1250,34305783/10000000),
   (1423/2500,17151573/5000000),
   (356/625,6860081/2000000),
   (57/100,34297559/10000000),
   (713/1250,3429259/1000000),
   (1427/2500,17143731/5000000),
   (357/625,34282173/10000000)]

theorem block04_checked : block04.all admissibleCharge := by decide +kernel

def block05 : List (Rat × Rat) :=
  [(1429/2500,34276721/10000000),
   (143/250,34271103/10000000),
   (1431/2500,17132659/5000000),
   (358/625,17129681/5000000),
   (1433/2500,6850647/2000000),
   (717/1250,17123467/5000000),
   (287/500,34240457/10000000),
   (359/625,17116901/5000000)]

theorem block05_checked : block05.all admissibleCharge := by decide +kernel

def block06 : List (Rat × Rat) :=
  [(1437/2500,34226967/10000000),
   (719/1250,684399/200000),
   (1439/2500,8553187/2500000),
   (72/125,427567/125000),
   (1441/2500,4274723/1250000),
   (721/1250,17095009/5000000),
   (1443/2500,1709103/500000),
   (361/625,34173907/10000000)]

theorem block06_checked : block06.all admissibleCharge := by decide +kernel

def block07 : List (Rat × Rat) :=
  [(289/500,34165559/10000000),
   (723/1250,8539253/2500000),
   (1447/2500,6829653/2000000),
   (362/625,8534829/2500000),
   (1449/2500,34130163/10000000),
   (29/50,8530201/2500000),
   (1451/2500,17055619/5000000),
   (363/625,34101461/10000000)]

theorem block07_checked : block07.all admissibleCharge := by decide +kernel

def block08 : List (Rat × Rat) :=
  [(1453/2500,34091473/10000000),
   (727/1250,4260159/1250000),
   (291/500,6814171/2000000),
   (364/625,1703011/500000),
   (1457/2500,34049367/10000000),
   (729/1250,8509573/2500000),
   (1459/2500,17013497/5000000),
   (73/125,34015471/10000000)]

theorem block08_checked : block08.all admissibleCharge := by decide +kernel

def block09 : List (Rat × Rat) :=
  [(1461/2500,17001861/5000000),
   (731/1250,531121/156250),
   (1463/2500,6795907/2000000),
   (366/625,16983547/5000000),
   (293/500,16977209/5000000),
   (733/1250,33941507/10000000),
   (1467/2500,33928357/10000000),
   (367/625,33914967/10000000)]

theorem block09_checked : block09.all admissibleCharge := by decide +kernel

def block10 : List (Rat × Rat) :=
  [(1469/2500,4237667/1250000),
   (147/250,33887461/10000000),
   (1471/2500,1693667/500000),
   (368/625,8464743/2500000),
   (1473/2500,6768871/2000000),
   (737/1250,16914743/5000000),
   (59/100,6762873/2000000),
   (369/625,8449747/2500000)]

theorem block10_checked : block10.all admissibleCharge := by decide +kernel

def block11 : List (Rat × Rat) :=
  [(1477/2500,6756671/2000000),
   (739/1250,33767463/10000000),
   (1479/2500,33751311/10000000),
   (74/125,2108431/625000),
   (1481/2500,4214777/1250000),
   (741/1250,33701271/10000000),
   (1483/2500,33684057/10000000),
   (371/625,33666573/10000000)]

theorem block11_checked : block11.all admissibleCharge := by decide +kernel

def block12 : List (Rat × Rat) :=
  [(297/500,33648777/10000000),
   (743/1250,8407629/2500000),
   (1487/2500,33611777/10000000),
   (372/625,33592559/10000000),
   (1489/2500,16786431/5000000),
   (149/250,16776343/5000000),
   (1491/2500,261969/78125),
   (373/625,33510899/10000000)]

theorem block12_checked : block12.all admissibleCharge := by decide +kernel

def block13 : List (Rat × Rat) :=
  [(1493/2500,4186161/1250000),
   (747/1250,16733599/5000000)]

theorem block13_checked : block13.all admissibleCharge := by decide +kernel

def charges := block00 ++ block01 ++ block02 ++ block03 ++ block04 ++ block05 ++ block06 ++ block07 ++ block08 ++ block09 ++ block10 ++ block11 ++ block12 ++ block13

theorem charges_checked : charges.all admissibleCharge := by
  simp only [charges,List.all_append,block00_checked,
    block01_checked,
    block02_checked,
    block03_checked,
    block04_checked,
    block05_checked,
    block06_checked,
    block07_checked,
    block08_checked,
    block09_checked,
    block10_checked,
    block11_checked,
    block12_checked,
    block13_checked,Bool.and_true]

def published : List (Rat × Shape) := [(1/2,.constant publicCharge)]

def leftCut (t : Rat) := (5*t-2+kappa)/3

def highPinCredit (t : Rat) : Rat := if t ≤ 59/100 then 4/10^9 else 0

theorem highPinCredit_valid (t : Rat) :
    highPinCredit t ≤ (parityRight-parityEndpoint)/(1/5)*(swappedCredit-referenceLoss-sliverLoss) := by
  have h := above_parity_surplus
  have factor : (parityRight-parityEndpoint)/(1/5) = 1/200000 := by decide +kernel
  rw [factor]
  unfold highPinCredit
  split <;> grind

def effectiveCharges := charges.map fun (t,c) => (t,c-highPinCredit t)

theorem effective_charges_checked : effectiveCharges.all (fun (t,c) => decide
    (2/t-onePin t false-seedCredit t-highPinCredit t ≤ c)) := by
  rw [List.all_eq_true] at *
  intro x hx
  obtain ⟨r,hm,e⟩ := List.mem_map.mp hx
  subst x
  have h := List.all_eq_true.mp charges_checked r hm
  rw [admissibleCharge,decide_eq_true_eq] at h
  simp only [decide_eq_true_eq]
  grind

def risingSteps : List (Rat × Rat) → List (Rat × Shape)
  | (_,c)::(t,d)::rest => (max (1/3) (leftCut t),.constant c)::risingSteps ((t,d)::rest)
  | _ => []

def preprint : List (Rat × Shape) :=
  risingSteps effectiveCharges ++ (effectiveCharges.tail.reverse.map fun (t,c) => (1-t,.constant c))
     ++ [(1/2,.constant (effectiveCharges.head!.2))]

theorem staircase_geometry : charges.all (fun (t,c) => decide
    (249/448 ≤ t ∧ t ≤ 153/256 ∧ 3 ≤ c ∧ c ≤ 4 ∧ leftCut t ≤ 1-t)) := by decide +kernel

/-- All arguments used by the one-pin primitive lie on the proved delay
    segment. Outside the active interval the level difference contributes zero. -/
def arcDomain (t : Rat) (publicInput : Bool) : Bool :=
  let B := if publicInput then 3+kappa else 3
  let A := if publicInput then 2+2*kappa else 2
  let H := if publicInput then 2 else 2-kappa
  let j := (2*H-A)/(A+2*B)
  let low := max 5 (B/(H-A*t))
  let high := if publicInput then min (25/3) (1/(2*t-1)) else 1/(2*t-1)
  decide (0 < A ∧ 0 < j ∧ 0 < H-A*t ∧ 1/2 < t ∧
    (high ≤ low ∨ (low ≤ 1/j ∧ 1/j ≤ high ∧
      (high-1)/2 ≤ 4 ∧ H/A*(1/j)-1-B/A ≤ 4 ∧ t*high-1 ≤ 4)))

theorem arc_domains_checked : arcDomain (11/20) true = true ∧
    charges.all (fun r => arcDomain r.1 false) = true := by decide +kernel

theorem seed_argument_geometry {q t : Rat} (lo : 86/1000 ≤ q) (hi : q ≤ 141/1000)
    (ht : 249/448 ≤ t) :
    let y := min q seedD
    0 < y ∧ 3*y ≤ max t (mixedLevel q)-q ∧ seedT-q ≤ 6*y ∧
      2*q ≤ mixedLevel q-q := by
  unfold seedD seedT mixedLevel kappa; grind

end Sub370RoughChowla1Plus1
