import Sub38PubSub370RoughChowla1Plus1.Budgets
import Sub38PubSub370RoughChowla1Plus1.Lift

namespace Sub38PubSub370RoughChowla1Plus1

set_option maxRecDepth 65536
set_option maxHeartbeats 12000000


structure Credit where
  cap : Rat
  seed : Rat
  doubleUpper : Rat
  swapped : Rat
  beyond : Rat

def Credit.total (x : Credit) := x.seed+x.doubleUpper+x.swapped+x.beyond

def publishedCredits : List Credit := [
  ⟨27/49, 22803/20000000, 104927/25000000, 110481/50000000, 0⟩,
  ⟨3/5, 0, 0, 0, 0⟩]

def publishedRows : List (Rat × Rat) := [
  (27/49,8669361/2500000),
  (57/100,34649417/10000000),
  (143/250,34619009/10000000),
  (287/500,34578431/10000000),
  (72/125,34527743/10000000),
  (289/500,17233499/5000000),
  (29/50,429953/125000),
  (291/500,17157751/5000000),
  (73/125,3422481/1000000),
  (293/500,2132761/625000),
  (147/250,6802721/2000000)]

def preprintCredits : List Credit := [
  ⟨139/250, 129037/50000000, 1740587/100000000, 11/781250, 3561343129849/50000000000000000000⟩,
  ⟨14/25, 232973/100000000, 20903/1250000, 11/781250, 3561343129849/50000000000000000000⟩,
  ⟨141/250, 49319/25000000, 190749/12500000, 11/781250, 3561343129849/50000000000000000000⟩,
  ⟨71/125, 148399/100000000, 1275723/100000000, 11/781250, 3561343129849/50000000000000000000⟩,
  ⟨143/250, 22097/25000000, 183979/20000000, 11/781250, 3561343129849/50000000000000000000⟩,
  ⟨72/125, 17503/50000000, 242029/50000000, 11/781250, 3561343129849/50000000000000000000⟩,
  ⟨29/50, 5249/100000000, 50573/50000000, 11/781250, 3561343129849/50000000000000000000⟩,
  ⟨73/125, 0, 0, 11/781250, 3561343129849/50000000000000000000⟩,
  ⟨59/100, 0, 0, 11/781250, 3561343129849/50000000000000000000⟩,
  ⟨299/500, 0, 0, 0, 0⟩]

def preprintRows : List (Rat × Rat) := [
  (249/448, 8547567/2500000),
  (139/250, 267108/78125),
  (14/25, 17093121/5000000),
  (141/250, 3418209/1000000),
  (71/125, 4272193/1250000),
  (143/250, 34170133/10000000),
  (72/125, 1067291/312500),
  (579/1000, 6826607/2000000),
  (29/50, 34110023/10000000),
  (581/1000, 1065511/312500),
  (291/500, 34070713/10000000),
  (583/1000, 8510929/2500000),
  (73/125, 3401533/1000000),
  (117/200, 33985527/10000000),
  (293/500, 33954277/10000000),
  (587/1000, 33921551/10000000),
  (147/250, 33887319/10000000),
  (589/1000, 33851553/10000000),
  (59/100, 33814223/10000000),
  (591/1000, 33775441/10000000),
  (74/125, 2108431/625000),
  (593/1000, 33692697/10000000),
  (297/500, 33648777/10000000),
  (119/200, 8400557/2500000),
  (149/250, 16776343/5000000),
  (597/1000, 33500153/10000000)]


def validRow (publicInput : Bool) (credits : List Credit) (r : Rat × Rat) : Bool :=
  credits.any fun k => decide
    (r.1 ≤ k.cap ∧ 2/r.1-onePin r.1 publicInput-k.total ≤ r.2 ∧ 3 ≤ r.2 ∧ r.2 ≤ 4)

theorem published_charges : publishedRows.all (validRow true publishedCredits) := by decide +kernel

theorem preprint_charges : preprintRows.all (validRow false preprintCredits) := by decide +kernel

def publishedUniform : List (Rat × Shape) := [(1/2,.constant publishedRows.head!.2)]

def leftCut (t : Rat) := (5*t-2+kappa)/3

def risingSteps (lower : Rat → Rat) : List (Rat × Rat) → List (Rat × Shape)
  | (_,c)::(t,d)::rest => (lower t,.constant c)::risingSteps lower ((t,d)::rest)
  | _ => []

def preprint : List (Rat × Shape) :=
  risingSteps (fun t => max (1/3) (leftCut t)) preprintRows ++ (preprintRows.tail.reverse.map fun (t,c) => (1-t,.constant c))
    ++ [(1/2,.constant preprintRows.head!.2)]

def published : List (Rat × Shape) :=
  risingSteps directPublicLeft publishedRows ++
    (publishedRows.tail.reverse.map fun (t,c) => (1-t,.constant c)) ++
    [(1/2,.constant publishedRows.head!.2)]

theorem published_direct_rows_have_range : publishedRows.tail.all (fun (t,_) => decide
    (27/49 ≤ t ∧ t ≤ 3/5 ∧ directPublicLeft t ≤ 1-t)) := by decide +kernel

theorem direct_rows_have_range : preprintRows.all (fun (t,_) => decide
    (249/448 ≤ t ∧ t ≤ 153/256 ∧ leftCut t ≤ 1-t)) := by decide +kernel


end Sub38PubSub370RoughChowla1Plus1
