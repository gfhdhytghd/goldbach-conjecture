import Sub5535TypeI2Centered1Plus1.TileData
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace AN3Sieve.Grid.Certificate
open AN3Sieve.Grid

def rootCharge : Nat := (blocks.map charges).sum

def footprints : Nat → List (List Tile) → Bool
  | cursor, [] => cursor==rootWidth*rootWidth
  | cursor, b::bs => checkTiles cursor b && footprints (cursor+span b) bs

def budgetWalk : Nat → List (List Tile) → Bool
  | remaining, [] => 0<remaining
  | remaining, group::rest =>
    charges group≤remaining && budgetWalk (remaining-charges group) rest

theorem budgetWalk_sound {remaining : Nat} {bs : List (List Tile)}
    (h : budgetWalk remaining bs=true) : (bs.map charges).sum<remaining := by
  induction bs generalizing remaining with
  | nil => simpa [budgetWalk] using h
  | cons g gs ih =>
    simp only [budgetWalk,Bool.and_eq_true,decide_eq_true_eq] at h
    have tail := ih h.2
    simp only [List.map_cons,List.sum_cons]
    omega

def wellFormed := blocks.all (fun b => b.all (fun t => t.plan.isSome))

def checkAllChunks : Bool := footprints 0 blocks && wellFormed && budgetWalk unit blocks

theorem cert_ok : checkAllChunks=true := rfl

theorem charge_sound {v : Nat} (eq : rootCharge=v) (h : checkAllChunks=true) : v<unit := by
  exact eq ▸ budgetWalk_sound (Bool.and_eq_true_iff.mp h).2

theorem root_exact : rootCharge=967291186280 := rfl

theorem root_less : rootCharge<1000000000000 := charge_sound rfl cert_ok

/-- A full independent executable replay checks the rule tags and prices in each tile. -/
def fullReplay : Bool := blocks.all (fun group => group.all Tile.good)

theorem repriced_root (h : fullReplay=true) : totalBlocks blocks=some rootCharge :=
  totalBlocks_checked h

theorem sample_tile_price : tile2.reprice=some 50243335 := rfl

theorem fullReplay_sound (h : fullReplay=true) {b : List Tile} (hb : b∈blocks)
    {t : Tile} (ht : t∈b) : ∃ plan, t.plan=some plan ∧ cost t.a t.b t.width plan=some t.charge := by
  apply Tile.good_sound
  exact List.all_eq_true.mp (List.all_eq_true.mp h b hb) t ht

end AN3Sieve.Grid.Certificate
