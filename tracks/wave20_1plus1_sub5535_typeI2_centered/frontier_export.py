"""Specialize the same leaf-pricing definitions to the sharper parameter set."""
import certificate_data as c
from pathlib import Path

def body(text):
    return '\n'.join(x for x in text.splitlines() if not x.startswith('import ')).strip()+'\n'

def sources(d):
    name=c.NAME
    header=lambda *mods: ''.join('import '+name+'.'+m+'\n' for m in mods)+'\n'
    def base(f):return (c.LEAN/(f+'.lean')).read_text()
    def ns(x):return x.replace('namespace Grid\n','namespace Frontier\n').replace('end Grid\n','end Frontier\n').replace('namespace AN3Sieve.Grid','namespace AN3Sieve.Frontier').replace('end AN3Sieve.Grid','end AN3Sieve.Frontier')
    data_space='AN3FrontierData'
    catalog=body(c.grid_inputs(d['catalogues'])).replace('namespace AN3Data','namespace '+data_space+'\nopen AN3Data').replace('end AN3Data','end '+data_space)
    grid=ns(body(base('Grid'))).replace('AN3Data.',data_space+'.')
    constants=(f'namespace {data_space}\ndef numerator : Nat := {d["numerator"]}\n'
               f'def mesh : Nat := {d["mesh"]}\nend {data_space}\n'
               f'namespace AN3Sieve.Frontier\ndef scale : Nat := 60000\ndef window := {data_space}.numerator\n'
               f'def z : Nat := {d["cutoff"]}\ndef gammaStart : Nat := {d["gamma"][0]}\n'
               f'def gammaEnd : Nat := {d["gamma"][1]}\ndef recoveryThreshold : Nat := {d["threshold"]}\n'
               'end AN3Sieve.Frontier\n')
    gfile=header('Envelope','CatalogCore')+constants+catalog+grid+ns(body(base('Decode')))
    tfile=header('FrontierGrid')+ns(body(c.tile_inputs(d['tiles'])))
    minor=body(base('Minorant')).replace('namespace AN3Sieve\n','namespace AN3Sieve.FrontierMinorant\nopen AN3Sieve\n')
    minor=minor.replace('end AN3Sieve\n','end AN3Sieve.FrontierMinorant\n').replace('Grid.','AN3Sieve.Frontier.')
    price=d['root_charge']
    ledger=f'''set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace AN3Sieve.Frontier
def rootCharge : Nat := (blocks.map charges).sum

def checkAllChunks : Nat → Nat → List (List Tile) → Bool
  | cursor, remaining, [] => cursor==rootWidth*rootWidth && 0<remaining
  | cursor, remaining, group::rest =>
    checkTiles cursor group && charges group≤remaining &&
    checkAllChunks (cursor+span group) (remaining-charges group) rest

theorem check_sound {{cursor remaining : Nat}} {{bs : List (List Tile)}}
    (ok : checkAllChunks cursor remaining bs=true) : (bs.map charges).sum<remaining := by
  induction bs generalizing cursor remaining with
  | nil => simpa [checkAllChunks] using (Bool.and_eq_true_iff.mp ok).2
  | cons g gs ih =>
    simp only [checkAllChunks,Bool.and_eq_true,decide_eq_true_eq] at ok
    have tail := ih ok.2
    simp only [List.map_cons,List.sum_cons]
    omega

theorem cert_ok : checkAllChunks 0 unit blocks=true := rfl
theorem root_exact : rootCharge={price} := rfl
theorem root_less : rootCharge<1000000000000 := check_sound cert_ok
theorem cutoff_edge (s : Nat) : z+scale<2*s ↔ 33109≤s := by
  change 6216+60000<2*s ↔ 33109≤s
  omega

def fullReplay := blocks.all (fun group => group.all Tile.good)
theorem repriced_root (ok : fullReplay=true) : totalBlocks blocks=some rootCharge :=
  totalBlocks_checked ok
theorem sample_tile_price : tile0.reprice=some 23519429 := rfl
theorem fullReplay_sound (h : fullReplay=true) {{b : List Tile}} (hb : b∈blocks)
    {{t : Tile}} (ht : t∈b) : ∃ plan, t.plan=some plan ∧ cost t.a t.b t.width plan=some t.charge := by
  apply Tile.good_sound
  exact List.all_eq_true.mp (List.all_eq_true.mp h b hb) t ht
end AN3Sieve.Frontier
'''
    ph=body(base('Physical'))
    start=ph.index('theorem physical_minorant')
    stop=ph.index('/-- Finite centered',start)
    point=ph[start:stop].replace('weight_le_prime','FrontierMinorant.weight_le_prime').replace('weight x','FrontierMinorant.weight x')
    end=f'''namespace AN3FrontierTransfer
open AN3Transfer AN3Sieve Std Lean.Grind
attribute [local instance] Semiring.natCast Ring.intCast
variable {{K : Type}} [Field K] [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]
def physical (x : Nat) (mult : K) (n : Nat) := mult*((FrontierMinorant.weight x n : Int):K)
def coefficient : K := (((Frontier.unit-Frontier.rootCharge : Nat):K)/(((2:Nat):K)*(Frontier.unit:K)))
theorem coefficient_positive : 0<(coefficient:K) := by
  unfold coefficient
  rw [Field.div_eq_mul_inv]
  exact OrderedRing.mul_pos (OrderedRing.pos_natCast_of_pos (R:=K) _ (Nat.sub_pos_of_lt Frontier.root_less))
    (Field.IsOrdered.inv_pos_iff.mpr (OrderedRing.mul_pos
      (OrderedRing.pos_natCast_of_pos (R:=K) 2 (by decide))
      (OrderedRing.pos_natCast_of_pos (R:=K) Frontier.unit (by decide))))
'''+point+'''theorem centered_power_windows {n d : Nat}
    (estimates : measuredAt AN3FrontierData.numerator 60000 n d (coefficient:K) physical) :
    centeredAt AN3FrontierData.numerator 60000 n d :=
  almost_all_from_measured_at (Std.le_of_lt coefficient_positive) estimates
    (fun _ _ height mult w nn floorBound q hq => physical_minorant height q mult w nn (floorBound q hq))
end AN3FrontierTransfer
'''
    ffile=header('FrontierData','PowerWindows')+'import Init.Data.Nat.Sqrt.Lemmas\n\n'+ledger+'\n'+minor+'\n'+end
    return {'FrontierGrid.lean':gfile,'FrontierData.lean':tfile,'Frontier.lean':ffile}
