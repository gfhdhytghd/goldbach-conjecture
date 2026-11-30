import Sub55CenteredGoldbach1Plus1.Profiles.P00
import Sub55CenteredGoldbach1Plus1.Profiles.P01
import Sub55CenteredGoldbach1Plus1.Profiles.P02
import Sub55CenteredGoldbach1Plus1.Profiles.P03
import Sub55CenteredGoldbach1Plus1.Profiles.P04
import Sub55CenteredGoldbach1Plus1.Profiles.P05
import Sub55CenteredGoldbach1Plus1.Profiles.P06
import Sub55CenteredGoldbach1Plus1.Profiles.P07
import Sub55CenteredGoldbach1Plus1.Profiles.P08
import Sub55CenteredGoldbach1Plus1.Profiles.P09
import Sub55CenteredGoldbach1Plus1.Profiles.P10
import Sub55CenteredGoldbach1Plus1.Profiles.P11
import Sub55CenteredGoldbach1Plus1.Profiles.P12
import Sub55CenteredGoldbach1Plus1.Profiles.P13
import Sub55CenteredGoldbach1Plus1.Profiles.P14
import Sub55CenteredGoldbach1Plus1.Profiles.P15
import Sub55CenteredGoldbach1Plus1.Profiles.P16
import Sub55CenteredGoldbach1Plus1.Profiles.P17
import Sub55CenteredGoldbach1Plus1.Profiles.P18
import Sub55CenteredGoldbach1Plus1.Profiles.P19
import Sub55CenteredGoldbach1Plus1.Profiles.P20
import Sub55CenteredGoldbach1Plus1.Profiles.P21
import Sub55CenteredGoldbach1Plus1.Profiles.P22
import Sub55CenteredGoldbach1Plus1.Profiles.P23
import Sub55CenteredGoldbach1Plus1.Profiles.P24
import Sub55CenteredGoldbach1Plus1.Profiles.P25
import Sub55CenteredGoldbach1Plus1.Profiles.P26
import Sub55CenteredGoldbach1Plus1.Profiles.P27

namespace Sub55CenteredGoldbach1Plus1.Levels
set_option maxHeartbeats 0
set_option maxRecDepth 20000

def checkBlocks : Prop := (∀ j : Fin 48, rowOK (20*(0+j.val)) time bands 0 (vectors[0+j.val]!) = true) ∧ (∀ j : Fin 48, rowOK (20*(48+j.val)) time bands 0 (vectors[48+j.val]!) = true) ∧ (∀ j : Fin 48, rowOK (20*(96+j.val)) time bands 0 (vectors[96+j.val]!) = true) ∧ (∀ j : Fin 48, rowOK (20*(144+j.val)) time bands 0 (vectors[144+j.val]!) = true) ∧ (∀ j : Fin 48, rowOK (20*(192+j.val)) time bands 0 (vectors[192+j.val]!) = true) ∧ (∀ j : Fin 48, rowOK (20*(240+j.val)) time bands 0 (vectors[240+j.val]!) = true) ∧ (∀ j : Fin 48, rowOK (20*(288+j.val)) time bands 0 (vectors[288+j.val]!) = true) ∧ (∀ j : Fin 48, rowOK (20*(336+j.val)) time bands 0 (vectors[336+j.val]!) = true) ∧ (∀ j : Fin 48, rowOK (20*(384+j.val)) time bands 0 (vectors[384+j.val]!) = true) ∧ (∀ j : Fin 48, rowOK (20*(432+j.val)) time bands 0 (vectors[432+j.val]!) = true) ∧ (∀ j : Fin 48, rowOK (20*(480+j.val)) time bands 0 (vectors[480+j.val]!) = true) ∧ (∀ j : Fin 48, rowOK (20*(528+j.val)) time bands 0 (vectors[528+j.val]!) = true) ∧ (∀ j : Fin 48, rowOK (20*(576+j.val)) time bands 0 (vectors[576+j.val]!) = true) ∧ (∀ j : Fin 48, rowOK (20*(624+j.val)) time bands 0 (vectors[624+j.val]!) = true) ∧ (∀ j : Fin 48, rowOK (20*(672+j.val)) time bands 0 (vectors[672+j.val]!) = true) ∧ (∀ j : Fin 48, rowOK (20*(720+j.val)) time bands 0 (vectors[720+j.val]!) = true) ∧ (∀ j : Fin 48, rowOK (20*(768+j.val)) time bands 0 (vectors[768+j.val]!) = true) ∧ (∀ j : Fin 48, rowOK (20*(816+j.val)) time bands 0 (vectors[816+j.val]!) = true) ∧ (∀ j : Fin 48, rowOK (20*(864+j.val)) time bands 0 (vectors[864+j.val]!) = true) ∧ (∀ j : Fin 48, rowOK (20*(912+j.val)) time bands 0 (vectors[912+j.val]!) = true) ∧ (∀ j : Fin 48, rowOK (20*(960+j.val)) time bands 0 (vectors[960+j.val]!) = true) ∧ (∀ j : Fin 48, rowOK (20*(1008+j.val)) time bands 0 (vectors[1008+j.val]!) = true) ∧ (∀ j : Fin 48, rowOK (20*(1056+j.val)) time bands 0 (vectors[1056+j.val]!) = true) ∧ (∀ j : Fin 48, rowOK (20*(1104+j.val)) time bands 0 (vectors[1104+j.val]!) = true) ∧ (∀ j : Fin 48, rowOK (20*(1152+j.val)) time bands 0 (vectors[1152+j.val]!) = true) ∧ (∀ j : Fin 48, rowOK (20*(1200+j.val)) time bands 0 (vectors[1200+j.val]!) = true) ∧ (∀ j : Fin 48, rowOK (20*(1248+j.val)) time bands 0 (vectors[1248+j.val]!) = true) ∧ (∀ j : Fin 43, rowOK (20*(1296+j.val)) time bands 0 (vectors[1296+j.val]!) = true)
theorem all_profile_blocks : checkBlocks := ⟨p0,p48,p96,p144,p192,p240,p288,p336,p384,p432,p480,p528,p576,p624,p672,p720,p768,p816,p864,p912,p960,p1008,p1056,p1104,p1152,p1200,p1248,p1296⟩

end Sub55CenteredGoldbach1Plus1.Levels
