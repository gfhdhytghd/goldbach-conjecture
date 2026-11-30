import Sub550CenteredGoldbach1Plus1.Profile
namespace AO2.Diagnostic
open AO2.Profile
def scale : Nat := 60000
def window : Nat := 33000
def z : Nat := 5999
def gammaStart : Nat := 10860
def gammaEnd : Nat := 14880
def recoveryThreshold : Nat := 2500000
def near : Params := ⟨27002,false,true,120,120⟩
def far : Params := ⟨27008,true,true,45,40⟩
end AO2.Diagnostic
