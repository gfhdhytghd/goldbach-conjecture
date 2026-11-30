import Sub550CenteredGoldbach1Plus1.LargeValueTransfer
import Sub550CenteredGoldbach1Plus1.Obstruction
import Sub550CenteredGoldbach1Plus1.Quadrature
import Sub550CenteredGoldbach1Plus1.OrderedPairs
import Sub550CenteredGoldbach1Plus1.Diagnostic.Certificate
import Sub550CenteredGoldbach1Plus1.Preprint.Transfer
import Sub550CenteredGoldbach1Plus1.Published.Transfer

namespace AO2.Published
open Std Lean.Grind AO2Transfer
attribute [local instance] Semiring.natCast Ring.intCast
variable {K : Type} [Field K] [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]

theorem finite_certificate :
    cost z z rootWidth Certificate.grid.plan=some Certificate.grid.value ∧ Certificate.grid.value<unit ∧
    AO2.Profile.StationarySound near nsOK ∧ AO2.Profile.StationarySound near nmOK ∧
    AO2.Profile.StationarySound far hsOK ∧ AO2.Profile.StationarySound far hmOK :=
  ⟨Certificate.root_repriced,Certificate.root_less,AO2.Profile.stationary_sound nsOK_sound,
   AO2.Profile.stationary_sound nmOK_sound,AO2.Profile.stationary_sound hsOK_sound,
   AO2.Profile.stationary_sound hmOK_sound⟩

theorem supplemental_disjoint {a b : DeepBox} (ok : separated a b=true) (word : List Nat) :
    ¬(AO2.Intervals.inBox Box.lo Box.hi a.inner word ∧ AO2.Intervals.inBox Box.lo Box.hi b.inner word) :=
  fun h => AO2.Intervals.disjoint_of_separated Box.lo Box.hi a.inner b.inner ok word h.1 h.2

theorem ordered_power_windows {n d : Nat}
    (estimates : measuredAt window scale n d (modelCoefficient:K) physical) : orderedAt window scale n d :=
  ordered_of_centered (centered_power_windows estimates)

theorem endpoint_ordered_counts (estimates : measuredAt window scale window scale (modelCoefficient:K) physical) :
    orderedEndpoint window scale :=
  endpoint_of_ordered (by decide +kernel) (by decide +kernel) (ordered_power_windows estimates)

theorem certified_ordered_power_windows {n d : Nat}
    (estimates : measuredAt window scale n d (modelCoefficient:K) physical) :
    cost z z rootWidth Certificate.grid.plan=some Certificate.grid.value ∧ Certificate.grid.value<unit ∧
    AO2.Profile.StationarySound near nsOK ∧ AO2.Profile.StationarySound near nmOK ∧
    AO2.Profile.StationarySound far hsOK ∧ AO2.Profile.StationarySound far hmOK ∧
    orderedAt window scale n d := by
  obtain ⟨priced,below,ns,nm,hs,hm⟩ := finite_certificate
  exact ⟨priced,below,ns,nm,hs,hm,ordered_power_windows estimates⟩

end AO2.Published

namespace AO2.Preprint
open Std Lean.Grind AO2Transfer
attribute [local instance] Semiring.natCast Ring.intCast
variable {K : Type} [Field K] [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]

theorem finite_certificate :
    cost z z rootWidth Certificate.grid.plan=some Certificate.grid.value ∧ Certificate.grid.value<unit ∧
    AO2.Profile.StationarySound near nsOK ∧ AO2.Profile.StationarySound near nmOK ∧
    AO2.Profile.StationarySound far hsOK ∧ AO2.Profile.StationarySound far hmOK :=
  ⟨Certificate.root_repriced,Certificate.root_less,AO2.Profile.stationary_sound nsOK_sound,
   AO2.Profile.stationary_sound nmOK_sound,AO2.Profile.stationary_sound hsOK_sound,
   AO2.Profile.stationary_sound hmOK_sound⟩

theorem supplemental_disjoint {a b : DeepBox} (ok : separated a b=true) (word : List Nat) :
    ¬(AO2.Intervals.inBox Box.lo Box.hi a.inner word ∧ AO2.Intervals.inBox Box.lo Box.hi b.inner word) :=
  fun h => AO2.Intervals.disjoint_of_separated Box.lo Box.hi a.inner b.inner ok word h.1 h.2

theorem ordered_power_windows {n d : Nat}
    (estimates : measuredAt window scale n d (modelCoefficient:K) physical) : orderedAt window scale n d :=
  ordered_of_centered (centered_power_windows estimates)

theorem endpoint_ordered_counts (estimates : measuredAt window scale window scale (modelCoefficient:K) physical) :
    orderedEndpoint window scale :=
  endpoint_of_ordered (by decide +kernel) (by decide +kernel) (ordered_power_windows estimates)

theorem ordered_landmarks {n d : Nat} (estimates : measuredAt window scale n d (modelCoefficient:K) physical) :
    orderedAt 33030 scale n d ∧ orderedAt 33059 scale n d ∧ orderedAt 33090 scale n d := by
  have result := ordered_power_windows estimates
  exact ⟨ordered_higher (by decide) result,ordered_higher (by decide) result,
         ordered_higher (by decide) result⟩

theorem certified_ordered_power_windows {n d : Nat}
    (estimates : measuredAt window scale n d (modelCoefficient:K) physical) :
    cost z z rootWidth Certificate.grid.plan=some Certificate.grid.value ∧ Certificate.grid.value<unit ∧
    AO2.Profile.StationarySound near nsOK ∧ AO2.Profile.StationarySound near nmOK ∧
    AO2.Profile.StationarySound far hsOK ∧ AO2.Profile.StationarySound far hmOK ∧
    orderedAt window scale n d := by
  obtain ⟨priced,below,ns,nm,hs,hm⟩ := finite_certificate
  exact ⟨priced,below,ns,nm,hs,hm,ordered_power_windows estimates⟩

end AO2.Preprint

namespace AO2.Diagnostic

theorem supplemental_disjoint {a b : DeepBox} (ok : separated a b=true) (word : List Nat) :
    ¬(AO2.Intervals.inBox Box.lo Box.hi a.inner word ∧ AO2.Intervals.inBox Box.lo Box.hi b.inner word) :=
  fun h => AO2.Intervals.disjoint_of_separated Box.lo Box.hi a.inner b.inner ok word h.1 h.2

theorem certified_excess :
    cost z z rootWidth Certificate.grid.plan=some Certificate.grid.value ∧ unit<Certificate.grid.value ∧
    AO2.Profile.StationarySound near nsOK ∧ AO2.Profile.StationarySound near nmOK ∧
    AO2.Profile.StationarySound far hsOK ∧ AO2.Profile.StationarySound far hmOK :=
  ⟨Certificate.root_repriced,Certificate.root_exceeds,AO2.Profile.stationary_sound nsOK_sound,
   AO2.Profile.stationary_sound nmOK_sound,AO2.Profile.stationary_sound hsOK_sound,
   AO2.Profile.stationary_sound hmOK_sound⟩

theorem necessary_saving (saving : Nat) :
    Certificate.grid.value-saving<unit ↔ 32510089691≤saving := by
  rw [Certificate.root_exact]
  unfold unit
  omega

end AO2.Diagnostic
