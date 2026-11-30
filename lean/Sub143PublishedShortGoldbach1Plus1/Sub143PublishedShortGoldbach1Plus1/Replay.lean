import Sub143PublishedShortGoldbach1Plus1.Columns0
import Sub143PublishedShortGoldbach1Plus1.Columns1
import Sub143PublishedShortGoldbach1Plus1.Columns2
import Sub143PublishedShortGoldbach1Plus1.Columns3
import Sub143PublishedShortGoldbach1Plus1.Columns4
import Sub143PublishedShortGoldbach1Plus1.Columns5
import Sub143PublishedShortGoldbach1Plus1.Columns6
import Sub143PublishedShortGoldbach1Plus1.Columns7

namespace Sub143PublishedShortGoldbach1Plus1.Cert

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def entries : List (Sigma Entry) := [⟨34,entry34⟩, ⟨35,entry35⟩, ⟨36,entry36⟩, ⟨37,entry37⟩, ⟨38,entry38⟩, ⟨39,entry39⟩, ⟨40,entry40⟩, ⟨41,entry41⟩, ⟨42,entry42⟩, ⟨43,entry43⟩, ⟨44,entry44⟩, ⟨45,entry45⟩, ⟨46,entry46⟩, ⟨47,entry47⟩, ⟨48,entry48⟩, ⟨49,entry49⟩, ⟨50,entry50⟩, ⟨51,entry51⟩, ⟨52,entry52⟩, ⟨53,entry53⟩, ⟨54,entry54⟩, ⟨55,entry55⟩, ⟨56,entry56⟩, ⟨57,entry57⟩, ⟨58,entry58⟩, ⟨59,entry59⟩, ⟨60,entry60⟩, ⟨61,entry61⟩, ⟨62,entry62⟩, ⟨63,entry63⟩, ⟨64,entry64⟩, ⟨65,entry65⟩, ⟨66,entry66⟩, ⟨67,entry67⟩, ⟨68,entry68⟩, ⟨69,entry69⟩, ⟨70,entry70⟩, ⟨71,entry71⟩, ⟨72,entry72⟩, ⟨73,entry73⟩, ⟨74,entry74⟩, ⟨75,entry75⟩, ⟨76,entry76⟩, ⟨77,entry77⟩, ⟨78,entry78⟩, ⟨79,entry79⟩, ⟨80,entry80⟩, ⟨81,entry81⟩, ⟨82,entry82⟩, ⟨83,entry83⟩, ⟨84,entry84⟩, ⟨85,entry85⟩, ⟨86,entry86⟩, ⟨87,entry87⟩, ⟨88,entry88⟩, ⟨89,entry89⟩, ⟨90,entry90⟩, ⟨91,entry91⟩, ⟨92,entry92⟩, ⟨93,entry93⟩, ⟨94,entry94⟩, ⟨95,entry95⟩, ⟨96,entry96⟩, ⟨97,entry97⟩, ⟨98,entry98⟩, ⟨99,entry99⟩, ⟨100,entry100⟩, ⟨101,entry101⟩, ⟨102,entry102⟩, ⟨103,entry103⟩, ⟨104,entry104⟩, ⟨105,entry105⟩, ⟨106,entry106⟩, ⟨107,entry107⟩, ⟨108,entry108⟩, ⟨109,entry109⟩, ⟨110,entry110⟩, ⟨111,entry111⟩, ⟨112,entry112⟩, ⟨113,entry113⟩, ⟨114,entry114⟩, ⟨115,entry115⟩, ⟨116,entry116⟩, ⟨117,entry117⟩, ⟨118,entry118⟩, ⟨119,entry119⟩, ⟨120,entry120⟩, ⟨121,entry121⟩, ⟨122,entry122⟩, ⟨123,entry123⟩, ⟨124,entry124⟩, ⟨125,entry125⟩, ⟨126,entry126⟩, ⟨127,entry127⟩]

def upperUnits := (entries.map (fun e => e.2.upper)).sum

def lowerUnits := (entries.map (fun e => e.2.lower)).sum

theorem complete_replay : entries.map Sigma.fst = List.range' 34 94 ∧
    upperUnits = 944191237 ∧ lowerUnits = 1014980743 ∧ upperUnits < 990000000 ∧
    1000000000 < lowerUnits := by decide +kernel

end Sub143PublishedShortGoldbach1Plus1.Cert
