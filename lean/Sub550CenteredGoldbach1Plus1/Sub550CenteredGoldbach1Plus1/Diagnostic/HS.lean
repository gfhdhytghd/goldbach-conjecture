import Sub550CenteredGoldbach1Plus1.Diagnostic.Rows.HS0000
import Sub550CenteredGoldbach1Plus1.Diagnostic.Rows.HS0001
import Sub550CenteredGoldbach1Plus1.Diagnostic.Rows.HS0002
import Sub550CenteredGoldbach1Plus1.Diagnostic.Rows.HS0003
import Sub550CenteredGoldbach1Plus1.Diagnostic.Rows.HS0004
import Sub550CenteredGoldbach1Plus1.Diagnostic.Rows.HS0005
import Sub550CenteredGoldbach1Plus1.Diagnostic.Rows.HS0006
import Sub550CenteredGoldbach1Plus1.Diagnostic.Rows.HS0007
import Sub550CenteredGoldbach1Plus1.Diagnostic.Rows.HS0008
import Sub550CenteredGoldbach1Plus1.Diagnostic.Rows.HS0009
import Sub550CenteredGoldbach1Plus1.Diagnostic.Rows.HS0010
import Sub550CenteredGoldbach1Plus1.Diagnostic.Rows.HS0011
import Sub550CenteredGoldbach1Plus1.Diagnostic.Rows.HS0012
import Sub550CenteredGoldbach1Plus1.Diagnostic.Rows.HS0013
import Sub550CenteredGoldbach1Plus1.Diagnostic.Rows.HS0014
import Sub550CenteredGoldbach1Plus1.Diagnostic.Rows.HS0015
import Sub550CenteredGoldbach1Plus1.Diagnostic.Rows.HS0016
import Sub550CenteredGoldbach1Plus1.Diagnostic.Rows.HS0017
import Sub550CenteredGoldbach1Plus1.Diagnostic.Rows.HS0018
import Sub550CenteredGoldbach1Plus1.Diagnostic.Rows.HS0019
import Sub550CenteredGoldbach1Plus1.Diagnostic.Rows.HS0020
import Sub550CenteredGoldbach1Plus1.Diagnostic.Rows.HS0021
import Sub550CenteredGoldbach1Plus1.Dispatch
namespace AO2.Diagnostic
open AO2.Profile
set_option maxRecDepth 100000
set_option maxHeartbeats 0
noncomputable def hsPick3b0 (_x0 _x1 _x2 : Nat) : Entry far := (if _x0<7150 then hsE0 else hsE1)
noncomputable def hsPick3b1 (_x0 _x1 _x2 : Nat) : Entry far := (if _x0<7950 then hsE5 else hsE6)
noncomputable def hsPick3b2 (_x0 _x1 _x2 : Nat) : Entry far := (if _x1<22375 then hsE7 else hsE8)
noncomputable def hsPick3b3 (_x0 _x1 _x2 : Nat) : Entry far := (if _x0<7650 then (if _x0<7525 then (if _x0<7450 then hsPick3b0 _x0 _x1 _x2 else hsE1) else (if _x1<22525 then hsE2 else hsE3)) else (if _x1<22175 then (if _x1<22050 then hsE4 else hsPick3b1 _x0 _x1 _x2) else (if _x1<22400 then hsPick3b2 _x0 _x1 _x2 else hsE9)))
noncomputable def hsPick3b4 (_x0 _x1 _x2 : Nat) : Entry far := (if _x1<21625 then hsE12 else hsE13)
noncomputable def hsPick3b5 (_x0 _x1 _x2 : Nat) : Entry far := (if _x0<12825 then hsE14 else hsE15)
noncomputable def hsPick3b6 (_x0 _x1 _x2 : Nat) : Entry far := (if _x1<17100 then hsE16 else hsE17)
noncomputable def hsPick3b7 (_x0 _x1 _x2 : Nat) : Entry far := (if _x1<17425 then hsE19 else hsE20)
noncomputable def hsPick3b8 (_x0 _x1 _x2 : Nat) : Entry far := (if _x0<13100 then (if _x0<13075 then hsE21 else hsE22) else hsE22)
noncomputable def hsPick3b9 (_x0 _x1 _x2 : Nat) : Entry far := (if _x0<13000 then (if _x0<8325 then (if _x1<21975 then hsE10 else hsE11) else (if _x0<8425 then hsPick3b4 _x0 _x1 _x2 else hsPick3b5 _x0 _x1 _x2)) else (if _x1<17275 then (if _x1<17150 then hsPick3b6 _x0 _x1 _x2 else hsE18) else (if _x1<17450 then hsPick3b7 _x0 _x1 _x2 else hsPick3b8 _x0 _x1 _x2)))
noncomputable def hsPick3b10 (_x0 _x1 _x2 : Nat) : Entry far := (if _x0<7600 then (if _x0<7550 then hsE23 else hsE24) else hsE24)
noncomputable def hsPick3b11 (_x0 _x1 _x2 : Nat) : Entry far := (if _x0<7775 then (if _x1<25150 then hsE25 else hsE24) else (if _x0<7800 then (if _x1<25150 then hsE25 else hsE24) else (if _x1<25150 then hsE25 else hsE24)))
noncomputable def hsPick3b12 (_x0 _x1 _x2 : Nat) : Entry far := (if _x0<7450 then (if _x0<7400 then hsE26 else (if _x1<25325 then hsE27 else hsE28)) else (if _x1<25300 then hsE29 else hsE30))
noncomputable def hsPick3b13 (_x0 _x1 _x2 : Nat) : Entry far := (if _x1<25275 then hsE31 else (if _x0<7575 then (if _x1<25325 then hsE32 else hsE33) else (if _x1<25325 then hsE32 else hsE33)))
noncomputable def hsPick3b14 (_x0 _x1 _x2 : Nat) : Entry far := (if _x1<25275 then hsE31 else (if _x0<7675 then (if _x1<25325 then hsE32 else hsE33) else (if _x1<25325 then hsE32 else hsE33)))
noncomputable def hsPick3b15 (_x0 _x1 _x2 : Nat) : Entry far := (if _x1<25275 then hsE31 else (if _x0<7775 then (if _x1<25325 then hsE32 else hsE33) else (if _x1<25325 then hsE32 else hsE33)))
noncomputable def hsPick3b16 (_x0 _x1 _x2 : Nat) : Entry far := (if _x1<25200 then (if _x1<25100 then (if _x0<8025 then hsPick3b3 _x0 _x1 _x2 else hsPick3b9 _x0 _x1 _x2) else (if _x0<7700 then hsPick3b10 _x0 _x1 _x2 else hsPick3b11 _x0 _x1 _x2)) else (if _x0<7625 then (if _x0<7525 then hsPick3b12 _x0 _x1 _x2 else hsPick3b13 _x0 _x1 _x2) else (if _x0<7725 then hsPick3b14 _x0 _x1 _x2 else hsPick3b15 _x0 _x1 _x2)))
noncomputable def hsPick3b17 (_x0 _x1 _x2 : Nat) : Entry far := (if _x0<7300 then (if _x1<25475 then (if _x0<7275 then hsE34 else hsE35) else (if _x0<7250 then hsE36 else hsE37)) else (if _x1<25450 then hsE38 else (if _x1<25475 then hsE35 else hsE39)))
noncomputable def hsPick3b18 (_x0 _x1 _x2 : Nat) : Entry far := (if _x0<7275 then hsE37 else hsE43)
noncomputable def hsPick3b19 (_x0 _x1 _x2 : Nat) : Entry far := (if _x0<7250 then (if _x0<7200 then hsE40 else (if _x1<25575 then hsE41 else hsE42)) else (if _x0<7300 then (if _x1<25575 then hsPick3b18 _x0 _x1 _x2 else hsE44) else (if _x1<25575 then hsE45 else hsE46)))
noncomputable def hsPick3b20 (_x0 _x1 _x2 : Nat) : Entry far := (if _x1<25450 then hsE49 else hsE50)
noncomputable def hsPick3b21 (_x0 _x1 _x2 : Nat) : Entry far := (if _x1<25450 then hsE53 else hsE54)
noncomputable def hsPick3b22 (_x0 _x1 _x2 : Nat) : Entry far := (if _x0<7425 then (if _x1<25425 then (if _x0<7375 then hsE26 else hsE47) else (if _x0<7375 then hsE48 else hsPick3b20 _x0 _x1 _x2)) else (if _x1<25425 then hsE51 else (if _x0<7450 then hsE52 else hsPick3b21 _x0 _x1 _x2)))
noncomputable def hsPick3b23 (_x0 _x1 _x2 : Nat) : Entry far := (if _x1<25575 then hsE56 else hsE57)
noncomputable def hsPick3b24 (_x0 _x1 _x2 : Nat) : Entry far := (if _x1<25575 then hsE61 else hsE62)
noncomputable def hsPick3b25 (_x0 _x1 _x2 : Nat) : Entry far := (if _x0<7425 then (if _x1<25550 then hsE55 else (if _x0<7375 then hsE55 else hsPick3b23 _x0 _x1 _x2)) else (if _x1<25550 then (if _x0<7450 then hsE58 else hsE59) else (if _x0<7450 then hsE60 else hsPick3b24 _x0 _x1 _x2)))
noncomputable def hsPick3b26 (_x0 _x1 _x2 : Nat) : Entry far := (if _x0<7550 then (if _x1<25425 then hsE63 else hsE64) else (if _x1<25425 then hsE63 else hsE64))
noncomputable def hsPick3b27 (_x0 _x1 _x2 : Nat) : Entry far := (if _x0<7550 then (if _x1<25550 then hsE65 else hsE66) else (if _x1<25550 then hsE65 else hsE66))
noncomputable def hsPick3b28 (_x0 _x1 _x2 : Nat) : Entry far := (if _x0<7700 then (if _x1<25425 then hsE63 else hsE64) else (if _x0<7750 then (if _x1<25425 then hsE63 else hsE64) else (if _x1<25400 then hsE63 else hsE67)))
noncomputable def hsPick3b29 (_x0 _x1 _x2 : Nat) : Entry far := (if _x0<7675 then (if _x1<25550 then hsE68 else hsE66) else (if _x1<25550 then hsE68 else hsE66))
noncomputable def hsPick3b30 (_x0 _x1 _x2 : Nat) : Entry far := (if _x0<7500 then (if _x0<7350 then (if _x1<25525 then hsPick3b17 _x0 _x1 _x2 else hsPick3b19 _x0 _x1 _x2) else (if _x1<25500 then hsPick3b22 _x0 _x1 _x2 else hsPick3b25 _x0 _x1 _x2)) else (if _x0<7625 then (if _x1<25500 then hsPick3b26 _x0 _x1 _x2 else hsPick3b27 _x0 _x1 _x2) else (if _x1<25475 then hsPick3b28 _x0 _x1 _x2 else hsPick3b29 _x0 _x1 _x2)))
noncomputable def hsPick3b31 (_x0 _x1 _x2 : Nat) : Entry far := (if _x0<7025 then hsE72 else hsE73)
noncomputable def hsPick3b32 (_x0 _x1 _x2 : Nat) : Entry far := (if _x0<7075 then hsE77 else hsE78)
noncomputable def hsPick3b33 (_x0 _x1 _x2 : Nat) : Entry far := (if _x0<7050 then (if _x0<7000 then (if _x0<6975 then hsE69 else hsE70) else (if _x1<25825 then hsE71 else hsPick3b31 _x0 _x1 _x2)) else (if _x1<25800 then (if _x1<25750 then hsE74 else hsE75) else (if _x1<25825 then hsE76 else hsPick3b32 _x0 _x1 _x2)))
noncomputable def hsPick3b34 (_x0 _x1 _x2 : Nat) : Entry far := (if _x1<25825 then hsE85 else (if _x0<7150 then hsE86 else hsE87))
noncomputable def hsPick3b35 (_x0 _x1 _x2 : Nat) : Entry far := (if _x1<25750 then (if _x1<25700 then (if _x0<7150 then hsE79 else hsE80) else (if _x0<7125 then hsE81 else hsE82)) else (if _x1<25800 then (if _x0<7125 then hsE83 else hsE84) else (if _x0<7125 then hsE85 else hsPick3b34 _x0 _x1 _x2)))
noncomputable def hsPick3b36 (_x0 _x1 _x2 : Nat) : Entry far := (if _x1<25950 then hsE94 else hsE95)
noncomputable def hsPick3b37 (_x0 _x1 _x2 : Nat) : Entry far := (if _x0<6950 then (if _x1<25950 then hsE88 else (if _x0<6900 then hsE89 else hsE90)) else (if _x1<25925 then (if _x0<6975 then hsE91 else hsE92) else (if _x0<6975 then hsE93 else hsPick3b36 _x0 _x1 _x2)))
noncomputable def hsPick3b38 (_x0 _x1 _x2 : Nat) : Entry far := (if _x1<25950 then hsE99 else hsE100)
noncomputable def hsPick3b39 (_x0 _x1 _x2 : Nat) : Entry far := (if _x1<25950 then hsE104 else hsE105)
noncomputable def hsPick3b40 (_x0 _x1 _x2 : Nat) : Entry far := (if _x0<7100 then (if _x1<25925 then (if _x0<7050 then hsE96 else hsE97) else (if _x0<7050 then hsE98 else hsPick3b38 _x0 _x1 _x2)) else (if _x1<25925 then (if _x0<7125 then hsE101 else hsE102) else (if _x0<7125 then hsE103 else hsPick3b39 _x0 _x1 _x2)))
noncomputable def hsPick3b41 (_x0 _x1 _x2 : Nat) : Entry far := (if _x1<25700 then (if _x0<7200 then hsE106 else (if _x1<25650 then hsE107 else hsE108)) else (if _x1<25750 then (if _x0<7200 then hsE82 else hsE109) else (if _x0<7200 then hsE110 else hsE111)))
noncomputable def hsPick3b42 (_x0 _x1 _x2 : Nat) : Entry far := (if _x1<25700 then (if _x0<7300 then (if _x1<25650 then hsE112 else hsE113) else (if _x1<25650 then hsE114 else hsE115)) else (if _x0<7300 then (if _x1<25750 then hsE116 else hsE117) else (if _x1<25750 then hsE118 else hsE119)))
noncomputable def hsPick3b43 (_x0 _x1 _x2 : Nat) : Entry far := (if _x0<7250 then (if _x1<25850 then (if _x0<7200 then hsE120 else hsE121) else (if _x0<7200 then hsE122 else hsE123)) else (if _x0<7300 then (if _x1<25850 then hsE124 else hsE125) else (if _x1<25850 then hsE126 else hsE127)))
noncomputable def hsPick3b44 (_x0 _x1 _x2 : Nat) : Entry far := (if _x0<7250 then (if _x1<25950 then (if _x0<7200 then hsE128 else hsE129) else (if _x0<7200 then hsE130 else hsE131)) else (if _x0<7300 then (if _x1<25950 then hsE132 else hsE133) else (if _x1<25950 then hsE134 else hsE135)))
noncomputable def hsPick3b45 (_x0 _x1 _x2 : Nat) : Entry far := (if _x0<7175 then (if _x1<25875 then (if _x0<7100 then hsPick3b33 _x0 _x1 _x2 else hsPick3b35 _x0 _x1 _x2) else (if _x0<7025 then hsPick3b37 _x0 _x1 _x2 else hsPick3b40 _x0 _x1 _x2)) else (if _x1<25800 then (if _x0<7250 then hsPick3b41 _x0 _x1 _x2 else hsPick3b42 _x0 _x1 _x2) else (if _x1<25900 then hsPick3b43 _x0 _x1 _x2 else hsPick3b44 _x0 _x1 _x2)))
noncomputable def hsPick3b46 (_x0 _x1 _x2 : Nat) : Entry far := (if _x1<25700 then (if _x0<7375 then hsE136 else (if _x1<25650 then hsE137 else hsE138)) else (if _x1<25750 then (if _x0<7375 then hsE139 else hsE140) else (if _x0<7375 then hsE141 else hsE142)))
noncomputable def hsPick3b47 (_x0 _x1 _x2 : Nat) : Entry far := (if _x1<25700 then (if _x0<7475 then (if _x1<25650 then hsE143 else hsE144) else (if _x1<25650 then hsE145 else hsE146)) else (if _x0<7475 then (if _x1<25750 then hsE147 else hsE148) else (if _x1<25750 then hsE149 else hsE150)))
noncomputable def hsPick3b48 (_x0 _x1 _x2 : Nat) : Entry far := (if _x0<7425 then (if _x1<25850 then (if _x0<7375 then hsE151 else hsE152) else (if _x0<7375 then hsE153 else hsE154)) else (if _x0<7475 then (if _x1<25850 then hsE155 else hsE156) else hsE157))
noncomputable def hsPick3b49 (_x0 _x1 _x2 : Nat) : Entry far := (if _x0<7425 then (if _x1<25950 then (if _x0<7375 then hsE158 else hsE159) else (if _x0<7375 then hsE160 else hsE161)) else (if _x0<7475 then (if _x1<25950 then hsE162 else hsE163) else (if _x1<25950 then hsE164 else hsE165)))
noncomputable def hsPick3b50 (_x0 _x1 _x2 : Nat) : Entry far := (if _x1<25700 then hsE166 else hsE167)
noncomputable def hsPick3b51 (_x0 _x1 _x2 : Nat) : Entry far := (if _x1<25675 then hsE166 else (if _x0<7650 then (if _x1<25725 then hsE168 else hsE167) else (if _x1<25700 then hsE146 else hsE167)))
noncomputable def hsPick3b52 (_x0 _x1 _x2 : Nat) : Entry far := (if _x1<25950 then hsE164 else hsE171)
noncomputable def hsPick3b53 (_x0 _x1 _x2 : Nat) : Entry far := (if _x1<25950 then hsE164 else hsE171)
noncomputable def hsPick3b54 (_x0 _x1 _x2 : Nat) : Entry far := (if _x0<7575 then (if _x1<25925 then hsE170 else hsE171) else (if _x1<25900 then hsE170 else (if _x0<7600 then hsPick3b52 _x0 _x1 _x2 else hsPick3b53 _x0 _x1 _x2)))
noncomputable def hsPick3b55 (_x0 _x1 _x2 : Nat) : Entry far := (if _x0<7525 then (if _x1<25800 then (if _x0<7425 then hsPick3b46 _x0 _x1 _x2 else hsPick3b47 _x0 _x1 _x2) else (if _x1<25900 then hsPick3b48 _x0 _x1 _x2 else hsPick3b49 _x0 _x1 _x2)) else (if _x1<25775 then (if _x0<7625 then hsPick3b50 _x0 _x1 _x2 else hsPick3b51 _x0 _x1 _x2) else (if _x1<25850 then hsE169 else hsPick3b54 _x0 _x1 _x2)))
noncomputable def hsPick3b56 (_x0 _x1 _x2 : Nat) : Entry far := (if _x0<6250 then (if _x1<26475 then (if _x1<26425 then hsE172 else hsE173) else (if _x1<26525 then hsE174 else hsE175)) else (if _x1<26475 then (if _x1<26400 then hsE172 else hsE176) else (if _x1<26525 then hsE177 else hsE178)))
noncomputable def hsPick3b57 (_x0 _x1 _x2 : Nat) : Entry far := (if _x1<26475 then (if _x0<6300 then (if _x1<26425 then hsE179 else hsE176) else (if _x1<26425 then hsE179 else hsE176)) else (if _x0<6325 then (if _x1<26525 then hsE177 else hsE178) else (if _x1<26525 then hsE177 else hsE178)))
noncomputable def hsPick3b58 (_x0 _x1 _x2 : Nat) : Entry far := (if _x0<6175 then (if _x1<26700 then (if _x1<26625 then hsE180 else hsE181) else hsE182) else (if _x1<26650 then hsE183 else hsE184))
noncomputable def hsPick3b59 (_x0 _x1 _x2 : Nat) : Entry far := (if _x1<26650 then hsE183 else hsE184)
noncomputable def hsPick3b60 (_x0 _x1 _x2 : Nat) : Entry far := (if _x1<26450 then hsE185 else hsE186)
noncomputable def hsPick3b61 (_x0 _x1 _x2 : Nat) : Entry far := (if _x1<26450 then hsE185 else (if _x0<6525 then hsE186 else (if _x1<26475 then hsE176 else hsE187)))
noncomputable def hsPick3b62 (_x0 _x1 _x2 : Nat) : Entry far := (if _x0<6475 then (if _x1<26650 then hsE183 else hsE184) else (if _x1<26650 then hsE189 else hsE184))
noncomputable def hsPick3b63 (_x0 _x1 _x2 : Nat) : Entry far := (if _x0<6375 then (if _x1<26575 then (if _x0<6275 then hsPick3b56 _x0 _x1 _x2 else hsPick3b57 _x0 _x1 _x2) else (if _x0<6275 then hsPick3b58 _x0 _x1 _x2 else hsPick3b59 _x0 _x1 _x2)) else (if _x1<26525 then (if _x0<6475 then hsPick3b60 _x0 _x1 _x2 else hsPick3b61 _x0 _x1 _x2) else (if _x1<26600 then hsE188 else hsPick3b62 _x0 _x1 _x2)))
noncomputable def hsPick3b64 (_x0 _x1 _x2 : Nat) : Entry far := (if _x1<26100 then (if _x1<26050 then hsE190 else (if _x0<6825 then hsE191 else hsE192)) else (if _x0<6800 then hsE193 else (if _x0<6825 then hsE194 else hsE195)))
noncomputable def hsPick3b65 (_x0 _x1 _x2 : Nat) : Entry far := (if _x0<6775 then (if _x0<6725 then (if _x1<26200 then hsE196 else hsE197) else (if _x1<26200 then hsE198 else hsE199)) else (if _x0<6825 then (if _x1<26200 then hsE200 else hsE201) else (if _x1<26200 then hsE202 else hsE203)))
noncomputable def hsPick3b66 (_x0 _x1 _x2 : Nat) : Entry far := (if _x0<6625 then hsE206 else hsE207)
noncomputable def hsPick3b67 (_x0 _x1 _x2 : Nat) : Entry far := (if _x1<26325 then hsE210 else (if _x0<6700 then hsE211 else hsE212))
noncomputable def hsPick3b68 (_x0 _x1 _x2 : Nat) : Entry far := (if _x0<6650 then (if _x1<26325 then hsE204 else (if _x0<6600 then hsE205 else hsPick3b66 _x0 _x1 _x2)) else (if _x1<26300 then (if _x0<6675 then hsE208 else hsE209) else (if _x0<6675 then hsE210 else hsPick3b67 _x0 _x1 _x2)))
noncomputable def hsPick3b69 (_x0 _x1 _x2 : Nat) : Entry far := (if _x1<26325 then hsE214 else (if _x0<6775 then hsE215 else hsE216))
noncomputable def hsPick3b70 (_x0 _x1 _x2 : Nat) : Entry far := (if _x1<26325 then hsE219 else (if _x0<6850 then hsE220 else hsE221))
noncomputable def hsPick3b71 (_x0 _x1 _x2 : Nat) : Entry far := (if _x0<6800 then (if _x1<26300 then (if _x0<6750 then hsE199 else hsE213) else (if _x0<6750 then hsE214 else hsPick3b69 _x0 _x1 _x2)) else (if _x1<26300 then (if _x0<6825 then hsE217 else hsE218) else (if _x0<6825 then hsE219 else hsPick3b70 _x0 _x1 _x2)))
noncomputable def hsPick3b72 (_x0 _x1 _x2 : Nat) : Entry far := (if _x0<6700 then hsE227 else hsE228)
noncomputable def hsPick3b73 (_x0 _x1 _x2 : Nat) : Entry far := (if _x0<6650 then (if _x1<26425 then (if _x0<6600 then hsE185 else hsE222) else (if _x0<6600 then hsE176 else hsE223)) else (if _x1<26425 then (if _x0<6675 then hsE224 else hsE225) else (if _x0<6675 then hsE226 else hsPick3b72 _x0 _x1 _x2)))
noncomputable def hsPick3b74 (_x0 _x1 _x2 : Nat) : Entry far := (if _x0<6775 then hsE232 else hsE233)
noncomputable def hsPick3b75 (_x0 _x1 _x2 : Nat) : Entry far := (if _x0<6850 then hsE237 else hsE238)
noncomputable def hsPick3b76 (_x0 _x1 _x2 : Nat) : Entry far := (if _x0<6800 then (if _x1<26425 then (if _x0<6750 then hsE229 else hsE230) else (if _x0<6750 then hsE231 else hsPick3b74 _x0 _x1 _x2)) else (if _x1<26425 then (if _x0<6825 then hsE234 else hsE235) else (if _x0<6825 then hsE236 else hsPick3b75 _x0 _x1 _x2)))
noncomputable def hsPick3b77 (_x0 _x1 _x2 : Nat) : Entry far := (if _x1<26650 then hsE243 else hsE244)
noncomputable def hsPick3b78 (_x0 _x1 _x2 : Nat) : Entry far := (if _x1<26550 then (if _x0<6625 then hsE239 else (if _x1<26500 then hsE239 else hsE240)) else (if _x1<26600 then (if _x0<6600 then hsE241 else hsE242) else (if _x1<26625 then hsE243 else hsPick3b77 _x0 _x1 _x2)))
noncomputable def hsPick3b79 (_x0 _x1 _x2 : Nat) : Entry far := (if _x0<6750 then hsE248 else hsE249)
noncomputable def hsPick3b80 (_x0 _x1 _x2 : Nat) : Entry far := (if _x1<26525 then hsE253 else (if _x0<6825 then (if _x1<26550 then hsE253 else hsE254) else hsE255))
noncomputable def hsPick3b81 (_x0 _x1 _x2 : Nat) : Entry far := (if _x0<6775 then (if _x0<6725 then (if _x1<26500 then hsE245 else hsE246) else (if _x1<26525 then hsE247 else hsPick3b79 _x0 _x1 _x2)) else (if _x1<26500 then (if _x0<6825 then hsE250 else hsE251) else (if _x0<6800 then hsE252 else hsPick3b80 _x0 _x1 _x2)))
noncomputable def hsPick3b82 (_x0 _x1 _x2 : Nat) : Entry far := (if _x1<26375 then (if _x1<26250 then (if _x1<26150 then hsPick3b64 _x0 _x1 _x2 else hsPick3b65 _x0 _x1 _x2) else (if _x0<6725 then hsPick3b68 _x0 _x1 _x2 else hsPick3b71 _x0 _x1 _x2)) else (if _x1<26475 then (if _x0<6725 then hsPick3b73 _x0 _x1 _x2 else hsPick3b76 _x0 _x1 _x2) else (if _x0<6675 then hsPick3b78 _x0 _x1 _x2 else hsPick3b81 _x0 _x1 _x2)))
noncomputable def hsPick3b83 (_x0 _x1 _x2 : Nat) : Entry far := (if _x1<26075 then hsE262 else hsE263)
noncomputable def hsPick3b84 (_x0 _x1 _x2 : Nat) : Entry far := (if _x0<6925 then (if _x1<26050 then hsE256 else (if _x1<26075 then hsE257 else hsE258)) else (if _x1<26050 then (if _x0<6950 then hsE259 else hsE260) else (if _x0<6950 then hsE261 else hsPick3b83 _x0 _x1 _x2)))
noncomputable def hsPick3b85 (_x0 _x1 _x2 : Nat) : Entry far := (if _x0<6975 then hsE269 else hsE270)
noncomputable def hsPick3b86 (_x0 _x1 _x2 : Nat) : Entry far := (if _x1<26200 then hsE271 else hsE272)
noncomputable def hsPick3b87 (_x0 _x1 _x2 : Nat) : Entry far := (if _x0<6925 then (if _x1<26175 then (if _x0<6900 then hsE264 else hsE265) else (if _x1<26200 then hsE266 else hsE267)) else (if _x1<26175 then (if _x0<6950 then hsE268 else hsPick3b85 _x0 _x1 _x2) else (if _x0<6950 then hsE271 else hsPick3b86 _x0 _x1 _x2)))
noncomputable def hsPick3b88 (_x0 _x1 _x2 : Nat) : Entry far := (if _x1<26075 then hsE279 else hsE280)
noncomputable def hsPick3b89 (_x0 _x1 _x2 : Nat) : Entry far := (if _x0<7050 then (if _x1<26050 then hsE273 else (if _x1<26075 then hsE274 else hsE275)) else (if _x1<26050 then (if _x0<7075 then hsE276 else hsE277) else (if _x0<7075 then hsE278 else hsPick3b88 _x0 _x1 _x2)))
noncomputable def hsPick3b90 (_x0 _x1 _x2 : Nat) : Entry far := (if _x0<7100 then hsE286 else hsE287)
noncomputable def hsPick3b91 (_x0 _x1 _x2 : Nat) : Entry far := (if _x1<26200 then hsE288 else hsE289)
noncomputable def hsPick3b92 (_x0 _x1 _x2 : Nat) : Entry far := (if _x0<7050 then (if _x1<26175 then (if _x0<7025 then hsE281 else hsE282) else (if _x1<26200 then hsE283 else hsE284)) else (if _x1<26175 then (if _x0<7075 then hsE285 else hsPick3b90 _x0 _x1 _x2) else (if _x0<7075 then hsE288 else hsPick3b91 _x0 _x1 _x2)))
noncomputable def hsPick3b93 (_x0 _x1 _x2 : Nat) : Entry far := (if _x0<6900 then hsE292 else hsE293)
noncomputable def hsPick3b94 (_x0 _x1 _x2 : Nat) : Entry far := (if _x1<26325 then hsE296 else (if _x0<6975 then hsE297 else hsE298))
noncomputable def hsPick3b95 (_x0 _x1 _x2 : Nat) : Entry far := (if _x0<6925 then (if _x1<26300 then hsE290 else (if _x1<26325 then hsE291 else hsPick3b93 _x0 _x1 _x2)) else (if _x1<26300 then (if _x0<6950 then hsE294 else hsE295) else (if _x0<6950 then hsE296 else hsPick3b94 _x0 _x1 _x2)))
noncomputable def hsPick3b96 (_x0 _x1 _x2 : Nat) : Entry far := (if _x0<7025 then hsE301 else hsE302)
noncomputable def hsPick3b97 (_x0 _x1 _x2 : Nat) : Entry far := (if _x1<26325 then hsE305 else (if _x0<7100 then hsE306 else hsE307))
noncomputable def hsPick3b98 (_x0 _x1 _x2 : Nat) : Entry far := (if _x0<7050 then (if _x1<26300 then hsE299 else (if _x1<26325 then hsE300 else hsPick3b96 _x0 _x1 _x2)) else (if _x1<26300 then (if _x0<7075 then hsE303 else hsE304) else (if _x0<7075 then hsE305 else hsPick3b97 _x0 _x1 _x2)))
noncomputable def hsPick3b99 (_x0 _x1 _x2 : Nat) : Entry far := (if _x1<26450 then (if _x0<6900 then hsE308 else (if _x1<26400 then hsE308 else hsE309)) else (if _x1<26475 then (if _x0<6900 then hsE310 else hsE311) else (if _x0<6900 then hsE312 else hsE313)))
noncomputable def hsPick3b100 (_x0 _x1 _x2 : Nat) : Entry far := (if _x1<26450 then hsE318 else hsE319)
noncomputable def hsPick3b101 (_x0 _x1 _x2 : Nat) : Entry far := (if _x0<7000 then (if _x1<26425 then hsE314 else (if _x1<26450 then hsE315 else hsE316)) else (if _x0<7050 then (if _x1<26425 then hsE317 else hsPick3b100 _x0 _x1 _x2) else (if _x1<26400 then hsE320 else hsE321)))
noncomputable def hsPick3b102 (_x0 _x1 _x2 : Nat) : Entry far := (if _x1<26250 then (if _x0<7000 then (if _x1<26125 then hsPick3b84 _x0 _x1 _x2 else hsPick3b87 _x0 _x1 _x2) else (if _x1<26125 then hsPick3b89 _x0 _x1 _x2 else hsPick3b92 _x0 _x1 _x2)) else (if _x1<26375 then (if _x0<7000 then hsPick3b95 _x0 _x1 _x2 else hsPick3b98 _x0 _x1 _x2) else (if _x0<6950 then hsPick3b99 _x0 _x1 _x2 else hsPick3b101 _x0 _x1 _x2)))
noncomputable def hsPick3b103 (_x0 _x1 _x2 : Nat) : Entry far := (if _x0<7175 then hsE323 else hsE324)
noncomputable def hsPick3b104 (_x0 _x1 _x2 : Nat) : Entry far := (if _x0<7175 then hsE328 else hsE329)
noncomputable def hsPick3b105 (_x0 _x1 _x2 : Nat) : Entry far := (if _x1<26075 then (if _x0<7150 then hsE322 else (if _x1<26025 then hsE322 else hsPick3b103 _x0 _x1 _x2)) else (if _x1<26125 then (if _x0<7150 then hsE325 else hsE326) else (if _x0<7150 then hsE327 else hsPick3b104 _x0 _x1 _x2)))
noncomputable def hsPick3b106 (_x0 _x1 _x2 : Nat) : Entry far := (if _x0<7225 then hsE331 else hsE332)
noncomputable def hsPick3b107 (_x0 _x1 _x2 : Nat) : Entry far := (if _x0<7275 then hsE334 else hsE335)
noncomputable def hsPick3b108 (_x0 _x1 _x2 : Nat) : Entry far := (if _x0<7225 then hsE337 else hsE338)
noncomputable def hsPick3b109 (_x0 _x1 _x2 : Nat) : Entry far := (if _x0<7275 then hsE340 else hsE341)
noncomputable def hsPick3b110 (_x0 _x1 _x2 : Nat) : Entry far := (if _x1<26075 then (if _x0<7250 then (if _x1<26025 then hsE330 else hsPick3b106 _x0 _x1 _x2) else (if _x1<26025 then hsE333 else hsPick3b107 _x0 _x1 _x2)) else (if _x0<7250 then (if _x1<26125 then hsE336 else hsPick3b108 _x0 _x1 _x2) else (if _x1<26125 then hsE339 else hsPick3b109 _x0 _x1 _x2)))
noncomputable def hsPick3b111 (_x0 _x1 _x2 : Nat) : Entry far := (if _x0<7200 then (if _x0<7150 then hsE342 else (if _x1<26200 then hsE342 else hsE343)) else (if _x0<7250 then (if _x1<26200 then hsE344 else hsE345) else (if _x1<26200 then hsE346 else hsE347)))
noncomputable def hsPick3b112 (_x0 _x1 _x2 : Nat) : Entry far := (if _x1<26375 then hsE351 else hsE352)
noncomputable def hsPick3b113 (_x0 _x1 _x2 : Nat) : Entry far := (if _x1<26325 then hsE354 else (if _x0<7200 then hsE355 else hsE356))
noncomputable def hsPick3b114 (_x0 _x1 _x2 : Nat) : Entry far := (if _x0<7250 then hsE357 else hsE358)
noncomputable def hsPick3b115 (_x0 _x1 _x2 : Nat) : Entry far := (if _x0<7250 then hsE359 else hsE360)
noncomputable def hsPick3b116 (_x0 _x1 _x2 : Nat) : Entry far := (if _x0<7175 then (if _x1<26325 then (if _x1<26275 then hsE348 else hsE349) else (if _x1<26350 then hsE350 else hsPick3b112 _x0 _x1 _x2)) else (if _x0<7225 then (if _x1<26300 then hsE353 else hsPick3b113 _x0 _x1 _x2) else (if _x1<26275 then hsPick3b114 _x0 _x1 _x2 else hsPick3b115 _x0 _x1 _x2)))
noncomputable def hsPick3b117 (_x0 _x1 _x2 : Nat) : Entry far := (if _x1<26075 then hsE367 else hsE368)
noncomputable def hsPick3b118 (_x0 _x1 _x2 : Nat) : Entry far := (if _x0<7350 then (if _x1<26050 then hsE361 else (if _x1<26075 then hsE362 else hsE363)) else (if _x1<26050 then (if _x0<7375 then hsE364 else hsE365) else (if _x0<7375 then hsE366 else hsPick3b117 _x0 _x1 _x2)))
noncomputable def hsPick3b119 (_x0 _x1 _x2 : Nat) : Entry far := (if _x1<26150 then hsE372 else hsE373)
noncomputable def hsPick3b120 (_x0 _x1 _x2 : Nat) : Entry far := (if _x0<7375 then hsE376 else hsE377)
noncomputable def hsPick3b121 (_x0 _x1 _x2 : Nat) : Entry far := (if _x1<26200 then (if _x0<7350 then (if _x1<26150 then hsE369 else hsE370) else (if _x0<7375 then hsE371 else hsPick3b119 _x0 _x1 _x2)) else (if _x0<7350 then (if _x1<26250 then hsE374 else hsE375) else (if _x1<26225 then hsE376 else hsPick3b120 _x0 _x1 _x2)))
noncomputable def hsPick3b122 (_x0 _x1 _x2 : Nat) : Entry far := (if _x0<7525 then (if _x0<7475 then (if _x1<26050 then hsE378 else hsE379) else (if _x1<26050 then hsE380 else hsE381)) else hsE382)
noncomputable def hsPick3b123 (_x0 _x1 _x2 : Nat) : Entry far := (if _x0<7450 then hsE385 else hsE386)
noncomputable def hsPick3b124 (_x0 _x1 _x2 : Nat) : Entry far := (if _x0<7450 then hsE387 else hsE388)
noncomputable def hsPick3b125 (_x0 _x1 _x2 : Nat) : Entry far := (if _x0<7500 then (if _x1<26150 then (if _x0<7450 then hsE383 else hsE384) else (if _x1<26175 then hsPick3b123 _x0 _x1 _x2 else hsPick3b124 _x0 _x1 _x2)) else (if _x0<7550 then (if _x1<26150 then hsE389 else hsE390) else (if _x1<26150 then hsE389 else hsE390)))
noncomputable def hsPick3b126 (_x0 _x1 _x2 : Nat) : Entry far := (if _x0<7300 then (if _x1<26175 then (if _x0<7200 then hsPick3b105 _x0 _x1 _x2 else hsPick3b110 _x0 _x1 _x2) else (if _x1<26250 then hsPick3b111 _x0 _x1 _x2 else hsPick3b116 _x0 _x1 _x2)) else (if _x0<7425 then (if _x1<26125 then hsPick3b118 _x0 _x1 _x2 else hsPick3b121 _x0 _x1 _x2) else (if _x1<26100 then hsPick3b122 _x0 _x1 _x2 else hsPick3b125 _x0 _x1 _x2)))
noncomputable def hsPick3b127 (_x0 _x1 _x2 : Nat) : Entry far := (if _x1<26000 then (if _x1<25625 then (if _x1<25375 then hsPick3b16 _x0 _x1 _x2 else hsPick3b30 _x0 _x1 _x2) else (if _x0<7350 then hsPick3b45 _x0 _x1 _x2 else hsPick3b55 _x0 _x1 _x2)) else (if _x0<6875 then (if _x0<6575 then hsPick3b63 _x0 _x1 _x2 else hsPick3b82 _x0 _x1 _x2) else (if _x0<7125 then hsPick3b102 _x0 _x1 _x2 else hsPick3b126 _x0 _x1 _x2)))
noncomputable def hsPick3 (_x0 _x1 _x2 : Nat) : Entry far := hsPick3b127 _x0 _x1 _x2
noncomputable def hsEntry (xs : List Nat) : Option (Entry far) := match xs with
  | [_x0,_x1,_x2] => some (hsPick3 _x0 _x1 _x2)
  | _ => none
noncomputable def hsOK (xs : List Nat) : Bool := (hsEntry xs).any (matchesEntry xs)
theorem hsOK_sound (xs : List Nat) (ok : hsOK xs=true) :
    ∃ e : Entry far, matchesEntry xs e=true ∧ check far e.lengths e.proof=true := by
  unfold hsOK at ok
  cases eq : hsEntry xs with
  | none => simp [eq] at ok
  | some e => exact ⟨e,by simpa [eq] using ok,e.checked⟩
end AO2.Diagnostic
