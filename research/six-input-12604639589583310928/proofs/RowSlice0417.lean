import RowSlice0416

namespace SixInput128114
open SynthesisBounds TableRestriction

namespace Rowsffffffffcccccccch11
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound1057 : excluded 0xffffffffcccccccc target 7 nodeState1057 :=
  joinSelected (ps := (group1057_0States ++ (group1057_1States ++ ([nodeState1058] ++ (group1057_2States ++ []))))) (codes := (readCodes 153 0x4d869c4980871c708708769c0874d81c70c7c741c71c7c333cf3cfc331c71c7c743cf3cfd37087087c33866866c33087087d378668664dc1c71c70003cf3cf0001c71c74dc3cf3cf0000870874dca6e4dc4dc087087000a6e287c7ac337974dce3b7974dcc334dcc7ae3bc7a1d81c71c700069c29c0001c71c71d869c1d71d80870872dc4970972dc0870871d8497487000000c230003cf3cf0001c71c70003cf3cf0001c71c70008668660000870870008668660000870870000008230000000000004dc4dc0000000000004dc4dc00000078f0a30000a3b0f000b0fb0f000b0f0a30000a3)) (by decide) (by decide) (by decide +kernel) (verified_append group1057_0 (verified_append group1057_1 (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState1058] from ⟨nodeBound1058, True.intro⟩) (verified_append group1057_2 (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro)))))

def group1042_2States : List Position := (readCodes 9 0xf43e43d43c43f32e32d32c32f31).map (stepNumber 0xffffffffcccccccc nodeState1042)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group1042_2 : verifiedNodes 0xffffffffcccccccc target 7 group1042_2States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 126 [65], .cut 40 [1091, 2112], .cut 1 [1091, 2112], .cut 1 [1091, 2112], .cut 8 [3137], .cut 25 [1091, 2112], .cut 24 [1091, 2112], .cut 8 [3137], .cut 24 [1091, 2112]] (by decide +kernel)

def nodeState1059 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0x444044404440444, 0xccc0ccc0ccc0ccc, 0xf0f0f0f0c0c0c0c, 0x5555555544444444], 307375364743889988, 922126094231669964, 6148914690950186052, 0)

def group1059_0States : List Position := (readCodes 1 0x430).map (stepNumber 0xffffffffcccccccc nodeState1059)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group1059_0 : verifiedNodes 0xffffffffcccccccc target 6 group1059_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 51 [2082]] (by decide +kernel)

def nodeState1060 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0x4440444cccccccc, 0xccc0ccc0ccc0ccc, 0xf0f0f0f0c0c0c0c, 0x5555555544444444], 307375368108297420, 3435973836, 307375364743889988, 1)

def group1060_0States : List Position := (readCodes 2 0x143340).map (stepNumber 0xffffffffcccccccc nodeState1060)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group1060_0 : verifiedNodes 0xffffffffcccccccc target 5 group1060_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 65 [1029, 1094], .cut 9 []] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound1060 : excluded 0xffffffffcccccccc target 6 nodeState1060 :=
  joinSelected (ps := (group1060_0States ++ [])) (codes := (readCodes 73 0x4980870870c71c73cf1c73cf08728f0878661c79261c79260878660878668238230008641c73cf1c73cf0874dc0872877977974dc86cc7a4dc4dcc7a1c778f1c71d708709708748778f1d81d878fa7a78f78fa7a78f1d81d878f1c70a31c70e30870a30878660000a30a3864b0f)) (by decide) (by decide) (by decide +kernel) (verified_append group1060_0 (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro))

def group1059_1States : List Position := (readCodes 25 0x763b53a53953853b43743732a32632232932532132432731a31631231931531131431730630).map (stepNumber 0xffffffffcccccccc nodeState1059)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group1059_1 : verifiedNodes 0xffffffffcccccccc target 6 group1059_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 51 [2082], .cut 72 [1091, 2112], .cut 33 [1091, 2112], .cut 34 [1091, 2112], .cut 34 [1091, 2112], .cut 79 [1091, 2112], .cut 33 [1091, 2112], .cut 33 [1091, 2112], .cut 79 [1091, 2112], .cut 34 [1091, 2112], .cut 64 [3, 1124, 2144], .cut 26 [1091, 2112], .cut 26 [1091, 2112], .cut 38 [2083], .cut 64 [2051, 1124, 2144], .cut 64 [2051, 1124, 2144], .cut 8 [3137, 32], .cut 8 [3137, 32], .cut 195 [1091, 2112], .cut 228 [2050, 2115], .cut 64 [2, 1124, 2144], .cut 8 [3137], .cut 8 [3137], .cut 64 [2050, 1124, 2144], .cut 79 [1091, 2112]] (by decide +kernel)

def group1059_2States : List Position := (readCodes 5 0x764a64964564b63).map (stepNumber 0xffffffffcccccccc nodeState1059)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group1059_2 : verifiedNodes 0xffffffffcccccccc target 6 group1059_2States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 229 [2082, 3107], .cut 38 [2083], .cut 38 [2083], .cut 195 [1091, 2112], .cut 79 [1091, 2112]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound1059 : excluded 0xffffffffcccccccc target 7 nodeState1059 :=
  joinSelected (ps := (group1059_0States ++ ([nodeState1060] ++ (group1059_1States ++ (group1059_2States ++ []))))) (codes := (readCodes 75 0x4d8e3a4d80873cf087087e3a0874d83cf3cf8640008640003cf3cf0000008240000001c70000870870004d84d80000870870004d84d80000008234dc0004dc0000000000000000004dc0004dc78f00078f00000000000000000078f00078fb0f000b0f0a30000a30a30000a3b0f000b0f)) (by decide) (by decide) (by decide +kernel) (verified_append group1059_0 (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState1060] from ⟨nodeBound1060, True.intro⟩) (verified_append group1059_1 (verified_append group1059_2 (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro)))))

def nodeState1061 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xccc0ccc0ccc0ccc, 0xf0f0f0f0c0c0c0c, 0x5555555544444444, 0x5ddd5ddd4ccc4ccc], 6763665420437966028, 922126094231669964, 6148914690950186052, 1)

def group1061_0States : List Position := (readCodes 22 0xb65765764664564464b63763b53653762662562462761661561461760660560460).map (stepNumber 0xffffffffcccccccc nodeState1061)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group1061_0 : verifiedNodes 0xffffffffcccccccc target 6 group1061_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 27 [1091, 2112], .cut 36 [1091, 2112], .cut 27 [1091, 2112], .cut 36 [1091, 2112], .cut 15 [1091, 2112], .cut 45 [1091, 2112], .cut 15 [1091, 2112], .cut 173 [1091, 64], .cut 64 [2083, 1124, 2144], .cut 66 [1091, 2112, 1088], .cut 1 [2049, 1124, 2144], .cut 230 [2082, 1056], .cut 195 [1091, 2112], .cut 172 [1091, 2112], .cut 229 [2082, 3107], .cut 172 [1091, 2112], .cut 64 [1091, 2112, 2148], .cut 66 [1091, 2112, 1088], .cut 64 [34, 1124, 2144], .cut 8 [3137, 3107], .cut 228 [2050, 2115], .cut 195 [1091, 2112]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound1061 : excluded 0xffffffffcccccccc target 7 nodeState1061 :=
  joinSelected (ps := (group1061_0States ++ [])) (codes := (readCodes 72 0x3cf8660008660870000870870000878660008664d869c4980871c708708769c0874d81c70c70000008640001c71c7823000823c7a000c7a4dc0004dc4dc0004dcc7a000c7a3e00003e078f00078f78f00078f3e00003e03ee0003eeb0f000b0fb0f000b0f3ee0003ee)) (by decide) (by decide) (by decide +kernel) (verified_append group1061_0 (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro))

def group1042_3States : List Position := (readCodes 1 0xe53).map (stepNumber 0xffffffffcccccccc nodeState1042)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group1042_3 : verifiedNodes 0xffffffffcccccccc target 7 group1042_3States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 38 [2083]] (by decide +kernel)

def nodeState1062 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xccc0ccc0ccc0ccc, 0xf0f0f0f0c0c0c0c, 0x5111511140004000, 0x5555555544444444], 5841539326206296064, 922126094231669964, 6148914690950186052, 3)

def group1062_0States : List Position := (readCodes 1 0x450).map (stepNumber 0xffffffffcccccccc nodeState1062)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group1062_0 : verifiedNodes 0xffffffffcccccccc target 6 group1062_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 69 [1091, 2112]] (by decide +kernel)

def nodeState1063 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xccc0ccc0ccc0ccc, 0xf0f0f0f0c0c0c0c, 0x51115111cccccccc, 0x5555555544444444], 5841539328568511692, 3435973836, 5841539326206296064, 1)

def group1063_0States : List Position := (readCodes 2 0x65253).map (stepNumber 0xffffffffcccccccc nodeState1063)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group1063_0 : verifiedNodes 0xffffffffcccccccc target 5 group1063_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 9 [1061], .cut 72 [1091, 2112]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound1063 : excluded 0xffffffffcccccccc target 6 nodeState1063 :=
  joinSelected (ps := (group1063_0States ++ [])) (codes := (readCodes 65 0x1c79261c70004980870870c78660870878661c73cf1c73cf86400082382308728f0878661c73cf1c73cfc7a4dc4dcc7a0874dc0872877977974dc86c1c778f1c71d7a7a78f78fa7a08709708748778f1d81d878f78f1d81d878f1c7b0f1c7f200a3)) (by decide) (by decide) (by decide +kernel) (verified_append group1063_0 (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro))

def group1062_1States : List Position := (readCodes 25 0x765754a54654254954554154454953553752a52652252952552152452751651551451750650).map (stepNumber 0xffffffffcccccccc nodeState1062)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group1062_1 : verifiedNodes 0xffffffffcccccccc target 6 group1062_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 55 [], .cut 72 [1091, 2112], .cut 33 [1091, 2112], .cut 34 [1091, 2112], .cut 33 [1091, 2112], .cut 34 [1091, 2112], .cut 1 [1, 1124, 2144], .cut 38 [2083], .cut 80 [2082, 3104], .cut 77 [2083, 1056], .cut 64 [1091, 2112], .cut 64 [1091, 2112], .cut 64 [1091, 2112, 3136], .cut 64 [1091, 2112, 3136], .cut 228 [2082, 1059], .cut 172 [1091, 2112], .cut 64 [1091, 2112], .cut 8 [3137, 1059], .cut 8 [3137, 1059], .cut 57 [2082, 1056], .cut 64 [1091, 2112], .cut 64 [1091, 2112], .cut 64 [1091, 2112, 3136], .cut 64 [1091, 2112, 3136], .cut 79 [1091, 2112]] (by decide +kernel)

end Rowsffffffffcccccccch11

end SixInput128114
