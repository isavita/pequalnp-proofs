import RowSlice0425

namespace SixInput128114
open SynthesisBounds TableRestriction

namespace Rowsffffffffcccccccch11
def group1078_4States : List Position := (readCodes 4 0xe63d63563c63).map (stepNumber 0xffffffffcccccccc nodeState1078)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group1078_4 : verifiedNodes 0xffffffffcccccccc target 8 group1078_4States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 26 [3075], .cut 27 [1027], .cut 27 [1027], .cut 106 []] (by decide +kernel)

def nodeState1105 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x3333333300000000, 0x5050505040404040, 0x5500550044004400], 5787213826776645696, 1085102592520621068, 6148914690950186052, 3)

def nodeState1106 : Position := ([0x40404040, 0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x3333333300000000, 0x5050505040404040, 0x5500550044004400], 1077952576, 3435973836, 5787213826776645696, 0)

def nodeState1107 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff40cc40cc, 0xf0f0f0f0c0c0c0c, 0x3333333300000000, 0x5050505040404040, 0x5500550044004400], 71777215365005516, 1077952576, 71777214291247308, 1)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound1107 : excluded 0xffffffffcccccccc target 6 nodeState1107 :=
  joinSelected (ps := []) (codes := (readCodes 78 0x1c71cf7971c7823797a2b7978231c79261c749879769c79708749882682349879769c79749c1c73c71c749c49ca2b82349c49849c498a661d878f7877871c778f1c71d778f83382378f78f0982dc78f09c78f78f3d87972ab7970a31c79261c70a39074980a34981e3b8fb8f49c2e378f0a378f4a3)) (by decide) (by decide) (by decide +kernel) (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro)

def group1106_0States : List Position := (readCodes 2 0x140330).map (stepNumber 0xffffffffcccccccc nodeState1106)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group1106_0 : verifiedNodes 0xffffffffcccccccc target 6 group1106_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 8 [3074, 3108], .cut 27 [1093, 1060]] (by decide +kernel)

def nodeState1108 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x3333333340404040, 0x5050505040404040, 0x5500550044004400], 3689348814960869440, 1077952576, 3689348813882916864, 1)

def group1108_0States : List Position := (readCodes 1 0x165).map (stepNumber 0xffffffffcccccccc nodeState1108)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group1108_0 : verifiedNodes 0xffffffffcccccccc target 5 group1108_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 41 [3074, 6, 1120]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound1108 : excluded 0xffffffffcccccccc target 6 nodeState1108 :=
  joinSelected (ps := (group1108_0States ++ [])) (codes := (readCodes 78 0x92669c00069c82369ca2b69c1c71c79268234986a069c498bab49882682349879749c92e92649c49ca2b82349c49849c498a661d878f78f1d81d878f78f1d81d878f78f1d878f0982dc78f78f1d81d878f907b0fb0f9070a39079070a3b8f9079070a39070a3498907b0f907907b0fd07907907917)) (by decide) (by decide) (by decide +kernel) (verified_append group1108_0 (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro))

def group1106_1States : List Position := (readCodes 3 0x176370170).map (stepNumber 0xffffffffcccccccc nodeState1106)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group1106_1 : verifiedNodes 0xffffffffcccccccc target 6 group1106_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 8 [3074, 3108], .cut 68 [3074], .cut 41 [3074, 6]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound1106 : excluded 0xffffffffcccccccc target 7 nodeState1106 :=
  joinSelected (ps := ([nodeState1107] ++ (group1106_0States ++ ([nodeState1108] ++ (group1106_1States ++ []))))) (codes := (readCodes 77 0x92669c00069c82369ca2b69c8239279268234986a069c498bab49882682349879749c92e92649c49ca2b82349c49849c498a661d878f78f1d81d878f78f1d878f83382378f78f0982dc78f78f1d81d878f69c2ab69c0a30a39261e700069c00069c1c700000000049c00049c78f1d878f1d8b8f)) (by decide) (by decide) (by decide +kernel) (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState1107] from ⟨nodeBound1107, True.intro⟩) (verified_append group1106_0 (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState1108] from ⟨nodeBound1108, True.intro⟩) (verified_append group1106_1 (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro)))))

def group1105_0States : List Position := (readCodes 1 0xd50).map (stepNumber 0xffffffffcccccccc nodeState1105)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group1105_0 : verifiedNodes 0xffffffffcccccccc target 7 group1105_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 59 [1120]] (by decide +kernel)

def nodeState1109 : Position := ([0x8c8c8c8c, 0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x3333333300000000, 0x5050505040404040, 0x5500550044004400], 2358021260, 3435973836, 5787213826776645696, 2)

def nodeState1110 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x333333338c8c8c8c, 0x5050505040404040, 0x5500550044004400], 3689348816240938124, 2358021260, 3689348813882916864, 1)

def group1110_0States : List Position := (readCodes 1 0x165).map (stepNumber 0xffffffffcccccccc nodeState1110)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group1110_0 : verifiedNodes 0xffffffffcccccccc target 5 group1110_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 41 [3074, 2054, 1120]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound1110 : excluded 0xffffffffcccccccc target 6 nodeState1110 :=
  joinSelected (ps := (group1110_0States ++ [])) (codes := (readCodes 78 0x92669c00069c69ca2b69c8238239271c71c74986a069c498bab82349849892779749c92e92649c82349c49ca6349849c498a661d878f78f1d81d878f78f1d878f1d81d878f78f0982dc78f78f1d81d878f69cb8fb8fe1c1e6b8fb8fd18b8f0a3907907b8f0a6498b8fb8f1e649cb8f78fb8f78fa5c)) (by decide) (by decide) (by decide +kernel) (verified_append group1110_0 (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro))

def group1109_0States : List Position := (readCodes 2 0x176361).map (stepNumber 0xffffffffcccccccc nodeState1109)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group1109_0 : verifiedNodes 0xffffffffcccccccc target 6 group1109_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 18 [3232, 2177], .cut 41 [3074, 2054]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound1109 : excluded 0xffffffffcccccccc target 7 nodeState1109 :=
  joinSelected (ps := ([nodeState1110] ++ (group1109_0States ++ []))) (codes := (readCodes 78 0x92669c00069c82369ca2b69c8239279268234986a069c498bab49882682349879749c92e92649c49ca2b82349c49849c498a661d878f78f1d81d878f78f1d878f83382378f78f0982dc78f78f1d81d878f69cb8fb8fe3a00069ce3a69ce3a1c700049882649882649cc3a49cc3a1d878f1d878f0a3)) (by decide) (by decide) (by decide +kernel) (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState1110] from ⟨nodeBound1110, True.intro⟩) (verified_append group1109_0 (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro)))

def group1105_1States : List Position := (readCodes 2 0xc51f50).map (stepNumber 0xffffffffcccccccc nodeState1105)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group1105_1 : verifiedNodes 0xffffffffcccccccc target 7 group1105_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 18 [2144], .cut 33 [3074, 3108]] (by decide +kernel)

def nodeState1111 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x3333333300000000, 0x5050505040404040, 0x5050ffff4040cccc, 0x5500550044004400], 5787406992930819276, 281470681795788, 5787213826776645696, 1)

def group1111_0States : List Position := (readCodes 6 0x376176175262162371).map (stepNumber 0xffffffffcccccccc nodeState1111)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group1111_0 : verifiedNodes 0xffffffffcccccccc target 6 group1111_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 34 [2112], .cut 43 [3074, 3108], .cut 41 [3172, 3107], .cut 41 [3074, 1029], .cut 41 [3074, 1061], .cut 26 []] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound1111 : excluded 0xffffffffcccccccc target 7 nodeState1111 :=
  joinSelected (ps := (group1111_0States ++ [])) (codes := (readCodes 62 0x69c00069c1c73cf0001c7d3682369ca2b69cc33823823c338231c79261c74986a069c49849882682649808749882682349879749c00000049c1c73c71c749c49ca2b82349c49849c498a6600078f78f69c1d81c778f4b3b8fb8f4b3)) (by decide) (by decide) (by decide +kernel) (verified_append group1111_0 (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro))

def nodeState1112 : Position := ([0xcccccccc, 0xafaf00008c8c, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x3333333300000000, 0x5050505040404040, 0x5500550044004400], 193166154173580, 281470681795788, 5787213826776645696, 2)

def group1112_0States : List Position := (readCodes 6 0x176372371171331131).map (stepNumber 0xffffffffcccccccc nodeState1112)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group1112_0 : verifiedNodes 0xffffffffcccccccc target 6 group1112_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 4 [3074, 3108], .cut 3 [3074, 3108], .cut 41 [3074, 1061], .cut 6 [3074, 3108], .cut 34 [2112, 2053], .cut 41 [3074, 2053]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound1112 : excluded 0xffffffffcccccccc target 7 nodeState1112 :=
  joinSelected (ps := (group1112_0States ++ [])) (codes := (readCodes 61 0x7a069c00069c82369ca2b69c8239279278234986a069c49849749882682349879749cd3ed3649c49ca2b82349c49849c498a6600078f78f69c93600069c00069c1c782392782392782649882649800049c00049c1d8b8f0a30a3b8f)) (by decide) (by decide) (by decide +kernel) (verified_append group1112_0 (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro))

end Rowsffffffffcccccccch11

end SixInput128114
