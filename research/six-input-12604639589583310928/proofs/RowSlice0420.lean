import RowSlice0419

namespace SixInput128114
open SynthesisBounds TableRestriction

namespace Rowsffffffffcccccccch11
def group1069_1States : List Position := (readCodes 3 0xd51c51f50).map (stepNumber 0xffffffffcccccccc nodeState1069)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group1069_1 : verifiedNodes 0xffffffffcccccccc target 7 group1069_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 18 [1120], .cut 33 [3074, 1060], .cut 42 [2112]] (by decide +kernel)

def nodeState1074 : Position := ([0xcccccccc, 0xafaf00008c8c, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x3333333300000000, 0x5050505040404040, 0x55ff55ff44cc44cc], 193166154173580, 281470681795788, 5787213826776645696, 2)

def group1074_0States : List Position := (readCodes 5 0x372371171331131).map (stepNumber 0xffffffffcccccccc nodeState1074)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group1074_0 : verifiedNodes 0xffffffffcccccccc target 6 group1074_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 4 [3074, 1060], .cut 3 [3074, 1060], .cut 56 [3074, 1061], .cut 108 [2112], .cut 108 [2112, 2053]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound1074 : excluded 0xffffffffcccccccc target 7 nodeState1074 :=
  joinSelected (ps := (group1074_0States ++ [])) (codes := (readCodes 58 0x7a0a2c69c82369c82392792782369c498498a6e49749882682349849cd3679779779879782b823797797a6e49879700078f78f69c93600069c00069c1c78239278239278264988264980007970007971d8b8f0a30a3b8f)) (by decide) (by decide) (by decide +kernel) (verified_append group1074_0 (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro))

def group1069_2States : List Position := (readCodes 25 0xe64d64c64f54e54d54c54f63e63663d63c63463d53953553f52b52e52652d52c52852452f51).map (stepNumber 0xffffffffcccccccc nodeState1069)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group1069_2 : verifiedNodes 0xffffffffcccccccc target 7 group1069_2States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 34 [2112, 1153], .cut 8 [1027], .cut 8 [3074, 1060], .cut 8 [3074, 1060], .cut 184 [3074], .cut 8 [1027], .cut 184 [3074], .cut 77 [1026], .cut 80 [3074], .cut 1 [1027, 1059], .cut 27 [3075], .cut 27 [3075], .cut 26 [67], .cut 106 [1088], .cut 27 [3075], .cut 26 [3139], .cut 27 [3075], .cut 56 [3074], .cut 64 [3074, 1060], .cut 16 [3073, 1059], .cut 64 [3074, 1060], .cut 64 [3074, 1060], .cut 1 [3074, 1060], .cut 1 [3074, 1060], .cut 1 [3074, 1060]] (by decide +kernel)

def group1069_3States : List Position := (readCodes 4 0xf65b65765f64).map (stepNumber 0xffffffffcccccccc nodeState1069)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group1069_3 : verifiedNodes 0xffffffffcccccccc target 7 group1069_3States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 16 [1026, 3106], .cut 26 [2051], .cut 56 [2], .cut 106 [1088]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound1069 : excluded 0xffffffffcccccccc target 8 nodeState1069 :=
  joinSelected (ps := ([nodeState1070] ++ (group1069_0States ++ ([nodeState1072] ++ (group1069_1States ++ ([nodeState1074] ++ (group1069_2States ++ (group1069_3States ++ [])))))))) (codes := (readCodes 104 0x3cf000a6ce3aa2c00082369c69c000823e3a823000a6c69c69c0008239268230009271c71c70009279269260008231c71c7000a6e69c69c00049800049800049869c498000a6e000a6e0000000000870000001c71c70007970007970007971c71c70000000001cf0001d81c71c700078fd3678f00078f1c71c70001d8d361d70000a31c71c7000b8f926b8f000b8f1c71c70000a39260a3)) (by decide) (by decide) (by decide +kernel) (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState1070] from ⟨nodeBound1070, True.intro⟩) (verified_append group1069_0 (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState1072] from ⟨nodeBound1072, True.intro⟩) (verified_append group1069_1 (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState1074] from ⟨nodeBound1074, True.intro⟩) (verified_append group1069_2 (verified_append group1069_3 (show verifiedNodes 0xffffffffcccccccc target 7 [] from True.intro))))))))

def nodeState1075 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x3333333300000000, 0x5050505040404040, 0x5555555544444444, 0x55ff55ff44cc44cc], 5787213826776645696, 1085102592520621068, 6148914690950186052, 3)

def group1075_0States : List Position := (readCodes 2 0x550450).map (stepNumber 0xffffffffcccccccc nodeState1075)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group1075_0 : verifiedNodes 0xffffffffcccccccc target 7 group1075_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 62 [1027], .cut 120 [2144]] (by decide +kernel)

def nodeState1076 : Position := ([0x8c8c8c8c, 0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x3333333300000000, 0x5555555544444444, 0x55ff55ff44cc44cc], 2358021260, 3435973836, 5787213826776645696, 2)

def group1076_0States : List Position := (readCodes 2 0x330130).map (stepNumber 0xffffffffcccccccc nodeState1076)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group1076_0 : verifiedNodes 0xffffffffcccccccc target 6 group1076_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 69 [1027], .cut 8 [1027]] (by decide +kernel)

def nodeState1077 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x333333338c8c8c8c, 0x5555555544444444, 0x55ff55ff44cc44cc], 3689348816240938124, 2358021260, 3689348813882916864, 1)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound1077 : excluded 0xffffffffcccccccc target 6 nodeState1077 :=
  joinSelected (ps := []) (codes := (readCodes 77 0x69ca6c823823a6c8248231c71c7a6e4d84d8a6e498498bab4d80870874d89234dc926797b2679782b823797797ba34d87972dc78f78f2dc1d878f78f1d878f1d81d878f78f0d82dc78f7877871d878f3eeb8fb8f3ee1e6b8fb8fd18b8f0a3907907b8f0e64d8b8fb87b87797b8f78fb8f78fa5c)) (by decide) (by decide) (by decide +kernel) (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro)

def group1076_1States : List Position := (readCodes 8 0x371071361370270170070360).map (stepNumber 0xffffffffcccccccc nodeState1076)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group1076_1 : verifiedNodes 0xffffffffcccccccc target 6 group1076_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 26 [1027], .cut 129 [69], .cut 56 [1029], .cut 8 [2053], .cut 36 [1088, 6], .cut 18 [3232, 1153], .cut 35 [69], .cut 36 [1088, 6]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound1076 : excluded 0xffffffffcccccccc target 7 nodeState1076 :=
  joinSelected (ps := (group1076_0States ++ ([nodeState1077] ++ (group1076_1States ++ [])))) (codes := (readCodes 83 0x69ca6c823823a6c824823823863a6e4d84d8a6e498498bab4d84d88668234d84dc926797b2679782b823797797ba34d87972dc78f78f2dc1d878f78f1d878f83382378f78f0d82dc78f7877871d878f000b8fb8f000000b8fb8f9260000000000000009261c71c70000870874d88660007970007971d878f1d878f0a3)) (by decide) (by decide) (by decide +kernel) (verified_append group1076_0 (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState1077] from ⟨nodeBound1077, True.intro⟩) (verified_append group1076_1 (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro))))

def group1075_1States : List Position := (readCodes 25 0x564464754654554454773673573473953553b52752352652552852452052751651551451750).map (stepNumber 0xffffffffcccccccc nodeState1075)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group1075_1 : verifiedNodes 0xffffffffcccccccc target 7 group1075_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 72 [1120], .cut 6 [4, 1060], .cut 34 [1120], .cut 6 [2052, 1060], .cut 34 [1120], .cut 8 [1027], .cut 8 [1027], .cut 8 [3074, 1060], .cut 184 [3074], .cut 8 [1027], .cut 106 [1091], .cut 80 [3074], .cut 77 [1026], .cut 1 [1027, 1059], .cut 27 [3075], .cut 26 [67], .cut 27 [], .cut 26 [3139], .cut 8 [3074], .cut 64 [1027], .cut 16 [1026, 3106], .cut 64 [1027], .cut 64 [3074, 1060], .cut 64 [3074, 1060], .cut 66 [3074, 1060]] (by decide +kernel)

def group1075_2States : List Position := (readCodes 13 0xb76776b75775375b65765774674574474764664).map (stepNumber 0xffffffffcccccccc nodeState1075)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group1075_2 : verifiedNodes 0xffffffffcccccccc target 7 group1075_2States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 64 [3074, 1060], .cut 64 [3074, 1060], .cut 1 [3074], .cut 1 [3074, 1060], .cut 1 [3074], .cut 16 [1026, 3106], .cut 26 [1027], .cut 1 [2, 1060], .cut 56 [2], .cut 26 [2051], .cut 56 [2], .cut 1 [2051, 3107], .cut 56 [3074]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound1075 : excluded 0xffffffffcccccccc target 8 nodeState1075 :=
  joinSelected (ps := (group1075_0States ++ ([nodeState1076] ++ (group1075_1States ++ (group1075_2States ++ []))))) (codes := (readCodes 96 0x69c0000000000000001c7a6c000a6c823000823823000823a6c000a6c864000824823000823823000823864000863823000823927000927927000927823000823a6e000a6e4d80004d84d80004d8a6e000a6e0000000870000000007970007977970007970000000001d80001d878f00078f78f00078f1d80001d80a30000a3b8f000b8fb8f000b8f0a30000a3)) (by decide) (by decide) (by decide +kernel) (verified_append group1075_0 (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState1076] from ⟨nodeBound1076, True.intro⟩) (verified_append group1075_1 (verified_append group1075_2 (show verifiedNodes 0xffffffffcccccccc target 7 [] from True.intro)))))

def group1068_2States : List Position := (readCodes 23 0xf65b65765f64764e64664d64564c64464f54e54d54c54f63763e63663d63563c63463).map (stepNumber 0xffffffffcccccccc nodeState1068)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group1068_2 : verifiedNodes 0xffffffffcccccccc target 8 group1068_2States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 54 [], .cut 106 [], .cut 27 [], .cut 27 [3075], .cut 46 [], .cut 195 [], .cut 27 [], .cut 106 [], .cut 64 [1027], .cut 66 [1027], .cut 64 [1027], .cut 64 [1027], .cut 1 [], .cut 1 [1027], .cut 1 [1027], .cut 1 [1027], .cut 1 [], .cut 1 [1027], .cut 16 [1026], .cut 16 [1026], .cut 1 [2051], .cut 56 [], .cut 56 []] (by decide +kernel)

end Rowsffffffffcccccccch11

end SixInput128114
