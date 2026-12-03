import RowSlice0426

namespace SixInput128114
open SynthesisBounds TableRestriction

namespace Rowsffffffffcccccccch11
def group1105_2States : List Position := (readCodes 25 0xd65965565165c65f64e64d64c64f54e54d54c54d53953553f52e52a52652d52952c52452f51).map (stepNumber 0xffffffffcccccccc nodeState1105)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group1105_2 : verifiedNodes 0xffffffffcccccccc target 7 group1105_2States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 34 [2112, 2177], .cut 8 [3075], .cut 8 [3074, 3108], .cut 77 [1026], .cut 80 [3074], .cut 8 [3075], .cut 41 [3074], .cut 41 [3074], .cut 41 [3074], .cut 1 [3075, 1059], .cut 27 [1027], .cut 27 [1027], .cut 64 [3074, 3108], .cut 16 [3073, 3107], .cut 64 [3074, 3108], .cut 64 [3074, 3108], .cut 1 [3074, 3108], .cut 16 [3073, 3107], .cut 1 [3074, 3108], .cut 1 [3075, 3107], .cut 41 [3074], .cut 8 [3075], .cut 41 [3074], .cut 8 [3075], .cut 41 [3074]] (by decide +kernel)

def group1105_3States : List Position := (readCodes 4 0xf65765e65a65).map (stepNumber 0xffffffffcccccccc nodeState1105)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group1105_3 : verifiedNodes 0xffffffffcccccccc target 7 group1105_3States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 8 [3075], .cut 8 [3074, 3108], .cut 26 [], .cut 26 [3075]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound1105 : excluded 0xffffffffcccccccc target 8 nodeState1105 :=
  joinSelected (ps := ([nodeState1106] ++ (group1105_0States ++ ([nodeState1109] ++ (group1105_1States ++ ([nodeState1111] ++ ([nodeState1112] ++ (group1105_2States ++ (group1105_3States ++ []))))))))) (codes := (readCodes 100 0x1c70001c700000069c3cf0000000000000001c769c1c7000823e3a823000a2b69c69c000a2be3aa2b00082369c69c0008239268230009271c71c70009279269260008231c71c700000000008700049c1c71c70000000003c70000001c71c700049c00049c0001d81c71c700078fd3678f00078f1c71c70001d8d361d70000a31c71c7000b8f926b8f000b8f1c71c70000a39260a3)) (by decide) (by decide) (by decide +kernel) (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState1106] from ⟨nodeBound1106, True.intro⟩) (verified_append group1105_0 (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState1109] from ⟨nodeBound1109, True.intro⟩) (verified_append group1105_1 (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState1111] from ⟨nodeBound1111, True.intro⟩) (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState1112] from ⟨nodeBound1112, True.intro⟩) (verified_append group1105_2 (verified_append group1105_3 (show verifiedNodes 0xffffffffcccccccc target 7 [] from True.intro)))))))))

def nodeState1113 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x3333333300000000, 0x5050505040404040, 0x5500550044004400, 0x5555555544444444], 5787213826776645696, 1085102592520621068, 6148914690950186052, 3)

def group1113_0States : List Position := (readCodes 2 0x550450).map (stepNumber 0xffffffffcccccccc nodeState1113)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group1113_0 : verifiedNodes 0xffffffffcccccccc target 7 group1113_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 62 [3075], .cut 120 [1120]] (by decide +kernel)

def nodeState1114 : Position := ([0x8c8c8c8c, 0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x3333333300000000, 0x5500550044004400, 0x5555555544444444], 2358021260, 3435973836, 5787213826776645696, 2)

def nodeState1115 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x333333338c8c8c8c, 0x5500550044004400, 0x5555555544444444], 3689348816240938124, 2358021260, 3689348813882916864, 1)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound1115 : excluded 0xffffffffcccccccc target 6 nodeState1115 :=
  joinSelected (ps := []) (codes := (readCodes 77 0x69c8248231c71c7823a2ba2b823498498bab4d84d8babbab4d80870874d892349c9264dc7978234dc4dca644d84dc4d8a661d878f78f1d81d878f78f1d878f1d81d878f78f0d82dc78f78f1d81d878f1e6b8fb8fd181e6b8fb8f1e6b8f0a3907907b8f0e64d8b8fb8f1e64dcb8f78fb8f78fa5c)) (by decide) (by decide) (by decide +kernel) (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro)

def group1114_0States : List Position := (readCodes 8 0x371361061370360260160060).map (stepNumber 0xffffffffcccccccc nodeState1114)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group1114_0 : verifiedNodes 0xffffffffcccccccc target 6 group1114_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 26 [], .cut 41 [1029], .cut 8 [2053], .cut 26 [3075], .cut 26 [3075], .cut 112 [69], .cut 9 [3074, 2054], .cut 18 [3232, 2177]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound1114 : excluded 0xffffffffcccccccc target 7 nodeState1114 :=
  joinSelected (ps := ([nodeState1115] ++ (group1114_0States ++ []))) (codes := (readCodes 83 0x69c824823823863823a2ba2b823498498bab4d84d8babbab4d84d88668234d849c9264dc7974dca2b8234dc4d84dc4d8a661d878f78f1d81d878f78f1d878f83382378f78f0d82dc78f78f1d81d878f000b8fb8f926000b8fb8f0000009261c71c70000000000000000870874d88664dcc7a4dcc7a1d878f1d878f0a3)) (by decide) (by decide) (by decide +kernel) (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState1115] from ⟨nodeBound1115, True.intro⟩) (verified_append group1114_0 (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro)))

def group1113_1States : List Position := (readCodes 25 0x574474764664564464754654554454953553752a52652252952552152452751651551451750).map (stepNumber 0xffffffffcccccccc nodeState1113)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group1113_1 : verifiedNodes 0xffffffffcccccccc target 7 group1113_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 72 [2144], .cut 6 [4, 3108], .cut 34 [2144], .cut 6 [2052, 3108], .cut 34 [2144], .cut 8 [3075], .cut 77 [], .cut 80 [3074], .cut 77 [1026], .cut 8 [3075], .cut 8 [3075], .cut 41 [3074], .cut 41 [3074], .cut 1 [3075, 1059], .cut 27 [1027], .cut 64 [3075], .cut 16 [3074, 3106], .cut 64 [3075], .cut 64 [3074, 3108], .cut 1 [3074], .cut 16 [3073, 3107], .cut 1 [3074], .cut 1 [3075, 3107], .cut 64 [3074, 3108], .cut 66 [3074, 3108]] (by decide +kernel)

def group1113_2States : List Position := (readCodes 18 0xb76776b75775b65765365a65665265965565165865465065774674).map (stepNumber 0xffffffffcccccccc nodeState1113)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group1113_2 : verifiedNodes 0xffffffffcccccccc target 7 group1113_2States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 64 [3074, 3108], .cut 64 [3074, 3108], .cut 8 [3074], .cut 8 [3074], .cut 41 [3074], .cut 8 [3075], .cut 41 [3074], .cut 8 [3075], .cut 8 [], .cut 8 [3074], .cut 8 [3075], .cut 41 [2], .cut 26 [], .cut 41 [2], .cut 26 [3075], .cut 1 [2, 3108], .cut 41 [3074], .cut 1 [3, 3107]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound1113 : excluded 0xffffffffcccccccc target 8 nodeState1113 :=
  joinSelected (ps := (group1113_0States ++ ([nodeState1114] ++ (group1113_1States ++ (group1113_2States ++ []))))) (codes := (readCodes 93 0x69c0000001c7000000000000000000000000000000000000864000824823000823823000823864000863823000823a2b000a2ba2b000a2b8230008238230008239270009279270009278230008230000000874dc0004dc0000000000000000004dc0004dc1d80001d878f00078f78f00078f1d80001d80a30000a3b8f000b8fb8f000b8f0a30000a3)) (by decide) (by decide) (by decide +kernel) (verified_append group1113_0 (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState1114] from ⟨nodeBound1114, True.intro⟩) (verified_append group1113_1 (verified_append group1113_2 (show verifiedNodes 0xffffffffcccccccc target 7 [] from True.intro)))))

def group1078_5States : List Position := (readCodes 15 0xf65b65765f64e64d64c64f54754e54654d54554c54454).map (stepNumber 0xffffffffcccccccc nodeState1078)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group1078_5 : verifiedNodes 0xffffffffcccccccc target 8 group1078_5States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 1 [], .cut 1 [3075], .cut 16 [3074], .cut 16 [3074], .cut 1 [], .cut 1 [3075], .cut 1 [3075], .cut 1 [3075], .cut 64 [3075], .cut 66 [3075], .cut 64 [3075], .cut 64 [3075], .cut 41 [], .cut 1 [3], .cut 41 []] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound1078 : excluded 0xffffffffcccccccc target 9 nodeState1078 :=
  joinSelected (ps := (group1078_0States ++ ([nodeState1079] ++ (group1078_1States ++ ([nodeState1090] ++ (group1078_2States ++ ([nodeState1097] ++ (group1078_3States ++ ([nodeState1101] ++ (group1078_4States ++ ([nodeState1105] ++ ([nodeState1113] ++ (group1078_5States ++ []))))))))))))) (codes := (readCodes 120 0x3cf0008649268240008231c71c70008239268230008641c71c7000823000823000a2b000a2b000a2b000a2b0008230008230004d80004980000871c70870000870000870004d81c70c700008700008700028f00028f00028f00028f0000870000870000878230870008669278660008668238230000879270870000000007970001d80001d800078f00078f00078f00078f0001d80001d80000a30000a3000b8f000b8f000b8f000b8f0000a30000a3)) (by decide) (by decide) (by decide +kernel) (verified_append group1078_0 (verified_append (show verifiedNodes 0xffffffffcccccccc target 8 [nodeState1079] from ⟨nodeBound1079, True.intro⟩) (verified_append group1078_1 (verified_append (show verifiedNodes 0xffffffffcccccccc target 8 [nodeState1090] from ⟨nodeBound1090, True.intro⟩) (verified_append group1078_2 (verified_append (show verifiedNodes 0xffffffffcccccccc target 8 [nodeState1097] from ⟨nodeBound1097, True.intro⟩) (verified_append group1078_3 (verified_append (show verifiedNodes 0xffffffffcccccccc target 8 [nodeState1101] from ⟨nodeBound1101, True.intro⟩) (verified_append group1078_4 (verified_append (show verifiedNodes 0xffffffffcccccccc target 8 [nodeState1105] from ⟨nodeBound1105, True.intro⟩) (verified_append (show verifiedNodes 0xffffffffcccccccc target 8 [nodeState1113] from ⟨nodeBound1113, True.intro⟩) (verified_append group1078_5 (show verifiedNodes 0xffffffffcccccccc target 8 [] from True.intro)))))))))))))

end Rowsffffffffcccccccch11

end SixInput128114
