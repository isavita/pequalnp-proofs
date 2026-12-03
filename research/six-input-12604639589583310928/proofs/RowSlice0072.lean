import RowSlice0071

namespace SixInput128114
open SynthesisBounds TableRestriction

namespace Rowsffffffffc0c0c0c0h9
def group0_1States : List Position := (readCodes 25 0xc32f51e51d51c51f41e41d41c41f31e31d31c31f21e21d21c21f50e50d50c50d40940540d30).map (stepNumber 0xffffffffc0c0c0c0 nodeState0)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group0_1 : verifiedNodes 0xffffffffc0c0c0c0 target 7 group0_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 0 [], .cut 16 [], .cut 16 [], .cut 0 [], .cut 3 [], .cut 12 [], .cut 3 [], .cut 13 [], .cut 1 [], .cut 1 [], .cut 1 [], .cut 1 [], .cut 6 [], .cut 7 [], .cut 4 [], .cut 6 [], .cut 6 [], .cut 8 [], .cut 5 [], .cut 6 [], .cut 3 [], .cut 2 [], .cut 3 [], .cut 2 [], .cut 1 []] (by decide +kernel)

def group0_2States : List Position := (readCodes 16 0xc53f43e43d43c43f52e52d52c52f42e42d42c42f32e32d32).map (stepNumber 0xffffffffc0c0c0c0 nodeState0)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group0_2 : verifiedNodes 0xffffffffc0c0c0c0 target 7 group0_2States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 1 [], .cut 1 [], .cut 1 [], .cut 1 [], .cut 1 [], .cut 1 [], .cut 1 [], .cut 1 [], .cut 1 [], .cut 1 [], .cut 1 [], .cut 1 [], .cut 1 [], .cut 9 [], .cut 1 [], .cut 6 []] (by decide +kernel)

def nodeState4 : Position := ([0xc0c0c0c0, 0xffff0000c0c0, 0xff00ff00c000c0, 0xf0f0f0f00000000, 0x3333333300000000, 0x5555555540404040, 0x5f5f5f5f40404040], 6872316419095150656, 1085102592318504960, 6148914690882814016, 1)

def group4_0States : List Position := (readCodes 17 0x653b62762362662562862462062761661561461760660560460).map (stepNumber 0xffffffffc0c0c0c0 nodeState4)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group4_0 : verifiedNodes 0xffffffffc0c0c0c0 target 6 group4_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 1 [4], .cut 12 [], .cut 1 [2052], .cut 13 [], .cut 4 [], .cut 7 [], .cut 4 [], .cut 7 [], .cut 1 [], .cut 1 [], .cut 1 [1026], .cut 1 [1026], .cut 1 [], .cut 17 [], .cut 1 [1026], .cut 17 [], .cut 6 []] (by decide +kernel)

def nodeState5 : Position := ([0xc0c0c0c0, 0xffff0000c0c0, 0xff00ff00c000c0, 0x3333333300000000, 0x5050505040404040, 0x5555555540404040, 0x5f5f5f5f40404040], 5787213826776645696, 1085102592318504960, 6148914690882814016, 3)

def group5_0States : List Position := (readCodes 2 0x364063).map (stepNumber 0xffffffffc0c0c0c0 nodeState5)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group5_0 : verifiedNodes 0xffffffffc0c0c0c0 target 5 group5_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 1 [3074], .cut 1 []] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound5 : excluded 0xffffffffc0c0c0c0 target 6 nodeState5 :=
  joinSelected (ps := (group5_0States ++ [])) (codes := (readCodes 27 0x826000bac866823823000824823823863823923827823c7a797797ba31d878f78f1d81e8b8fb8f1e8)) (by decide) (by decide) (by decide +kernel) (verified_append group5_0 (show verifiedNodes 0xffffffffc0c0c0c0 target 5 [] from True.intro))

def group4_1States : List Position := (readCodes 1 0x763).map (stepNumber 0xffffffffc0c0c0c0 nodeState4)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group4_1 : verifiedNodes 0xffffffffc0c0c0c0 target 6 group4_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 1 [3074]] (by decide +kernel)

def nodeState6 : Position := ([0xc0c0c0c0, 0xffff0000c0c0, 0xff00ff00c000c0, 0x3333333300000000, 0x5050505040404040, 0x5555555540404040, 0x5f5f5f5f40404040], 5787213826776645696, 1085102592318504960, 6872316419095150656, 3)

def group6_0States : List Position := (readCodes 2 0x364063).map (stepNumber 0xffffffffc0c0c0c0 nodeState6)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group6_0 : verifiedNodes 0xffffffffc0c0c0c0 target 5 group6_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 1 [3074], .cut 1 []] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound6 : excluded 0xffffffffc0c0c0c0 target 6 nodeState6 :=
  joinSelected (ps := (group6_0States ++ [])) (codes := (readCodes 27 0x826000bac866823823000824823823863823923827823c7a797797ba31d878f78f1d81e8b8fb8f1e8)) (by decide) (by decide) (by decide +kernel) (verified_append group6_0 (show verifiedNodes 0xffffffffc0c0c0c0 target 5 [] from True.intro))

def group4_2States : List Position := (readCodes 9 0x764364664564864464064654454).map (stepNumber 0xffffffffc0c0c0c0 nodeState4)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group4_2 : verifiedNodes 0xffffffffc0c0c0c0 target 6 group4_2States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 6 [], .cut 6 [], .cut 1 [], .cut 1 [], .cut 1 [1026], .cut 1 [1026], .cut 1 [], .cut 9 [3073], .cut 9 [3073]] (by decide +kernel)

def nodeState7 : Position := ([0xc0c0c0c0, 0xffff0000c0c0, 0xff00ff00c000c0, 0xf0f0f0f00000000, 0x4c4c4c4c40404040, 0x5555555540404040, 0x5f5f5f5f40404040], 5497853135491711040, 3689348813882916864, 6872316419095150656, 3)

def group7_0States : List Position := (readCodes 1 0x364).map (stepNumber 0xffffffffc0c0c0c0 nodeState7)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group7_0 : verifiedNodes 0xffffffffc0c0c0c0 target 5 group7_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 1 []] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound7 : excluded 0xffffffffc0c0c0c0 target 6 nodeState7 :=
  joinSelected (ps := (group7_0States ++ [])) (codes := (readCodes 22 0x92600086382382382482392382382782379779782b1d878f78f1d8907907b8f823)) (by decide) (by decide) (by decide +kernel) (verified_append group7_0 (show verifiedNodes 0xffffffffc0c0c0c0 target 5 [] from True.intro))

def group4_3States : List Position := (readCodes 2 0xb65765).map (stepNumber 0xffffffffc0c0c0c0 nodeState4)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group4_3 : verifiedNodes 0xffffffffc0c0c0c0 target 6 group4_3States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 1 [2050], .cut 6 []] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound4 : excluded 0xffffffffc0c0c0c0 target 7 nodeState4 :=
  joinSelected (ps := (group4_0States ++ ([nodeState5] ++ (group4_1States ++ ([nodeState6] ++ (group4_2States ++ ([nodeState7] ++ (group4_3States ++ [])))))))) (codes := (readCodes 72 0x1c7000000000823000823823000823000000000864e3a824823000823823e3a823864000863000000866000e3ae3abab000bab0000000007970007977970007970000000001d80001d878f00078f78f00078f1d80001d81e80001e8b8f000b8fb8f000b8f1e80001e8)) (by decide) (by decide) (by decide +kernel) (verified_append group4_0 (verified_append (show verifiedNodes 0xffffffffc0c0c0c0 target 6 [nodeState5] from ⟨nodeBound5, True.intro⟩) (verified_append group4_1 (verified_append (show verifiedNodes 0xffffffffc0c0c0c0 target 6 [nodeState6] from ⟨nodeBound6, True.intro⟩) (verified_append group4_2 (verified_append (show verifiedNodes 0xffffffffc0c0c0c0 target 6 [nodeState7] from ⟨nodeBound7, True.intro⟩) (verified_append group4_3 (show verifiedNodes 0xffffffffc0c0c0c0 target 6 [] from True.intro))))))))

def group0_3States : List Position := (readCodes 1 0xe53).map (stepNumber 0xffffffffc0c0c0c0 nodeState0)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group0_3 : verifiedNodes 0xffffffffc0c0c0c0 target 7 group0_3States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 6 []] (by decide +kernel)

def nodeState8 : Position := ([0xc0c0c0c0, 0xffff0000c0c0, 0xff00ff00c000c0, 0xf0f0f0f00000000, 0x3333333300000000, 0x5050505040404040, 0x5555555540404040], 5787213826776645696, 1085102592318504960, 6148914690882814016, 3)

def group8_0States : List Position := (readCodes 13 0x553752652552452751651551451750650550450).map (stepNumber 0xffffffffc0c0c0c0 nodeState8)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group8_0 : verifiedNodes 0xffffffffc0c0c0c0 target 6 group8_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 1 [4], .cut 13 [], .cut 1 [2052], .cut 13 [], .cut 4 [], .cut 7 [], .cut 4 [], .cut 7 [], .cut 1 [], .cut 1 [3074], .cut 1 [], .cut 1 [3074], .cut 1 [1026]] (by decide +kernel)

def nodeState9 : Position := ([0xc0c0c0c0, 0xffff0000c0c0, 0xff00ff00c000c0, 0x3333333300000000, 0x5050505040404040, 0x5555555540404040, 0x5f5f5f5f40404040], 6872316419095150656, 1085102592318504960, 5787213826776645696, 1)

def group9_0States : List Position := (readCodes 2 0x364063).map (stepNumber 0xffffffffc0c0c0c0 nodeState9)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group9_0 : verifiedNodes 0xffffffffc0c0c0c0 target 5 group9_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 1 [3074], .cut 1 []] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound9 : excluded 0xffffffffc0c0c0c0 target 6 nodeState9 :=
  joinSelected (ps := (group9_0States ++ [])) (codes := (readCodes 27 0x826000bac866823823000824823823863823923827823866797797a661d878f78f1d81e8b8fb8f1e4)) (by decide) (by decide) (by decide +kernel) (verified_append group9_0 (show verifiedNodes 0xffffffffc0c0c0c0 target 5 [] from True.intro))

def group8_1States : List Position := (readCodes 8 0xb65765664464754654554454).map (stepNumber 0xffffffffc0c0c0c0 nodeState8)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group8_1 : verifiedNodes 0xffffffffc0c0c0c0 target 6 group8_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 1 [], .cut 9 [1025], .cut 1 [], .cut 1 [3074], .cut 6 [], .cut 6 [], .cut 6 [], .cut 1 [2]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound8 : excluded 0xffffffffc0c0c0c0 target 7 nodeState8 :=
  joinSelected (ps := (group8_0States ++ ([nodeState9] ++ (group8_1States ++ [])))) (codes := (readCodes 66 0x1c7864e3a824823000823823e3a823864000863823000823927000927927000927823000823000000babc7a000c7a797000797797000797c7a000c7a1d80001d878f00078f78f00078f1d80001d81e80001e8b8f000b8fb8f000b8f1e80001e8)) (by decide) (by decide) (by decide +kernel) (verified_append group8_0 (verified_append (show verifiedNodes 0xffffffffc0c0c0c0 target 6 [nodeState9] from ⟨nodeBound9, True.intro⟩) (verified_append group8_1 (show verifiedNodes 0xffffffffc0c0c0c0 target 6 [] from True.intro))))

end Rowsffffffffc0c0c0c0h9

end SixInput128114
