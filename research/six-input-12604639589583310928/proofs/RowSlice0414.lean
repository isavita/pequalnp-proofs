import RowSlice0413

namespace SixInput128114
open SynthesisBounds TableRestriction

namespace Rowsffffffffcccccccch11
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound1038 : excluded 0xffffffffcccccccc target 7 nodeState1038 :=
  joinSelected (ps := (group1038_0States ++ ([nodeState1039] ++ (group1038_1States ++ ([nodeState1040] ++ []))))) (codes := (readCodes 79 0x82469c82369c69cb2e69cb2e82300082300049849869c4d84d88668234d8bab49c49c9264dc4dc82b8234dc7974d84dca661d878f78f1d878f83382378f78f1d81d878f78f0d82dc78f78f1d81d878f69cb8fb8f92669c9261c71c70000000000000000870874d88664dcc7a4dcc7a1d878f1d878f0a3)) (by decide) (by decide) (by decide +kernel) (verified_append group1038_0 (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState1039] from ⟨nodeBound1039, True.intro⟩) (verified_append group1038_1 (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState1040] from ⟨nodeBound1040, True.intro⟩) (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro)))))

def group1037_1States : List Position := (readCodes 19 0x954854454054963563762a62662262962562162462761661561461760).map (stepNumber 0xffffffffcccccccc nodeState1037)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group1037_1 : verifiedNodes 0xffffffffcccccccc target 7 group1037_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 72 [1091], .cut 6 [4, 1124], .cut 34 [1091], .cut 6 [2052, 1124], .cut 34 [1091], .cut 8 [], .cut 38 [], .cut 80 [3074], .cut 77 [1026], .cut 8 [], .cut 8 [], .cut 8 [3074], .cut 8 [3074], .cut 1 [1091, 1059], .cut 27 [1091], .cut 1 [3074], .cut 1 [1091, 3107], .cut 1 [3074], .cut 1 [1091, 3107]] (by decide +kernel)

def nodeState1041 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xccc0ccc0ccc0ccc, 0xf0f0f0f0c0c0c0c, 0x5050505040404040, 0x5555555544444444], 922126094231669964, 1152657617735912652, 3689348813882916864, 2)

def group1041_0States : List Position := (readCodes 8 0xb65765753653553453730530).map (stepNumber 0xffffffffcccccccc nodeState1041)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group1041_0 : verifiedNodes 0xffffffffcccccccc target 6 group1041_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 9 [3074], .cut 9 [1061, 3107], .cut 8 [3137], .cut 161 [1025], .cut 8 [3137], .cut 8 [3137, 3107], .cut 26 [1091, 2112], .cut 1 [2, 1124, 2144]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound1041 : excluded 0xffffffffcccccccc target 7 nodeState1041 :=
  joinSelected (ps := (group1041_0States ++ [])) (codes := (readCodes 75 0x1c786469c69c823e3a82382369c69c864e3a8248230008239270009279270009278230008239274d84d88238668238234d84d8927866866c7a8237974dca2b7974dc8234dcc7aa2b82b78f82378f1d8c331d81d88231d878fc3378fb0f0009070a38239070a30000a3b0f823b0f)) (by decide) (by decide) (by decide +kernel) (verified_append group1041_0 (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro))

def group1037_2States : List Position := (readCodes 25 0x565465b74a74674274974874474074b64764364a64664264964564164864464064b54a54654).map (stepNumber 0xffffffffcccccccc nodeState1037)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group1037_2 : verifiedNodes 0xffffffffcccccccc target 7 group1037_2States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 55 [2], .cut 16 [1058, 3106], .cut 1 [3074], .cut 8 [], .cut 8 [], .cut 8 [3074], .cut 8 [1026], .cut 8 [1026], .cut 27 [], .cut 8 [], .cut 8 [], .cut 8 [3074], .cut 8 [3074], .cut 8 [3074], .cut 8 [3074], .cut 26 [3], .cut 79 [1091], .cut 26 [3], .cut 27 [], .cut 27 [], .cut 27 [1091], .cut 27 [], .cut 8 [3074], .cut 64 [1091], .cut 16 [1058, 3106]] (by decide +kernel)

def group1037_3States : List Position := (readCodes 4 0xb76776765665).map (stepNumber 0xffffffffcccccccc nodeState1037)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group1037_3 : verifiedNodes 0xffffffffcccccccc target 7 group1037_3States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 64 [1091], .cut 64 [1091, 3107], .cut 26 [1091], .cut 1 [2, 1124]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound1037 : excluded 0xffffffffcccccccc target 8 nodeState1037 :=
  joinSelected (ps := (group1037_0States ++ ([nodeState1038] ++ (group1037_1States ++ ([nodeState1041] ++ (group1037_2States ++ (group1037_3States ++ []))))))) (codes := (readCodes 102 0x1c7864e3a82482369c69c823e3a82386469c69c82300082392700092792700092782300082300069c69c00000000000069c69c0000000000000000000000000000000000000000000000008238230000000000008238230000000000000000874dc0004dc0000000000000000004dc0004dc1d80001d878f00078f78f00078f1d80001d80a30000a3b8f000b8fb8f000b8f0a30000a3)) (by decide) (by decide) (by decide +kernel) (verified_append group1037_0 (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState1038] from ⟨nodeBound1038, True.intro⟩) (verified_append group1037_1 (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState1041] from ⟨nodeBound1041, True.intro⟩) (verified_append group1037_2 (verified_append group1037_3 (show verifiedNodes 0xffffffffcccccccc target 7 [] from True.intro)))))))

def group1036_2States : List Position := (readCodes 6 0xd54954c54854454054).map (stepNumber 0xffffffffcccccccc nodeState1036)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group1036_2 : verifiedNodes 0xffffffffcccccccc target 8 group1036_2States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 1 [], .cut 1 [1091], .cut 1 [], .cut 1 [1091], .cut 1 [1091], .cut 1 [1091]] (by decide +kernel)

def nodeState1042 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xccc0ccc0ccc0ccc, 0xf0f0f0f0c0c0c0c, 0x5555555544444444], 922126094231669964, 1152657617735912652, 3689348813882916864, 2)

def group1042_0States : List Position := (readCodes 5 0x730e30d30530c30).map (stepNumber 0xffffffffcccccccc nodeState1042)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group1042_0 : verifiedNodes 0xffffffffcccccccc target 7 group1042_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 51 [2082], .cut 9 [], .cut 55 [], .cut 55 [], .cut 9 [1061]] (by decide +kernel)

def nodeState1043 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xccc0ccc00000000, 0xccc0ccc0ccc0ccc, 0xf0f0f0f0c0c0c0c, 0x5555555544444444], 922126094016970752, 3435973836, 922126094231669964, 3)

def group1043_0States : List Position := (readCodes 4 0xa50950930530).map (stepNumber 0xffffffffcccccccc nodeState1043)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group1043_0 : verifiedNodes 0xffffffffcccccccc target 6 group1043_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 9 [2115, 1088], .cut 29 [1091, 64], .cut 160 [2113], .cut 51 [2082]] (by decide +kernel)

def nodeState1044 : Position := ([0xcccccccc, 0xffff0000cccc, 0xffffff00cccccc, 0xccc0ccc00000000, 0xccc0ccc0ccc0ccc, 0xf0f0f0f0c0c0c0c, 0x5555555544444444], 72057589756382412, 281470681795788, 71777214291247308, 1)

def group1044_0States : List Position := (readCodes 8 0x163353153232132341231131).map (stepNumber 0xffffffffcccccccc nodeState1044)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group1044_0 : verifiedNodes 0xffffffffcccccccc target 5 group1044_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 7 [2148, 1124, 2144], .cut 53 [1155, 1124, 2144], .cut 82 [1091, 64, 3079], .cut 7 [1091, 2112, 2214], .cut 53 [1155, 1124, 2144], .cut 8 [1124, 3170], .cut 25 [1124, 102, 1157, 2176], .cut 36 [1124, 1124, 2144]] (by decide +kernel)

def nodeState1045 : Position := ([0xcccccccc, 0xffff0000cccc, 0xffffff00cccccc, 0xccc0ccc0ccc0ccc, 0xf0f0f0f0c0c0c0c, 0x5111511144444444], 5841539326277862468, 922126094016970752, 6148914690950186052, 3)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound1045 : excluded 0xffffffffcccccccc target 5 nodeState1045 :=
  joinSelected (ps := []) (codes := (readCodes 24 0x4980870870c71c73c71c71cf08708f0878661c749c1c74dc1c769c1c71d71c790f1c7f20)) (by decide) (by decide) (by decide +kernel) (show verifiedNodes 0xffffffffcccccccc target 4 [] from True.intro)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound1044 : excluded 0xffffffffcccccccc target 6 nodeState1044 :=
  joinSelected (ps := (group1044_0States ++ ([nodeState1045] ++ []))) (codes := (readCodes 58 0x4980870870c71c73c71c71cf08708f0878660001c70001c70000870000878231c749c1c74dc0874dc0876977977974dcc7a4dc0000004dc1c769c1c71d70870970874870001d81d83d81d80000001d878f4dc90f90fc7a)) (by decide) (by decide) (by decide +kernel) (verified_append group1044_0 (verified_append (show verifiedNodes 0xffffffffcccccccc target 5 [nodeState1045] from ⟨nodeBound1045, True.intro⟩) (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro)))

def group1043_1States : List Position := (readCodes 10 0x441731a31631231931531131431721).map (stepNumber 0xffffffffcccccccc nodeState1043)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group1043_1 : verifiedNodes 0xffffffffcccccccc target 6 group1043_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 3 [1091, 2112, 3079], .cut 53 [1091, 2112], .cut 7 [1091, 2112], .cut 7 [1091, 2112], .cut 29 [1091, 64], .cut 53 [1091, 2112], .cut 53 [1091, 2112], .cut 29 [1091, 64], .cut 7 [1091, 2112], .cut 102 [2082, 3078]] (by decide +kernel)

def nodeState1046 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xccc0ccc00000000, 0xcccffff0ccccccc, 0xf0f0f0f0c0c0c0c, 0x5555555544444444], 922393494600600780, 281470681795788, 922126094231669964, 1)

def group1046_0States : List Position := (readCodes 1 0x40).map (stepNumber 0xffffffffcccccccc nodeState1046)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group1046_0 : verifiedNodes 0xffffffffcccccccc target 5 group1046_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 13 [2146, 1088, 1031]] (by decide +kernel)

end Rowsffffffffcccccccch11

end SixInput128114
