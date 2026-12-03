import RowSlice0421

namespace SixInput128114
open SynthesisBounds TableRestriction

namespace Rowsffffffffcccccccch11
def nodeState1085 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x3333333344004400, 0x5000500040004000, 0x5555555544444444], 5764695485038215168, 1085102592520621068, 6124988952853103616, 3)

def group1085_0States : List Position := (readCodes 2 0x254154).map (stepNumber 0xffffffffcccccccc nodeState1085)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group1085_0 : verifiedNodes 0xffffffffcccccccc target 5 group1085_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 9 [3, 1088], .cut 231 []] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound1085 : excluded 0xffffffffcccccccc target 6 nodeState1085 :=
  joinSelected (ps := (group1085_0States ++ [])) (codes := (readCodes 23 0xb2e69c1c78231c78230000008234980870870c728fba71d878f78f1d80a3b0fb0f0a3)) (by decide) (by decide) (by decide +kernel) (verified_append group1085_0 (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro))

def group1084_1States : List Position := (readCodes 1 0x563).map (stepNumber 0xffffffffcccccccc nodeState1084)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group1084_1 : verifiedNodes 0xffffffffcccccccc target 6 group1084_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 27 [1027, 2054, 1120]] (by decide +kernel)

def nodeState1086 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x3333333344004400, 0x5050505040404040, 0x5500550044004400], 5787213826776645696, 1085102592520621068, 6148914690950186052, 3)

def group1086_0States : List Position := (readCodes 1 0x165).map (stepNumber 0xffffffffcccccccc nodeState1086)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group1086_0 : verifiedNodes 0xffffffffcccccccc target 5 group1086_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 8 [5, 1088, 3141]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound1086 : excluded 0xffffffffcccccccc target 6 nodeState1086 :=
  joinSelected (ps := (group1086_0States ++ [])) (codes := (readCodes 25 0x1c7b2e0001c769c69ca2b8238231c79261c70871c73c71c749c1c778f1c71d71c7b0f1c70a3)) (by decide) (by decide) (by decide +kernel) (verified_append group1086_0 (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro))

def group1084_2States : List Position := (readCodes 6 0xb65765754654554454).map (stepNumber 0xffffffffcccccccc nodeState1084)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group1084_2 : verifiedNodes 0xffffffffcccccccc target 6 group1084_2States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 1 [3075, 6, 1120], .cut 16 [3074, 5], .cut 1 [3075, 6, 1120], .cut 9 [3, 1088], .cut 41 [5, 1088], .cut 41 [5, 1088]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound1084 : excluded 0xffffffffcccccccc target 7 nodeState1084 :=
  joinSelected (ps := (group1084_0States ++ ([nodeState1085] ++ (group1084_1States ++ ([nodeState1086] ++ (group1084_2States ++ [])))))) (codes := (readCodes 231 0xb2e8649268248231c71c78239268238641c71c7823000823a2b000a2ba2b000a2b8230008234d80004980871c70870870000874d81c70c708700008728f00028f28f00028f08700008708782308728f92728f28f82328f0879270870000003c70001c71c74dc0004dc000000ba74dc8234dcc7aa2ba2bc7a8238234dca2b4dc0000870874dc28f28f4dc08708700028f28f1d81c71c778fd3678f78f1c71c71d8d361d71d80001d878f00078f78f00078f1d80001d81d88231d878fc3378f78f82378f1d8c331d878f0870872dc4970972dc08708778f49748778f00078f1d84dc1d81d80001d878f4dc78f0e41c71c7b0f926b0fb0f1c71c70e49260e30a30000a3b0f000b0fb0f000b0f0a30000a30a3000b8fb0f823b0fb0f0009070a3823907b0f0870870a38660a30a3087087b0f866a0fb0f4dcb0f0a3c7a0a30a34dc4dcb0fc7ab0f4b378f78fb0fa7ab0fb0f78f78f4b3a7a4a3)) (by decide) (by decide) (by decide +kernel) (verified_append group1084_0 (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState1085] from ⟨nodeBound1085, True.intro⟩) (verified_append group1084_1 (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState1086] from ⟨nodeBound1086, True.intro⟩) (verified_append group1084_2 (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro))))))

def group1079_3States : List Position := (readCodes 25 0x963563b43843762662562462732532761a61661261961561161b70770370b60760360950550).map (stepNumber 0xffffffffcccccccc nodeState1079)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group1079_3 : verifiedNodes 0xffffffffcccccccc target 7 group1079_3States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 69 [3075], .cut 16 [3074, 5], .cut 41 [3077], .cut 9 [3], .cut 41 [3077], .cut 41 [3077], .cut 154 [], .cut 41 [3077], .cut 9 [3], .cut 9 [3], .cut 9 [3], .cut 112 [], .cut 112 [], .cut 112 [3075], .cut 9 [3], .cut 69 [3075], .cut 3 [3075, 6], .cut 4 [3075, 6], .cut 97 [2149], .cut 69 [], .cut 34 [2144, 6], .cut 50 [5, 3108], .cut 68 [3], .cut 56 [5], .cut 106 [2149]] (by decide +kernel)

def group1079_4States : List Position := (readCodes 7 0x664564464a73673973473).map (stepNumber 0xffffffffcccccccc nodeState1079)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group1079_4 : verifiedNodes 0xffffffffcccccccc target 7 group1079_4States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 41 [5], .cut 106 [2149], .cut 41 [5], .cut 41 [5], .cut 26 [3075, 6], .cut 58 [2053], .cut 171 [4]] (by decide +kernel)

def nodeState1087 : Position := ([0x44004400, 0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x3333333300000000, 0x5000500040004000, 0x5555555544444444], 5764695485038215168, 1085102592520621068, 6124988952853103616, 3)

def group1087_0States : List Position := (readCodes 6 0x261161360260160060).map (stepNumber 0xffffffffcccccccc nodeState1087)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group1087_0 : verifiedNodes 0xffffffffcccccccc target 6 group1087_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 26 [3075, 6], .cut 26 [3075], .cut 26 [], .cut 9 [], .cut 9 [3], .cut 112 [69]] (by decide +kernel)

def nodeState1088 : Position := ([0x44004400, 0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x5555555544444444, 0x7333733340004000], 8301105202128240640, 3689348813882916864, 5764695485038215168, 1)

def group1088_0States : List Position := (readCodes 2 0x360160).map (stepNumber 0xffffffffcccccccc nodeState1088)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group1088_0 : verifiedNodes 0xffffffffcccccccc target 5 group1088_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 26 [3075, 1026], .cut 9 []] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound1088 : excluded 0xffffffffcccccccc target 6 nodeState1088 :=
  joinSelected (ps := (group1088_0States ++ [])) (codes := (readCodes 24 0x1c78248231c708786628f0874dc82b8234dc1d878f78f1d80a3823907907000823000823)) (by decide) (by decide) (by decide +kernel) (verified_append group1088_0 (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro))

def group1087_1States : List Position := (readCodes 1 0x265).map (stepNumber 0xffffffffcccccccc nodeState1087)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group1087_1 : verifiedNodes 0xffffffffcccccccc target 6 group1087_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 1 [3075, 6]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound1087 : excluded 0xffffffffcccccccc target 7 nodeState1087 :=
  joinSelected (ps := (group1087_0States ++ ([nodeState1088] ++ (group1087_1States ++ [])))) (codes := (readCodes 27 0xb2e8241c78231c78230000008234980870870c728fba71d878f78f1d80a30000000a3000000000000)) (by decide) (by decide) (by decide +kernel) (verified_append group1087_0 (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState1088] from ⟨nodeBound1088, True.intro⟩) (verified_append group1087_1 (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro))))

def group1079_5States : List Position := (readCodes 1 0x574).map (stepNumber 0xffffffffcccccccc nodeState1079)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group1079_5 : verifiedNodes 0xffffffffcccccccc target 7 group1079_5States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 27 [1027, 2054]] (by decide +kernel)

def nodeState1089 : Position := ([0x44004400, 0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x3333333300000000, 0x5050505040404040, 0x5500550044004400], 5787213826776645696, 1085102592520621068, 6148914690950186052, 3)

def group1089_0States : List Position := (readCodes 3 0x176360160).map (stepNumber 0xffffffffcccccccc nodeState1089)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group1089_0 : verifiedNodes 0xffffffffcccccccc target 6 group1089_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 26 [3075], .cut 182 [1093], .cut 8 [5, 3108]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound1089 : excluded 0xffffffffcccccccc target 7 nodeState1089 :=
  joinSelected (ps := (group1089_0States ++ [])) (codes := (readCodes 29 0x1c7b2e0001c7823a2ba2b8238231c79261c70871c73c71c749c1c778f1c71d71c79261c70a30001c70001c7)) (by decide) (by decide) (by decide +kernel) (verified_append group1089_0 (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro))

def group1079_6States : List Position := (readCodes 6 0xb76776765665565465).map (stepNumber 0xffffffffcccccccc nodeState1079)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group1079_6 : verifiedNodes 0xffffffffcccccccc target 7 group1079_6States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 1 [3075, 6], .cut 16 [3074, 5], .cut 1 [3075, 6], .cut 1 [3075, 6], .cut 41 [5], .cut 41 [5]] (by decide +kernel)

end Rowsffffffffcccccccch11

end SixInput128114
