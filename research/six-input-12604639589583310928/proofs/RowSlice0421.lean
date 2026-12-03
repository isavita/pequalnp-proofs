import RowSlice0420

namespace SixInput128114
open SynthesisBounds TableRestriction

namespace Rowsffffffffcccccccch11
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound1068 : excluded 0xffffffffcccccccc target 9 nodeState1068 :=
  joinSelected (ps := (group1068_0States ++ (group1068_1States ++ ([nodeState1069] ++ ([nodeState1075] ++ (group1068_2States ++ [])))))) (codes := (readCodes 128 0x3cf000a6c000a6c000823000823000823000823000a6c000a6c0008649268240008231c71c70008239268230008641c71c7000a6e000a6e000087000087000087000087000a6e000a6e0004d80004980000871c70870000870000870004d81c70c70000878230870008669278660008668238230000879270870000000004dc0000001c71c70007970007970002dc0002dc00078f00078f00078f00078f0002dc0002dc0002ec0002ec000b8f000b8f000b8f000b8f0002ec0002ec)) (by decide) (by decide) (by decide +kernel) (verified_append group1068_0 (verified_append group1068_1 (verified_append (show verifiedNodes 0xffffffffcccccccc target 8 [nodeState1069] from ⟨nodeBound1069, True.intro⟩) (verified_append (show verifiedNodes 0xffffffffcccccccc target 8 [nodeState1075] from ⟨nodeBound1075, True.intro⟩) (verified_append group1068_2 (show verifiedNodes 0xffffffffcccccccc target 8 [] from True.intro))))))

def group0_9States : List Position := (readCodes 1 0xe52).map (stepNumber 0xffffffffcccccccc nodeState0)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group0_9 : verifiedNodes 0xffffffffcccccccc target 9 group0_9States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 56 []] (by decide +kernel)

def nodeState1078 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x3333333300000000, 0x5500550044004400, 0x5555555544444444], 6124988952853103616, 71777214291247308, 6148914690950186052, 3)

def group1078_0States : List Position := (readCodes 1 0x450).map (stepNumber 0xffffffffcccccccc nodeState1078)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group1078_0 : verifiedNodes 0xffffffffcccccccc target 8 group1078_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 69 []] (by decide +kernel)

def nodeState1079 : Position := ([0x44004400, 0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x3333333300000000, 0x5500550044004400, 0x5555555544444444], 1140868096, 3435973836, 6124988952853103616, 0)

def group1079_0States : List Position := (readCodes 6 0xb20a20920820b10710).map (stepNumber 0xffffffffcccccccc nodeState1079)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group1079_0 : verifiedNodes 0xffffffffcccccccc target 7 group1079_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 112 [3075], .cut 41 [2053], .cut 4 [3075], .cut 34 [2144], .cut 34 [2144], .cut 4 [3075]] (by decide +kernel)

def nodeState1080 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff44cc44cc, 0xf0f0f0f0c0c0c0c, 0x3333333300000000, 0x5500550044004400, 0x5555555544444444], 71777215432115404, 1140868096, 71777214291247308, 1)

def nodeState1081 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff44cc44cc, 0xf0f0f0f0c0c0c0c, 0x33333333cccccccc, 0x5500550044004400, 0x5555555544444444], 3689348817318890700, 3435973836, 3689348813882916864, 1)

def group1081_0States : List Position := (readCodes 1 0x252).map (stepNumber 0xffffffffcccccccc nodeState1081)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group1081_0 : verifiedNodes 0xffffffffcccccccc target 5 group1081_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 1 [1061]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound1081 : excluded 0xffffffffcccccccc target 6 nodeState1081 :=
  joinSelected (ps := (group1081_0States ++ [])) (codes := (readCodes 66 0x1cf1c78231c7863797a2b7978234980870870c708728708f0878230870879231c73c71c74dc7970007974dc8234dc4dca640874dc087a661c778f1c71d71d878f78778782378f78fc230870970874870dc78f78f3d81c79071c7d1890790f7979070a3)) (by decide) (by decide) (by decide +kernel) (verified_append group1081_0 (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro))

def group1080_0States : List Position := (readCodes 23 0x563753553a62662962462a52652252952452b32832751551721521a50650950450940).map (stepNumber 0xffffffffcccccccc nodeState1080)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group1080_0 : verifiedNodes 0xffffffffcccccccc target 6 group1080_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 16 [3074, 5, 1152], .cut 1 [3075, 6, 1184], .cut 9 [2051, 36], .cut 112 [1125], .cut 112 [1125, 3108], .cut 34 [1124, 2177], .cut 34 [3172, 2177], .cut 42 [3173], .cut 34 [2144, 6, 1184], .cut 26 [67, 3108], .cut 26 [3139, 3108], .cut 1 [3075, 6, 1184], .cut 1 [3075, 1060], .cut 1 [], .cut 1 [3075, 6, 1184], .cut 1 [3075], .cut 41 [5, 1152], .cut 1 [3075, 1060], .cut 41 [5, 1152], .cut 1 [2051, 3108], .cut 58 [2053, 1152], .cut 77 [1125], .cut 27 [1027, 2054, 1184]] (by decide +kernel)

def nodeState1082 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff44cc44cc, 0xf0f0f0f0c0c0c0c, 0x3333333300000000, 0x5050505040404040, 0x5500550044004400], 5787213826776645696, 1085102592520621068, 6148914690950186052, 3)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound1082 : excluded 0xffffffffcccccccc target 6 nodeState1082 :=
  joinSelected (ps := []) (codes := (readCodes 25 0x1c71cf7971c7823797a2b7978231c79261c70871c73c71c749c1c778f1c71d71c79261c70a3)) (by decide) (by decide) (by decide +kernel) (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro)

def group1080_1States : List Position := (readCodes 4 0xb65765754554).map (stepNumber 0xffffffffcccccccc nodeState1080)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group1080_1 : verifiedNodes 0xffffffffcccccccc target 6 group1080_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 16 [3074, 5, 1152], .cut 1 [3075, 6, 1184], .cut 41 [5, 1152], .cut 41 [5, 1152]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound1080 : excluded 0xffffffffcccccccc target 7 nodeState1080 :=
  joinSelected (ps := ([nodeState1081] ++ (group1080_0States ++ ([nodeState1082] ++ (group1080_1States ++ []))))) (codes := (readCodes 234 0x1cf8649268248231c71c78239268238641c71c7823000823a2b797797a2b000a2b8237977974d80004980871c70870870000874d81c70c708700008728f79728728f00008f0877970870878230878669278668668238230879270874dc1c71c70000003c70001c71c74dc0004dc4dc7977970000000000007977974dc0004dc4dc8234dcc7aa2ba2bc7a8238234dca2b4dc0000870874dcbab4dc4dc087087000baba661d81c71c778fd3678f78f1c71c71d8d361d71d80001d878f79778f78f0007871d879778778f82378fa7ac33833a7a82382378fc3378f78f0870872dc4970972dc08708778f4974872dc0000dc78f4dc78f78f00078f2dc4dc3d80e41c71c70a39260a30a31c71c70e49260e30a37977970000002a30007977970a30000a30000009071e80870870a38660a30a30870871e88661e42ec4dcb8f0a3c7ab8f0a34dc4dc2ecc7a2e44b378f78f0a3a7a0a30a378f78f4b3a7a4a3)) (by decide) (by decide) (by decide +kernel) (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState1081] from ⟨nodeBound1081, True.intro⟩) (verified_append group1080_0 (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState1082] from ⟨nodeBound1082, True.intro⟩) (verified_append group1080_1 (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro)))))

def group1079_1States : List Position := (readCodes 3 0x840930530).map (stepNumber 0xffffffffcccccccc nodeState1079)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group1079_1 : verifiedNodes 0xffffffffcccccccc target 7 group1079_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 69 [3075], .cut 80 [4], .cut 26 [3075]] (by decide +kernel)

def nodeState1083 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0xf0f0f0f4c0c4c0c, 0x3333333300000000, 0x5500550044004400, 0x5555555544444444], 1085102593594379276, 1140868096, 1085102592520621068, 1)

def group1083_0States : List Position := (readCodes 12 0x374174364264164064373363063342042332).map (stepNumber 0xffffffffcccccccc nodeState1083)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group1083_0 : verifiedNodes 0xffffffffcccccccc target 6 group1083_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 68 [3, 1120], .cut 1 [67, 3108], .cut 68 [3], .cut 26 [3075, 6, 1152], .cut 58 [1093], .cut 58 [1093], .cut 26 [3075, 6], .cut 8 [1026], .cut 41 [2050], .cut 9 [], .cut 1 [3075, 1059], .cut 182 [1093]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound1083 : excluded 0xffffffffcccccccc target 7 nodeState1083 :=
  joinSelected (ps := (group1083_0States ++ [])) (codes := (readCodes 99 0x69c8241c78231c7823a2ba2b8230001c70001c70000000000008239278239270001c728f1c700028f28f00028f92782328f0873c71c74dcba74dca2b8234dc0004dc4dc00000028f4dc28f1c778f1c71d71d878f78f1d878f83382378f1d878f78f1d828f2dc28f68f78f1d81d878f1c70a31c70e30a32ab2ab0a3907b8fb8f0a31e828f0a328f1e84dc0a34dc2e478f0a378f4a3)) (by decide) (by decide) (by decide +kernel) (verified_append group1083_0 (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro))

def group1079_2States : List Position := (readCodes 2 0xb40a40).map (stepNumber 0xffffffffcccccccc nodeState1079)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group1079_2 : verifiedNodes 0xffffffffcccccccc target 7 group1079_2States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 69 [3075], .cut 26 [3075]] (by decide +kernel)

def nodeState1084 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x3333333344004400, 0x5500550044004400, 0x5555555544444444], 3689348815023784960, 1140868096, 3689348813882916864, 1)

def group1084_0States : List Position := (readCodes 23 0x653553453a62662962462952552b32832751651551451721521750650550450740540).map (stepNumber 0xffffffffcccccccc nodeState1084)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group1084_0 : verifiedNodes 0xffffffffcccccccc target 6 group1084_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 1 [1061, 3108], .cut 1 [3075], .cut 1 [3075, 6, 1120], .cut 9 [3, 1088], .cut 112 [1061], .cut 9 [3, 1088], .cut 69 [3075], .cut 3 [3075, 6, 1120], .cut 4 [3075, 6, 1120], .cut 97 [2149, 1088], .cut 69 [], .cut 34 [2144, 6, 1120], .cut 50 [5, 1088, 3141], .cut 68 [3, 1088], .cut 56 [5, 1088], .cut 106 [2149, 1088], .cut 41 [5, 1088], .cut 106 [2149, 1088], .cut 41 [5, 1088], .cut 41 [5, 1088], .cut 26 [3075, 6, 1120], .cut 58 [2053, 1088], .cut 171 [4, 1088]] (by decide +kernel)

end Rowsffffffffcccccccch11

end SixInput128114
