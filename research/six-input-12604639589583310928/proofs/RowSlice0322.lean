import RowSlice0321

namespace SixInput128114
open SynthesisBounds TableRestriction

namespace Rowsffffffffcccccccch11
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound523 : excluded 0xffffffffcccccccc target 7 nodeState523 :=
  joinSelected (ps := (group523_0States ++ [])) (codes := (readCodes 82 0x69c8648238238641c78231c7864866babbab8668661c7bab1c78238668239234dc7977974dc1c73c71c71cf4dc7977974dc7974dc4dc7972dc78f78f2dc1c778f1c71d72dc78f78f2dc78f2dc2dc78f7877871d878f0e40a30a30e41c70a31c70e40a38230000a70a38667970a37972a378f0a378f4a30001c7000)) (by decide) (by decide) (by decide +kernel) (verified_append group523_0 (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro))

def group515_1States : List Position := (readCodes 4 0xf60b60e60a60).map (stepNumber 0xffffffffcccccccc nodeState515)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group515_1 : verifiedNodes 0xffffffffcccccccc target 7 group515_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 27 [2117, 1088], .cut 27 [2117, 1088], .cut 17 [1058], .cut 17 [1058]] (by decide +kernel)

def nodeState524 : Position := ([0xcccc, 0xc0c0c0c0, 0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x33333333c0c0c0c0, 0x5555555544444444], 52428, 3435973836, 281470681795788, 0)

def group524_0States : List Position := (readCodes 6 0x340140310210110010).map (stepNumber 0xffffffffcccccccc nodeState524)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group524_0 : verifiedNodes 0xffffffffcccccccc target 6 group524_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 6 [133, 2150, 1120], .cut 6 [2117, 1088], .cut 6 [2117, 1088], .cut 12 [2181, 1094], .cut 4 [2117, 1088], .cut 3 [2117, 1088]] (by decide +kernel)

def nodeState525 : Position := ([0xc0c0c0c0, 0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0ccccc, 0x33333333c0c0c0c0, 0x5555555544444444], 1085102592520670412, 52428, 1085102592520621068, 1)

def group525_0States : List Position := (readCodes 5 0x151340140320120).map (stepNumber 0xffffffffcccccccc nodeState525)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group525_0 : verifiedNodes 0xffffffffcccccccc target 5 group525_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 13 [3141, 102, 1120], .cut 14 [1092, 2150, 1120], .cut 1 [1093, 2150, 1120], .cut 1 [2117, 1088], .cut 1 [2117, 166, 1152, 1160]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound525 : excluded 0xffffffffcccccccc target 6 nodeState525 :=
  joinSelected (ps := (group525_0States ++ [])) (codes := (readCodes 77 0x1c769c1c769c1c77a01c77a08238668239231c73c71c71cf4dc7977974dc7974dc4dc7971c729c1c72dc2dc8338232dc78f78f2dcc660dc797ba77971c70a31c70e30a38230000a70a30a38667970a37972a32dc0a32dc4a31c769c1c769c0870008660008667974dc7974dc0002dc0002dc807)) (by decide) (by decide) (by decide +kernel) (verified_append group525_0 (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro))

def group524_1States : List Position := (readCodes 4 0x162360160350).map (stepNumber 0xffffffffcccccccc nodeState524)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group524_1 : verifiedNodes 0xffffffffcccccccc target 6 group524_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 6 [2117, 1088], .cut 6 [2117, 1088], .cut 13 [69], .cut 1 [133, 2150, 1127]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound524 : excluded 0xffffffffcccccccc target 7 nodeState524 :=
  joinSelected (ps := (group524_0States ++ ([nodeState525] ++ (group524_1States ++ [])))) (codes := (readCodes 79 0x1c769c1c769c69c1c769c1c78238668239231c73c71c71cf4dc7977974dc7974dc4dc7971c769c1c769c823833823c23866fab866c66ba7797ba77971c79261c79264b38230004b74b3866797ba7797ba74b3a7a4a31c769c1c769c00082300082300086600086600079700079778f0a3000000000000)) (by decide) (by decide) (by decide +kernel) (verified_append group524_0 (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState525] from ⟨nodeBound525, True.intro⟩) (verified_append group524_1 (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro))))

def group515_2States : List Position := (readCodes 22 0xf51751e51a51d51951551151f41b41741d41541c41841f31e31d31c31f21e21d21).map (stepNumber 0xffffffffcccccccc nodeState515)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group515_2 : verifiedNodes 0xffffffffcccccccc target 7 group515_2States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 7 [2117, 1088], .cut 0 [2117, 1088], .cut 2 [2117, 1088], .cut 8 [2117, 1088], .cut 9 [2117, 1088], .cut 133 [1061], .cut 11 [2117, 1088], .cut 12 [1061], .cut 12 [1061], .cut 65 [1058], .cut 65 [1058], .cut 12 [1061], .cut 12 [1061], .cut 12 [1061], .cut 1 [2117, 1094], .cut 1 [2117, 1094], .cut 16 [2084], .cut 16 [2084], .cut 12 [1061], .cut 12 [1061], .cut 1 [2117], .cut 1 [2117, 1088]] (by decide +kernel)

def nodeState526 : Position := ([0x44444444, 0xc0c0c0c0, 0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x33333333c0c0c0c0, 0x5555555544444444], 1145324612, 3435973836, 6148914690950186052, 0)

def group526_0States : List Position := (readCodes 4 0x310210110010).map (stepNumber 0xffffffffcccccccc nodeState526)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group526_0 : verifiedNodes 0xffffffffcccccccc target 6 group526_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 12 [5, 1094], .cut 26 [2117, 1088], .cut 26 [2117, 1088], .cut 12 [2053, 1094]] (by decide +kernel)

def nodeState527 : Position := ([0xc0c0c0c0, 0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f4c4c4c4c, 0x33333333c0c0c0c0, 0x5555555544444444], 1085102593598573644, 1145324612, 1085102592520621068, 1)

def group527_0States : List Position := (readCodes 5 0x151360160340140).map (stepNumber 0xffffffffcccccccc nodeState527)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group527_0 : verifiedNodes 0xffffffffcccccccc target 5 group527_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 1 [1093, 2150, 1120], .cut 1 [2117, 1088], .cut 27 [1093, 2150, 1120], .cut 18 [1088, 2150, 1120], .cut 1 [2117, 38, 1152, 1160]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound527 : excluded 0xffffffffcccccccc target 6 nodeState527 :=
  joinSelected (ps := (group527_0States ++ [])) (codes := (readCodes 77 0x82469c82369c1c71c769c86682386682392349c7977974dc4dc7977974dcba3797797a661d878f78f1d82dc78f78f2dc1d878f78f1d87877871d878f69c0a369c0e30a38230000a70a30a38667970a37972a378f0a378f4a300069c00069c0870008660008667974dc7974dc78f2dc78f2dc807)) (by decide) (by decide) (by decide +kernel) (verified_append group527_0 (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro))

def group526_1States : List Position := (readCodes 3 0x360160350).map (stepNumber 0xffffffffcccccccc nodeState526)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group526_1 : verifiedNodes 0xffffffffcccccccc target 6 group526_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 26 [2117, 1088], .cut 26 [2117, 1088], .cut 27 [2117]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound526 : excluded 0xffffffffcccccccc target 7 nodeState526 :=
  joinSelected (ps := (group526_0States ++ ([nodeState527] ++ (group526_1States ++ [])))) (codes := (readCodes 65 0x824823823863826826bab8668238668239234dc7977974dc4dc7977974dc7974dc4dc7971d878f78f1d82dc78f78f2dc78f2dc2dc78f7877871d878f0e49260e31c70008230008230008660008667974dc7974dc78f1d878f1d80a3000000000000)) (by decide) (by decide) (by decide +kernel) (verified_append group526_0 (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState527] from ⟨nodeBound527, True.intro⟩) (verified_append group526_1 (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro))))

def group515_3States : List Position := (readCodes 1 0xd61).map (stepNumber 0xffffffffcccccccc nodeState515)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group515_3 : verifiedNodes 0xffffffffcccccccc target 7 group515_3States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 36 [2117, 1088]] (by decide +kernel)

def nodeState528 : Position := ([0x88888888, 0xc0c0c0c0, 0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x33333333c0c0c0c0, 0x5555555544444444], 2290649224, 3435973836, 6148914690950186052, 2)

def group528_0States : List Position := (readCodes 8 0x360160350150310210110010).map (stepNumber 0xffffffffcccccccc nodeState528)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group528_0 : verifiedNodes 0xffffffffcccccccc target 6 group528_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 12 [2053, 1094], .cut 26 [2117, 1088], .cut 12 [1061], .cut 12 [5, 1094], .cut 27 [2117, 1088], .cut 12 [1061], .cut 26 [2117, 1094], .cut 27 [2117, 1088]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound528 : excluded 0xffffffffcccccccc target 7 nodeState528 :=
  joinSelected (ps := (group528_0States ++ [])) (codes := (readCodes 63 0x824823823863826826bab8668238668239234dc7977974dc4dc7977974dc7974dc4dc7971d878f78f1d82dc78f78f2dc78f2dc2dc78f7877871d878f0a41c70008230008230008660008664dc7974dc7971d878f1d878f0e4000000000000)) (by decide) (by decide) (by decide +kernel) (verified_append group528_0 (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro))

def group515_4States : List Position := (readCodes 2 0xc32f61).map (stepNumber 0xffffffffcccccccc nodeState515)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group515_4 : verifiedNodes 0xffffffffcccccccc target 7 group515_4States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 28 [1058], .cut 3 [2117, 1088]] (by decide +kernel)

def nodeState529 : Position := ([0xc0c0c0c0, 0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xffffff00cccccc, 0xf0f0f0f0c0c0c0c, 0x33333333c0c0c0c0, 0x5555555544444444], 72057589756382412, 281470681795788, 71777214291247308, 1)

end Rowsffffffffcccccccch11

end SixInput128114
