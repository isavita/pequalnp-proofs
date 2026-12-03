import RowSlice0333

namespace SixInput128114
open SynthesisBounds TableRestriction

namespace Rowsffffffffcccccccch11
def group595_0States : List Position := (readCodes 1 0x140).map (stepNumber 0xffffffffcccccccc nodeState595)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group595_0 : verifiedNodes 0xffffffffcccccccc target 5 group595_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 1 [1093, 1094]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound595 : excluded 0xffffffffcccccccc target 6 nodeState595 :=
  joinSelected (ps := (group595_0States ++ [])) (codes := (readCodes 74 0x69c0a369c0e31c71c769c9260a39270a392769c92669c9260a39270a39270e649c7977974dc0a37977972a3ba7797797ba77974dc4dc7971d878f78f1d80a378f78f4a31d878f78f1d878f2dc2dc78f7877871d878f1e669cd18d181e89070001e60877974dc7974dc78f2dc78f2dc)) (by decide) (by decide) (by decide +kernel) (verified_append group595_0 (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro))

def group593_2States : List Position := (readCodes 10 0xb52852b60760b50750b40740340a40).map (stepNumber 0xffffffffcccccccc nodeState593)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group593_2 : verifiedNodes 0xffffffffcccccccc target 6 group593_2States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 12 [5, 1094], .cut 26 [2117, 1094], .cut 12 [5, 1094], .cut 26 [2117, 1094], .cut 35 [2117], .cut 16 [2084, 2085], .cut 72 [2117, 1094], .cut 1 [2117, 1094, 3143], .cut 29 [1, 2146], .cut 29 [1, 2146]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound593 : excluded 0xffffffffcccccccc target 7 nodeState593 :=
  joinSelected (ps := (group593_0States ++ ([nodeState594] ++ (group593_1States ++ ([nodeState595] ++ (group593_2States ++ [])))))) (codes := (readCodes 174 0xe4e1ce1c823bb0823823e1ce1c0e4bb00e30e6e1ce1cbab926826babe1ce1c0e6926f1cbab8238230e69270e60e6823823bab9279234dc9264dc797e1c7977979267974dce1c4dcba7823823797a2b797797823797ba7a2ba237970e67974dcbab4dc4dc0e64dc797bab7971d89261d878fe1c78f78f92678f1d8e1c1d800082382378fc3378f78f82378f000c33c2378f0e678f2dc4f62dc2dc0e62dc78f4f678f78fba77871d87977871d8ba71d878f79778f0000001c70000000a30000000000000e60e60000000000000e60e60007977970004dc4dc0007977970004dc4dc00078f78f0001d81d800078f78f0001d81d80000009070001e69070000000000001e61e6)) (by decide) (by decide) (by decide +kernel) (verified_append group593_0 (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState594] from ⟨nodeBound594, True.intro⟩) (verified_append group593_1 (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState595] from ⟨nodeBound595, True.intro⟩) (verified_append group593_2 (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro))))))

def nodeState596 : Position := ([0x44444444, 0xc0c0c0c0, 0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x33333333cccccccc, 0x5555555544444444], 1145324612, 3435973836, 6148914690950186052, 0)

def group596_0States : List Position := (readCodes 5 0x320310210110010).map (stepNumber 0xffffffffcccccccc nodeState596)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group596_0 : verifiedNodes 0xffffffffcccccccc target 6 group596_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 26 [5, 1094], .cut 26 [2117, 1094], .cut 26 [1061], .cut 36 [2112, 1094], .cut 1 [2053, 2150, 1127]] (by decide +kernel)

def nodeState597 : Position := ([0xc0c0c0c0, 0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f4c4c4c4c, 0x33333333cccccccc, 0x5555555544444444], 1085102593598573644, 1145324612, 1085102592520621068, 1)

def group597_0States : List Position := (readCodes 3 0x141350340).map (stepNumber 0xffffffffcccccccc nodeState597)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group597_0 : verifiedNodes 0xffffffffcccccccc target 5 group597_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 1 [1061], .cut 16 [4, 1088, 102], .cut 1 [2117, 1126, 1127]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound597 : excluded 0xffffffffcccccccc target 6 nodeState597 :=
  joinSelected (ps := (group597_0States ++ [])) (codes := (readCodes 75 0x69c82369c8631c71c769c86682386682392349c7977974dc823797797a23ba3797797a661d878f78f1d882378f78fc231d878f78f1d87877871d878f69c92669ce1c0a30e60e6000866797ba7797c5c78f2fa78fa5c0c708708769c0000000870874d828708708708f487087087097807)) (by decide) (by decide) (by decide +kernel) (verified_append group597_0 (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro))

def group596_1States : List Position := (readCodes 3 0x372360350).map (stepNumber 0xffffffffcccccccc nodeState596)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group596_1 : verifiedNodes 0xffffffffcccccccc target 6 group596_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 26 [2117, 1094], .cut 16 [2084, 2085], .cut 72 [2117, 1094]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound596 : excluded 0xffffffffcccccccc target 7 nodeState596 :=
  joinSelected (ps := (group596_0States ++ ([nodeState597] ++ (group596_1States ++ [])))) (codes := (readCodes 62 0x824823823863826826bab8668238668239234dc7977974dc823797797a237974dc4dc7971d878f78f1d882378f78fc2378f2dc2dc78f7877871d878f000926e1c1c70000008660008667974dc7974dc78f1d878f1d8000000000000000)) (by decide) (by decide) (by decide +kernel) (verified_append group596_0 (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState597] from ⟨nodeBound597, True.intro⟩) (verified_append group596_1 (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro))))

def group592_1States : List Position := (readCodes 2 0xd61961).map (stepNumber 0xffffffffcccccccc nodeState592)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group592_1 : verifiedNodes 0xffffffffcccccccc target 7 group592_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 36 [2117, 1094], .cut 36 [2117, 1094]] (by decide +kernel)

def nodeState598 : Position := ([0x88888888, 0xc0c0c0c0, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x33333333cccccccc, 0x5555555544444444], 2290649224, 3435973836, 6148914690950186052, 2)

def group598_0States : List Position := (readCodes 25 0x560b50750b40740a40940540140840b30a30930830b20a20920820b10710a10910510110810).map (stepNumber 0xffffffffcccccccc nodeState598)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group598_0 : verifiedNodes 0xffffffffcccccccc target 6 group598_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 12 [2053, 1094], .cut 26 [1061], .cut 26 [2053, 1094], .cut 26 [2117, 1094], .cut 12 [1061], .cut 35 [2117, 1094], .cut 12 [5, 1094], .cut 15 [2117, 1094], .cut 0 [2117, 1094], .cut 0 [2117, 1094], .cut 15 [2117, 1094], .cut 8 [2117, 1094], .cut 133 [1061], .cut 35 [2117, 1094], .cut 8 [2117, 1094], .cut 12 [1061], .cut 27 [2117, 1094], .cut 35 [2117, 1094], .cut 27 [2117, 1094], .cut 12 [2053, 1094], .cut 12 [2053, 1094], .cut 12 [1061], .cut 35 [2117, 1094], .cut 16 [2084, 37], .cut 36 [2117, 1094]] (by decide +kernel)

def group598_1States : List Position := (readCodes 3 0xb52852960).map (stepNumber 0xffffffffcccccccc nodeState598)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group598_1 : verifiedNodes 0xffffffffcccccccc target 6 group598_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 1 [2117, 1094, 1095], .cut 29 [2049, 2146], .cut 29 [2049, 2146]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound598 : excluded 0xffffffffcccccccc target 7 nodeState598 :=
  joinSelected (ps := (group598_0States ++ (group598_1States ++ []))) (codes := (readCodes 174 0x8649260a40a3bb00a30a39260a3864bb08638666ba0a6bab9260a6bab6babab866926866bab0a30a38669278668660a30a3bab9279234dc9264dc797b2e7977979267974dcb2e4dcba70a30a37972ab7977970a3797ba72ab2a37978667974dcbab4dc4dc8664dc797bab7971d89261d878fd3678f78f92678f1d8d361d80000a30a378f4b378f78f0a378f0004b34a378f86678f2dcc762dc2dc8662dc78fc7678f78fba77871d87977871d8ba71d878f79778f0000001c70000000e40000000e60008660e60000000000008668660004dc4dc0007977970004dc4dc0007977970001d81d800078f78f0001d81d800078f78f0000001e6000907907000000000000907907)) (by decide) (by decide) (by decide +kernel) (verified_append group598_0 (verified_append group598_1 (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro)))

def nodeState599 : Position := ([0x88888888, 0xc0c0c0c0, 0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x33333333cccccccc, 0x5555555544444444], 2290649224, 3435973836, 6148914690950186052, 2)

def group599_0States : List Position := (readCodes 8 0x360350150320310210110010).map (stepNumber 0xffffffffcccccccc nodeState599)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group599_0 : verifiedNodes 0xffffffffcccccccc target 6 group599_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 36 [2112, 1094], .cut 26 [1061], .cut 36 [64, 1094], .cut 26 [5, 1094], .cut 1 [5, 2150, 1127], .cut 27 [2117, 1094], .cut 12 [1061], .cut 16 [2084, 37]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound599 : excluded 0xffffffffcccccccc target 7 nodeState599 :=
  joinSelected (ps := (group599_0States ++ [])) (codes := (readCodes 60 0x824823823863826826bab8668238668239234dc7977974dc823797797a237974dc4dc7971d878f78f1d882378f78fc2378f2dc2dc78f7877871d878f6ba1c70000008660008664dc7974dc7971d878f1d878f000000000000000)) (by decide) (by decide) (by decide +kernel) (verified_append group599_0 (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro))

def group592_2States : List Position := (readCodes 3 0xc32f61b61).map (stepNumber 0xffffffffcccccccc nodeState592)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group592_2 : verifiedNodes 0xffffffffcccccccc target 7 group592_2States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 28 [1061], .cut 28 [1061], .cut 3 [2117, 1094]] (by decide +kernel)

end Rowsffffffffcccccccch11

end SixInput128114
