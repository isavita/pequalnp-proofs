import RowSlice0295

namespace SixInput128114
open SynthesisBounds TableRestriction

namespace Rowsffffffffcccccccch11
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound369 : excluded 0xffffffffcccccccc target 7 nodeState369 :=
  joinSelected (ps := (group369_0States ++ ([nodeState370] ++ (group369_1States ++ [])))) (codes := (readCodes 57 0x1c78231c78631c73cf1c73cf8230008230001c79261c79268239278239270000000000004980870870c782308708792728f8661c73cf1c73cf8234dc4dca237970004dc4dc0000874dc78f1d81d878f000000000000)) (by decide) (by decide) (by decide +kernel) (verified_append group369_0 (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState370] from ⟨nodeBound370, True.intro⟩) (verified_append group369_1 (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro))))

def group364_3States : List Position := (readCodes 1 0xe32).map (stepNumber 0xffffffffcccccccc nodeState364)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group364_3 : verifiedNodes 0xffffffffcccccccc target 7 group364_3States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 8 [1093, 1094]] (by decide +kernel)

def nodeState371 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf000f000c000c00, 0xf0f0f0f0c0c0c0c, 0xf0f0f0fcccccccc, 0x33333333cccccccc, 0x5555555544444444], 1080880403444665344, 71777214291247308, 1085102592520621068, 3)

def group371_0States : List Position := (readCodes 5 0x353330230130030).map (stepNumber 0xffffffffcccccccc nodeState371)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group371_0 : verifiedNodes 0xffffffffcccccccc target 6 group371_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 12 [1093, 1094], .cut 50 [1093, 1094], .cut 12 [1093, 1094], .cut 9 [1093, 1094], .cut 50 [2117, 1094]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound371 : excluded 0xffffffffcccccccc target 7 nodeState371 :=
  joinSelected (ps := (group371_0States ++ [])) (codes := (readCodes 52 0x1c78231c78631c79261c79268239278239274980870870c782308708792786669c1c769c1c7a2b823a2b82300028f1c73c71c71cf823797797b27ba7797797ba74dc78f2dc2dc78f000000000000)) (by decide) (by decide) (by decide +kernel) (verified_append group371_0 (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro))

def group364_4States : List Position := (readCodes 13 0xc62f52e52d52c52f42742e42642d42542c42442).map (stepNumber 0xffffffffcccccccc nodeState364)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group364_4 : verifiedNodes 0xffffffffcccccccc target 7 group364_4States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 8 [1061], .cut 50 [1093, 1094], .cut 9 [1061], .cut 9 [1093, 1094], .cut 8 [1061], .cut 8 [1093, 1094], .cut 9 [1061], .cut 65 [1061], .cut 81 [1093, 1094], .cut 9 [1093, 1094], .cut 8 [1093, 1094], .cut 143 [1061], .cut 41 [1093, 1094]] (by decide +kernel)

def nodeState372 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0xf0f0f0fcccccccc, 0x33333333cccccccc, 0x5555555544444444, 0x55ff55ff44cc44cc], 6196766167144350924, 71777214291247308, 6148914690950186052, 1)

def group372_0States : List Position := (readCodes 6 0x373073370270170070).map (stepNumber 0xffffffffcccccccc nodeState372)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group372_0 : verifiedNodes 0xffffffffcccccccc target 6 group372_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 136 [1093, 1094], .cut 36 [1093, 1094], .cut 155 [2144, 1094], .cut 36 [1093, 1094], .cut 17 [3170, 1094], .cut 27 [1093, 1094]] (by decide +kernel)

def nodeState373 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0x50f050f44cc44cc, 0xf0f0f0f0c0c0c0c, 0x33333333cccccccc, 0x5555555544444444], 364515657977185484, 1085102595754478796, 6196766167144350924, 0)

def group373_0States : List Position := (readCodes 1 0x130).map (stepNumber 0xffffffffcccccccc nodeState373)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group373_0 : verifiedNodes 0xffffffffcccccccc target 5 group373_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 36 [1093, 1094]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound373 : excluded 0xffffffffcccccccc target 6 nodeState373 :=
  joinSelected (ps := (group373_0States ++ [])) (codes := (readCodes 28 0x1c78231c78631c73cf1c7926823927823927087866087a6e4dc797797ba72dc78f78f2dc9079070003ee)) (by decide) (by decide) (by decide +kernel) (verified_append group373_0 (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro))

def group372_1States : List Position := (readCodes 3 0x374274174).map (stepNumber 0xffffffffcccccccc nodeState372)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group372_1 : verifiedNodes 0xffffffffcccccccc target 6 group372_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 36 [1061], .cut 36 [2144, 1094], .cut 36 [1061, 1126]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound372 : excluded 0xffffffffcccccccc target 7 nodeState372 :=
  joinSelected (ps := (group372_0States ++ ([nodeState373] ++ (group372_1States ++ [])))) (codes := (readCodes 45 0x3cfa6c823823a6c1c78231c78630000000000001c79261c79268239278239270000870870004980870870c78230870879278664dc1c77972dc78f78f2dc000000000000)) (by decide) (by decide) (by decide +kernel) (verified_append group372_0 (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState373] from ⟨nodeBound373, True.intro⟩) (verified_append group372_1 (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro))))

def group364_5States : List Position := (readCodes 23 0xf54b54e54a54d54954c54854f63e63d63c63f53b53e53d53c53853f43b43743f62e62).map (stepNumber 0xffffffffcccccccc nodeState364)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group364_5 : verifiedNodes 0xffffffffcccccccc target 7 group364_5States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 56 [1093, 1094], .cut 135 [1061], .cut 1 [2117, 1094], .cut 65 [1061], .cut 65 [1061], .cut 29 [1089], .cut 29 [1089], .cut 24 [1093, 1094], .cut 71 [1061], .cut 65 [1061], .cut 65 [1061], .cut 26 [1093, 1094], .cut 27 [1093, 1094], .cut 17 [1061], .cut 17 [1061], .cut 24 [1061], .cut 24 [1061, 1126], .cut 24 [1061, 1126], .cut 24 [1093, 1094], .cut 25 [3141, 1094], .cut 71 [1061], .cut 1 [2113, 1094], .cut 24 [1093, 1094]] (by decide +kernel)

def nodeState374 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0x505050544444444, 0xf0f0f0f0c0c0c0c, 0x33333333cccccccc, 0x5555555544444444], 361700865251492932, 1085102595754478796, 6148914690950186052, 0)

def group374_0States : List Position := (readCodes 25 0xb63763b53a53953853b43a43943843732632532432731631531431730a30630930530130430).map (stepNumber 0xffffffffcccccccc nodeState374)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group374_0 : verifiedNodes 0xffffffffcccccccc target 6 group374_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 1 [5, 1094], .cut 36 [1093, 1094], .cut 36 [1093, 1094], .cut 26 [5, 1094], .cut 1 [2053, 1094], .cut 155 [1061], .cut 36 [3141, 1094], .cut 2 [4, 1094], .cut 7 [2052, 1094], .cut 2 [2052, 1094], .cut 7 [4, 1094], .cut 8 [3, 1094], .cut 9 [2051, 1094], .cut 8 [2051, 1094], .cut 9 [3, 1094], .cut 1 [2, 1094], .cut 27 [1093, 1094], .cut 26 [5, 1094], .cut 1 [2050, 1094], .cut 64 [5, 1094], .cut 118 [1061, 1126], .cut 157 [3141, 1094], .cut 16 [2052], .cut 72 [1061], .cut 36 [1061, 1126]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound374 : excluded 0xffffffffcccccccc target 7 nodeState374 :=
  joinSelected (ps := (group374_0States ++ [])) (codes := (readCodes 75 0x864926864823bb0823823926823864bb08640000001c70008238230008648640008238230008648640000870870004d84d80000870870004d84d84dc0004dc7970007977970007974dc0004dc1d80001d878f00078f78f00078f1d80001d81e60009070000009070000000001e60001e6)) (by decide) (by decide) (by decide +kernel) (verified_append group374_0 (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro))

def group364_6States : List Position := (readCodes 11 0xf65e65d65c65f64b64e64a64d64964c64).map (stepNumber 0xffffffffcccccccc nodeState364)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group364_6 : verifiedNodes 0xffffffffcccccccc target 7 group364_6States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 65 [1061], .cut 36 [1061], .cut 36 [1093, 1094], .cut 36 [1061], .cut 65 [1061], .cut 72 [1061], .cut 65 [1061], .cut 28 [1061], .cut 36 [1093, 1094], .cut 155 [1061], .cut 155 [1061]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound364 : excluded 0xffffffffcccccccc target 8 nodeState364 :=
  joinSelected (ps := (group364_0States ++ ([nodeState365] ++ (group364_1States ++ ([nodeState367] ++ (group364_2States ++ ([nodeState369] ++ (group364_3States ++ ([nodeState371] ++ (group364_4States ++ ([nodeState372] ++ (group364_5States ++ ([nodeState374] ++ (group364_6States ++ [])))))))))))))) (codes := (readCodes 248 0x8641c71c7000823bb08230008231c71c7000864bb08630000001c71c70000009269260000001c71c70000009269260000008238230000009279270000008238230000009279270004d869c4980000871c708700008769c0870004d81c70c70000008238230000879270870000878230870000009279270000000008660004dc1c71c70007973cf3c70007971c71c70004dc3cf1cf000ba7823823000797a2b797000797823797000ba7a2ba23000ba7000ba7000797000797000797000797000ba7000ba70007970870870004dc28f08f0004dc08708700079728f2870001d81c71c700078f69c78f00078f1c71c70001d869c1d700000082382300078fc3378f00078f82378f000000c33c2300000000000000078f00078f00078f00078f00000000000000078f0870870002dc4970970002dc08708700078f49748700078fba77870001d87977870001d8ba71d800078f79778f0000001c71c70000009269260000001c71c7000000926e1c0000000000a3)) (by decide) (by decide) (by decide +kernel) (verified_append group364_0 (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState365] from ⟨nodeBound365, True.intro⟩) (verified_append group364_1 (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState367] from ⟨nodeBound367, True.intro⟩) (verified_append group364_2 (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState369] from ⟨nodeBound369, True.intro⟩) (verified_append group364_3 (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState371] from ⟨nodeBound371, True.intro⟩) (verified_append group364_4 (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState372] from ⟨nodeBound372, True.intro⟩) (verified_append group364_5 (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState374] from ⟨nodeBound374, True.intro⟩) (verified_append group364_6 (show verifiedNodes 0xffffffffcccccccc target 7 [] from True.intro))))))))))))))

end Rowsffffffffcccccccch11

end SixInput128114
