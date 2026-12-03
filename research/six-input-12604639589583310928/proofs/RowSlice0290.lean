import RowSlice0289

namespace SixInput128114
open SynthesisBounds TableRestriction

namespace Rowsffffffffcccccccch11
def nodeState343 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0x33333333cc00cc00, 0x3c3c3c3cc00cc00c, 0x5555555544444444], 4340410372496080908, 868082073855590412, 3472328298640490496, 1)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound343 : excluded 0xffffffffcccccccc target 5 nodeState343 :=
  joinSelected (ps := []) (codes := (readCodes 24 0x2cf0870870c73cf1c73cf1c728f08728f08708728f08728f08768f087487087a0f0871e4)) (by decide) (by decide) (by decide +kernel) (show verifiedNodes 0xffffffffcccccccc target 4 [] from True.intro)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound342 : excluded 0xffffffffcccccccc target 6 nodeState342 :=
  joinSelected (ps := ([nodeState343] ++ [])) (codes := (readCodes 22 0x3cf1c73cf1c72cf1c728f1c792700086628f86628f28f68f28f1d828fa0f28f0a3)) (by decide) (by decide) (by decide +kernel) (verified_append (show verifiedNodes 0xffffffffcccccccc target 5 [nodeState343] from ⟨nodeBound343, True.intro⟩) (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro))

def group339_2States : List Position := (readCodes 2 0xb65865).map (stepNumber 0xffffffffcccccccc nodeState339)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group339_2 : verifiedNodes 0xffffffffcccccccc target 6 group339_2States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 152 [2082], .cut 153 [1059, 2051]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound339 : excluded 0xffffffffcccccccc target 7 nodeState339 :=
  joinSelected (ps := (group339_0States ++ (group339_1States ++ ([nodeState340] ++ ([nodeState342] ++ (group339_2States ++ [])))))) (codes := (readCodes 81 0x3cf3cf9271c71c79273cf3cf0001c71c786669c69c28f1c71c728f69c28f8661c71c70000008270000000000001c71c70000000000001c71c7000000823000000087ba7000ba7000000000000000000ba7000ba778f00078f00000000000000000078f00078fb0f000b0f0a30000a30a30000a3b0f000b0f)) (by decide) (by decide) (by decide +kernel) (verified_append group339_0 (verified_append group339_1 (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState340] from ⟨nodeBound340, True.intro⟩) (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState342] from ⟨nodeBound342, True.intro⟩) (verified_append group339_2 (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro))))))

def nodeState344 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x30303030c000c000, 0x33333333cc00cc00, 0x5555555544444444], 3472328298640490496, 1085102592520621068, 3689348817305521152, 3)

def group344_0States : List Position := (readCodes 17 0x543742a42642242942542142442741641541441740640540440).map (stepNumber 0xffffffffcccccccc nodeState344)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group344_0 : verifiedNodes 0xffffffffcccccccc target 6 group344_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 24 [2149, 1088, 3076], .cut 24 [2149, 1088], .cut 8 [69, 1094], .cut 1 [2113, 2182, 1120], .cut 139 [36], .cut 13 [2149, 1088], .cut 139 [2084], .cut 13 [2149, 1088], .cut 1 [2113, 2182, 1120], .cut 9 [67, 1092], .cut 9 [67, 1092], .cut 68 [1059, 3075], .cut 24 [2149, 1088], .cut 24 [2149, 1088], .cut 24 [2149, 1088, 3076], .cut 24 [2149, 1088, 3076], .cut 8 [1061, 1126]] (by decide +kernel)

def nodeState345 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0x30303030c000c000, 0x33333333cc00cc00, 0x3f3f3f3fcc0ccc0c, 0x5555555544444444], 4557430891161111564, 1085102592520621068, 3472328298640490496, 1)

def group345_0States : List Position := (readCodes 1 0x353).map (stepNumber 0xffffffffcccccccc nodeState345)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group345_0 : verifiedNodes 0xffffffffcccccccc target 5 group345_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 1 [2149, 1088]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound345 : excluded 0xffffffffcccccccc target 6 nodeState345 :=
  joinSelected (ps := (group345_0States ++ [])) (codes := (readCodes 27 0x3cf0870870c73cf1c73cf1c78272cf1c728f1c7000923087ba3087ba708778f087487087b0f0871e4)) (by decide) (by decide) (by decide +kernel) (verified_append group345_0 (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro))

def group344_1States : List Position := (readCodes 6 0xb64a64964864b54754).map (stepNumber 0xffffffffcccccccc nodeState344)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group344_1 : verifiedNodes 0xffffffffcccccccc target 6 group344_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 149 [2149, 1088], .cut 151 [69, 1094], .cut 152 [], .cut 27 [2149, 1088], .cut 27 [2149, 1088], .cut 152 []] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound344 : excluded 0xffffffffcccccccc target 7 nodeState344 :=
  joinSelected (ps := (group344_0States ++ ([nodeState345] ++ (group344_1States ++ [])))) (codes := (readCodes 78 0x8643cf3cf8231c71c78233cf3cf8641c71c70003cf3cf0001c71c70003cf3cf0001c71c70000009274d869c4980871c708708769c0874d81c70c700000028fba7000ba7000000000000000000ba7000ba71d80001d878f00078f78f00078f1d80001d80a30000a3b0f000b0fb0f000b0f0a30000a3)) (by decide) (by decide) (by decide +kernel) (verified_append group344_0 (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState345] from ⟨nodeBound345, True.intro⟩) (verified_append group344_1 (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro))))

def group327_4States : List Position := (readCodes 3 0xe53d53c53).map (stepNumber 0xffffffffcccccccc nodeState327)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group327_4 : verifiedNodes 0xffffffffcccccccc target 7 group327_4States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 26 [2149, 1088], .cut 27 [2149, 1088], .cut 129 [1061]] (by decide +kernel)

def nodeState346 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x33333333cc00cc00, 0x5050505040404040, 0x5555555544444444], 5787213826776645696, 1085102592520621068, 6148914690950186052, 3)

def group346_0States : List Position := (readCodes 22 0xb65765664464754654554454953553752652552452751651551451750650550450).map (stepNumber 0xffffffffcccccccc nodeState346)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group346_0 : verifiedNodes 0xffffffffcccccccc target 6 group346_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 62 [2149, 1088], .cut 137 [1059], .cut 136 [1061], .cut 72 [2149, 1088], .cut 6 [4, 2182, 1120], .cut 34 [2149, 1088], .cut 6 [2052, 2182, 1120], .cut 34 [2149, 1088], .cut 8 [1061], .cut 80 [1060, 3107], .cut 8 [1061], .cut 8 [1061, 3107], .cut 1 [2149, 1088, 1092], .cut 27 [2149, 1088], .cut 152 [], .cut 153 [1059], .cut 152 [], .cut 135 [2149, 1088], .cut 152 [3074], .cut 152 [3074], .cut 26 [2149, 1088], .cut 1 [2, 2182, 1120]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound346 : excluded 0xffffffffcccccccc target 7 nodeState346 :=
  joinSelected (ps := (group346_0States ++ [])) (codes := (readCodes 66 0x1c786469c69c82300082382369c69c864000863823000823927000927927000927823000823000000087c7a000c7aba7000ba7ba7000ba7c7a000c7a1d80001d878f00078f78f00078f1d80001d80a30000a3b0f000b0fb0f000b0f0a30000a3)) (by decide) (by decide) (by decide +kernel) (verified_append group346_0 (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro))

def group327_5States : List Position := (readCodes 4 0xf54e54d54c54).map (stepNumber 0xffffffffcccccccc nodeState327)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group327_5 : verifiedNodes 0xffffffffcccccccc target 7 group327_5States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 152 [], .cut 124 [1061], .cut 152 [], .cut 153 [1059]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound327 : excluded 0xffffffffcccccccc target 8 nodeState327 :=
  joinSelected (ps := (group327_0States ++ (group327_1States ++ ([nodeState328] ++ (group327_2States ++ ([nodeState330] ++ (group327_3States ++ ([nodeState331] ++ ([nodeState336] ++ ([nodeState339] ++ ([nodeState344] ++ (group327_4States ++ ([nodeState346] ++ (group327_5States ++ [])))))))))))))) (codes := (readCodes 240 0x8643cf3cf0008231c71c70008233cf3cf0008641c71c70004d869c4980000871c708700008769c0870004d81c70c700008782308700028f92728f00028f82328f000087927087000c7a1c71c7000ba73cf3cf000ba71c71c7000c7a3cf3cf000ba7823823000c7aa2b82b000c7a823797000ba7a2b797000ba7087087000c7a28f28f000c7a087087000ba728f28f0001d81c71c700078f69c78f00078f1c71c70001d869c1d70001d88231d800078fc3378f00078f82378f0001d8c331d800078f0870870002dc4970970002dc08708700078f49748700078fba778f0001d8fb71d80001d8ba71d800078ffb778f0000e41c71c7000b0f926b0f000b0f1c71c70000e4926e1c0000a3000b8f000b0f823b0f000b0f0009070000a3823907000b0f0870870000a38660a30000a3087087000b0f866a0f000b0f000b870000a3ba7b870000a300090f000b0fba790f0004b378f78f000b0fa7ab0f000b0f78f78f0004b3a7aa5c)) (by decide) (by decide) (by decide +kernel) (verified_append group327_0 (verified_append group327_1 (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState328] from ⟨nodeBound328, True.intro⟩) (verified_append group327_2 (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState330] from ⟨nodeBound330, True.intro⟩) (verified_append group327_3 (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState331] from ⟨nodeBound331, True.intro⟩) (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState336] from ⟨nodeBound336, True.intro⟩) (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState339] from ⟨nodeBound339, True.intro⟩) (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState344] from ⟨nodeBound344, True.intro⟩) (verified_append group327_4 (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState346] from ⟨nodeBound346, True.intro⟩) (verified_append group327_5 (show verifiedNodes 0xffffffffcccccccc target 7 [] from True.intro))))))))))))))

end Rowsffffffffcccccccch11

end SixInput128114
