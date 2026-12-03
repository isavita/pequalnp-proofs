import RowSlice0296

namespace SixInput128114
open SynthesisBounds TableRestriction

namespace Rowsffffffffcccccccch11
def group351_1States : List Position := (readCodes 7 0xc21f60e60d60c60d50950).map (stepNumber 0xffffffffcccccccc nodeState351)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group351_1 : verifiedNodes 0xffffffffcccccccc target 8 group351_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 16 [1060], .cut 16 [1060], .cut 28 [], .cut 36 [1093], .cut 155 [], .cut 155 [], .cut 3 [1093]] (by decide +kernel)

def nodeState375 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xffffff00cccccc, 0xf0f0f0f0c0c0c0c, 0xf0f0f0fcccccccc, 0x3333333300000000, 0x5555555544444444], 72057589756382412, 281470681795788, 71777214291247308, 1)

def group375_0States : List Position := (readCodes 24 0xb32732a71971a61961b51751351651551851451051a41941b31731b21621730630530430).map (stepNumber 0xffffffffcccccccc nodeState375)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group375_0 : verifiedNodes 0xffffffffcccccccc target 7 group375_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 0 [1093], .cut 7 [1093], .cut 0 [1093], .cut 7 [1093], .cut 3 [1124, 1126], .cut 3 [1124, 1126], .cut 1 [3172, 1126], .cut 3 [1124, 1126], .cut 13 [1124, 3174], .cut 6 [1124, 1126], .cut 6 [133, 1157], .cut 6 [133, 1157], .cut 65 [1124], .cut 7 [2148], .cut 6 [3205, 1157], .cut 7 [2148], .cut 7 [2148], .cut 65 [1124], .cut 48 [1124, 1126], .cut 19 [1124, 1126], .cut 45 [1093], .cut 15 [1124, 1126], .cut 1 [2148, 1126], .cut 3 [1124, 1126]] (by decide +kernel)

def nodeState376 : Position := ([0xcccccccc, 0xffff0000cccc, 0xffffff00cccccc, 0xf0f0f0f0c0c0c0c, 0xf0f0f0fcccccccc, 0xfff0fff0ccc0ccc, 0x3333333300000000, 0x5555555544444444], 1152657617735912652, 71777214291247308, 1085102592520621068, 1)

def group376_0States : List Position := (readCodes 6 0x354154052342042350).map (stepNumber 0xffffffffcccccccc nodeState376)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group376_0 : verifiedNodes 0xffffffffcccccccc target 6 group376_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 9 [2179, 1126], .cut 39 [1124], .cut 7 [2148, 1124], .cut 6 [1093], .cut 8 [1124, 1126], .cut 8 [1124]] (by decide +kernel)

def nodeState377 : Position := ([0xcccccccc, 0xffff0000cccc, 0xffffff00cccccc, 0xccc0ccc0ccc0ccc, 0xf0f0f0f0c0c0c0c, 0xf0f0f0fcccccccc, 0x5555555544444444], 922126094231669964, 1152657617735912652, 3689348813882916864, 2)

def group377_0States : List Position := (readCodes 1 0x330).map (stepNumber 0xffffffffcccccccc nodeState377)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group377_0 : verifiedNodes 0xffffffffcccccccc target 5 group377_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 9 [2179, 1094, 1159]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound377 : excluded 0xffffffffcccccccc target 6 nodeState377 :=
  joinSelected (ps := (group377_0States ++ [])) (codes := (readCodes 24 0x1c73c71c71cf92782382392708708f0879277977974dcc7a8231d81d83d80000a30a3823)) (by decide) (by decide) (by decide +kernel) (verified_append group377_0 (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound376 : excluded 0xffffffffcccccccc target 7 nodeState376 :=
  joinSelected (ps := (group376_0States ++ ([nodeState377] ++ []))) (codes := (readCodes 62 0x8241c78231c71c73c71c71cf823000823b271c79261c7926823927823927000ba7000ba74980870870c708792782308708f8661c749c1c74dc4dcc7a8234dc7977974dc0000004dc4dc0000874dc087697ba71d81d83d80000a30a3ba7)) (by decide) (by decide) (by decide +kernel) (verified_append group376_0 (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState377] from ⟨nodeBound377, True.intro⟩) (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro)))

def group375_1States : List Position := (readCodes 21 0xb43a43643243943843443043b72872a62962752a52652252952552152452a42).map (stepNumber 0xffffffffcccccccc nodeState375)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group375_1 : verifiedNodes 0xffffffffcccccccc target 7 group375_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 8 [1124, 1126], .cut 8 [1124], .cut 9 [2179], .cut 9 [2179], .cut 9 [2179, 1126], .cut 8 [1124], .cut 8 [1124], .cut 8 [1124, 1126], .cut 9 [2179], .cut 1 [1124, 1126], .cut 40 [1124, 1126], .cut 41 [1124, 1126], .cut 135 [1124], .cut 6 [67, 1126], .cut 43 [1093], .cut 6 [67, 1126], .cut 13 [3141], .cut 13 [3141], .cut 43 [1093], .cut 13 [3141], .cut 6 [3139, 1126]] (by decide +kernel)

def nodeState378 : Position := ([0xcccccccc, 0xffff0000cccc, 0xf0f0f00cccccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x3333333300000000, 0x5555555544444444], 4238681763007692, 72057589756382412, 1085102595754478796, 0)

def group378_0States : List Position := (readCodes 25 0xa52952852b42a42942842b32732a32932532132832b21721621521821421021720620520420).map (stepNumber 0xffffffffcccccccc nodeState378)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group378_0 : verifiedNodes 0xffffffffcccccccc target 6 group378_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 8 [133], .cut 53 [], .cut 8 [2181], .cut 53 [], .cut 6 [133], .cut 6 [133], .cut 75 [1093, 5], .cut 8 [1124], .cut 6 [3205], .cut 8 [3172], .cut 50 [1124, 1126, 1], .cut 8 [], .cut 9 [2179], .cut 4 [1093, 4], .cut 9 [2179], .cut 9 [131], .cut 8 [1124, 1126, 1], .cut 8 [], .cut 6 [67], .cut 13 [3141], .cut 13 [69], .cut 6 [3139], .cut 1 [65], .cut 16 [1091, 1093, 1], .cut 25 [1124, 1126, 1]] (by decide +kernel)

def group378_1States : List Position := (readCodes 7 0xa54954b62a62962862b52).map (stepNumber 0xffffffffcccccccc nodeState378)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group378_1 : verifiedNodes 0xffffffffcccccccc target 6 group378_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 1 [2113], .cut 94 [4], .cut 124 [2176], .cut 124 [128], .cut 94 [3076], .cut 24 [1124, 1126, 1], .cut 25 [1124, 1126, 1]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound378 : excluded 0xffffffffcccccccc target 7 nodeState378 :=
  joinSelected (ps := (group378_0States ++ (group378_1States ++ []))) (codes := (readCodes 108 0x8649268248231c71c78239268238641c71c74d869c4980871c708708769c0874d81c70c70878230870009279270008238230879270870001c71c700069c69c0001c71c700069c69c000823823000927927000823823000927927000087087000fbb866000087087000fbbfbb000000797000ba7797000000000000ba7ba700000078f1d800078f1d80001d80000000006bb000b8f0a3000b8f0a30000a36bb0006bb)) (by decide) (by decide) (by decide +kernel) (verified_append group378_0 (verified_append group378_1 (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro)))

def group375_2States : List Position := (readCodes 17 0x973873b63a63963863b53753353a53653253953553153853453).map (stepNumber 0xffffffffcccccccc nodeState375)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group375_2 : verifiedNodes 0xffffffffcccccccc target 7 group375_2States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 43 [1093], .cut 65 [1124], .cut 7 [], .cut 7 [2148], .cut 7 [1093], .cut 53 [3205], .cut 65 [1124], .cut 7 [1093], .cut 7 [2148], .cut 7 [2148], .cut 65 [1124], .cut 1 [1093], .cut 1 [1093, 1157], .cut 16 [1091, 1093], .cut 1 [1093], .cut 34 [1093], .cut 45 [1093]] (by decide +kernel)

def nodeState379 : Position := ([0xcccccccc, 0xffff0000cccc, 0xaaaaaa00888888, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0xf0f0f0fcccccccc, 0x3333333300000000, 0x5555555544444444], 48038393170921608, 72057589756382412, 6148914690950186052, 2)

def group379_0States : List Position := (readCodes 4 0x252152052132).map (stepNumber 0xffffffffcccccccc nodeState379)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group379_0 : verifiedNodes 0xffffffffcccccccc target 6 group379_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 15 [1093], .cut 36 [1124, 32], .cut 36 [1093], .cut 36 []] (by decide +kernel)

def nodeState380 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf050505cc444444, 0xf0f0f0f0c0c0c0c, 0x3333333300000000, 0x5555555544444444], 1082276807912473668, 48038393170921608, 1085102595754478796, 3)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound380 : excluded 0xffffffffcccccccc target 6 nodeState380 :=
  joinSelected (ps := []) (codes := (readCodes 48 0x86469c82369c4d80870874d80878668230871c71c769c9268238648238640874d80874d849c79779769c79782b82379708708f087287ba77977974dc1d878f78f1d8b8fb8f0a30e4)) (by decide) (by decide) (by decide +kernel) (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound379 : excluded 0xffffffffcccccccc target 7 nodeState379 :=
  joinSelected (ps := (group379_0States ++ ([nodeState380] ++ []))) (codes := (readCodes 46 0x86469c82369c69cf3e69cf3e8239278239274d80870874d80879278230878661c78648238648230000000000004d80874d80874dc79700079778f1d81d878f0a30e40e40a3)) (by decide) (by decide) (by decide +kernel) (verified_append group379_0 (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState380] from ⟨nodeBound380, True.intro⟩) (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro)))

def group375_3States : List Position := (readCodes 9 0xb65a65965865a64964b54754b73).map (stepNumber 0xffffffffcccccccc nodeState375)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group375_3 : verifiedNodes 0xffffffffcccccccc target 7 group375_3States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 34 [1093], .cut 1 [2117, 1157], .cut 65 [1124], .cut 24 [1124, 1126], .cut 25 [1124, 1126], .cut 1 [1124, 98], .cut 24 [1124, 1126], .cut 25 [1124, 1126], .cut 1 [1124, 2146]] (by decide +kernel)

end Rowsffffffffcccccccch11

end SixInput128114
