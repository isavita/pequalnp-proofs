import RowSlice0297

namespace SixInput128114
open SynthesisBounds TableRestriction

namespace Rowsffffffffcccccccch11
def nodeState381 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xffffff00cccccc, 0x505050544444444, 0xf0f0f0f0c0c0c0c, 0x3333333300000000, 0x5555555544444444], 361700865251492932, 1085102595754478796, 6148914690950186052, 0)

def group381_0States : List Position := (readCodes 6 0x143043242142241141).map (stepNumber 0xffffffffcccccccc nodeState381)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group381_0 : verifiedNodes 0xffffffffcccccccc target 6 group381_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 7 [2148, 2085], .cut 2 [2052, 1157], .cut 9 [2179, 2084], .cut 8 [2051, 1157], .cut 34 [1093, 32], .cut 34 [1124]] (by decide +kernel)

def nodeState382 : Position := ([0xcccccccc, 0xffff0000cccc, 0xfafafa00888888, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x3333333300000000, 0x5555555544444444], 70644695835379848, 72057589756382412, 361700865251492932, 2)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound382 : excluded 0xffffffffcccccccc target 6 nodeState382 :=
  joinSelected (ps := []) (codes := (readCodes 36 0x86469c82369c4d80870874d808786682308792669c1c71c78648238648234d80874d80874dc797ba779778f1d81d878f0a30e4b8fb8f)) (by decide) (by decide) (by decide +kernel) (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro)

def group381_1States : List Position := (readCodes 1 0x343).map (stepNumber 0xffffffffcccccccc nodeState381)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group381_1 : verifiedNodes 0xffffffffcccccccc target 6 group381_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 34 []] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound381 : excluded 0xffffffffcccccccc target 7 nodeState381 :=
  joinSelected (ps := (group381_0States ++ ([nodeState382] ++ (group381_1States ++ [])))) (codes := (readCodes 29 0x8648238238641c78238648238640874d80874d8000000000000ba7000000ba71d80000001d8b8fb8f0a30e4)) (by decide) (by decide) (by decide +kernel) (verified_append group381_0 (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState382] from ⟨nodeBound382, True.intro⟩) (verified_append group381_1 (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro))))

def group375_4States : List Position := (readCodes 3 0xb75a75975).map (stepNumber 0xffffffffcccccccc nodeState375)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group375_4 : verifiedNodes 0xffffffffcccccccc target 7 group375_4States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 36 [1124], .cut 36 [1124], .cut 72 [1124]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound375 : excluded 0xffffffffcccccccc target 8 nodeState375 :=
  joinSelected (ps := (group375_0States ++ ([nodeState376] ++ (group375_1States ++ ([nodeState378] ++ (group375_2States ++ ([nodeState379] ++ (group375_3States ++ ([nodeState381] ++ (group375_4States ++ [])))))))))) (codes := (readCodes 231 0x8649268248231c71c78239268238641c71c70001c71c70009269260001c71c70009269260008238230009279270008238230009279274d869c4980871c708708769c0874d81c70c70878230870009279270008238230879270870000008660001c71c700069c69c0001c71c700069c69c000823823000e3be3b000823823000e3be3b0000000000000000000000000000000000000000870870000000000000870870000000000001c71c7ba73cf3c7ba71c71c70003cf1cfba7823823000a2b82b000823823ba7a2ba23ba7000ba7000000000000000000ba7000ba7ba708708700028f08f000087087ba728f2870000007971d81c71c700069c69c0001c71c71d869c1d71d88231d8000c338330008238231d8c331d80000000001d80001d81d80001d80000000001d80870870004970970000870871d849748700000078f000ba7ba71d80001d86bb0006bb0a30000a30a30000a36bb0006bb)) (by decide) (by decide) (by decide +kernel) (verified_append group375_0 (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState376] from ⟨nodeBound376, True.intro⟩) (verified_append group375_1 (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState378] from ⟨nodeBound378, True.intro⟩) (verified_append group375_2 (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState379] from ⟨nodeBound379, True.intro⟩) (verified_append group375_3 (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState381] from ⟨nodeBound381, True.intro⟩) (verified_append group375_4 (show verifiedNodes 0xffffffffcccccccc target 7 [] from True.intro))))))))))

def group351_2States : List Position := (readCodes 23 0xc61f51e51d51c51f41b41741341e41641d41541c41841441041f31e31d31c31f21e21).map (stepNumber 0xffffffffcccccccc nodeState351)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group351_2 : verifiedNodes 0xffffffffcccccccc target 8 group351_2States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 3 [1093], .cut 3 [1093], .cut 6 [1093], .cut 13 [3141], .cut 6 [1093], .cut 6 [1093], .cut 6 [133], .cut 6 [133], .cut 65 [], .cut 65 [], .cut 7 [], .cut 7 [1093], .cut 6 [3205], .cut 2 [1093], .cut 7 [], .cut 7 [], .cut 65 [], .cut 65 [], .cut 48 [1093], .cut 48 [1093], .cut 19 [1093], .cut 48 [1093], .cut 33 [1093]] (by decide +kernel)

def nodeState383 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0xf0f0f0fcccccccc, 0x3333333300000000, 0x5555555544444444, 0x5555ffff4444cccc], 6149102338071383244, 281470681795788, 6148914690950186052, 1)

def group383_0States : List Position := (readCodes 15 0x672572472742642542442b71771b61661770670570470).map (stepNumber 0xffffffffcccccccc nodeState383)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group383_0 : verifiedNodes 0xffffffffcccccccc target 7 group383_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 0 [1093], .cut 36 [1093], .cut 0 [1093], .cut 36 [1093], .cut 15 [1093], .cut 34 [1093], .cut 1 [1093, 3109], .cut 34 [1093], .cut 8 [1028], .cut 9 [1028], .cut 8 [1028], .cut 9 [1028], .cut 3 [3, 1126], .cut 45 [1093], .cut 3 [2051, 1126]] (by decide +kernel)

def nodeState384 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0xf0f0f0fcccccccc, 0x3333333300000000, 0x5500ff004400cc00, 0x5555555544444444], 6125175869829860352, 71777214291247308, 6149102338071383244, 3)

def group384_0States : List Position := (readCodes 4 0x364264164064).map (stepNumber 0xffffffffcccccccc nodeState384)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group384_0 : verifiedNodes 0xffffffffcccccccc target 6 group384_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 9 [1028, 4], .cut 9 [1093], .cut 158 [2149], .cut 9 []] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound384 : excluded 0xffffffffcccccccc target 7 nodeState384 :=
  joinSelected (ps := (group384_0States ++ [])) (codes := (readCodes 46 0x3cf1c73cf1c78241c78231c7823a2ba2b8231c79261c79260000000000008239278239274980870870c708728f28f0870879278230878667971d878f78f1d80a32ab2ab0a3)) (by decide) (by decide) (by decide +kernel) (verified_append group384_0 (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro))

def group383_1States : List Position := (readCodes 14 0xb54a54954854773673573473763563a53953b43743).map (stepNumber 0xffffffffcccccccc nodeState383)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group383_1 : verifiedNodes 0xffffffffcccccccc target 7 group383_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 1 [2117, 1061], .cut 65 [1028], .cut 24 [1093, 1061], .cut 25 [1093, 1061], .cut 27 [1093, 3109], .cut 17 [1152], .cut 6 [2, 1126], .cut 27 [1093], .cut 6 [2050, 1126], .cut 27 [1093], .cut 1 [65, 1061], .cut 24 [1093, 1061], .cut 25 [1093, 1061], .cut 1 [2113, 1061]] (by decide +kernel)

def nodeState385 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0x505050544444444, 0xf0f0f0f0c0c0c0c, 0x3333333300000000, 0x5555555544444444, 0x5555ffff4444cccc], 361700865251492932, 1085102595754478796, 6148914690950186052, 0)

def group385_0States : List Position := (readCodes 3 0x373331031).map (stepNumber 0xffffffffcccccccc nodeState385)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group385_0 : verifiedNodes 0xffffffffcccccccc target 6 group385_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 34 [1093, 32], .cut 7 [4, 2085], .cut 72 [3200]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound385 : excluded 0xffffffffcccccccc target 7 nodeState385 :=
  joinSelected (ps := (group385_0States ++ [])) (codes := (readCodes 31 0xd36c74823823c748648238238640001c78238648238640874d80874d84dc7977974dc00078f78f000b8fb8f0a30e4)) (by decide) (by decide) (by decide +kernel) (verified_append group385_0 (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro))

def group383_2States : List Position := (readCodes 3 0xb64a64964).map (stepNumber 0xffffffffcccccccc nodeState383)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group383_2 : verifiedNodes 0xffffffffcccccccc target 7 group383_2States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 36 [2176], .cut 36 [2176], .cut 72 [1152]] (by decide +kernel)

def nodeState386 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0x5050f0f4444cccc, 0xf0f0f0f0c0c0c0c, 0x3333333300000000, 0x5555555544444444], 361711903317478604, 1085102595754478796, 6149102338071383244, 0)

def group386_0States : List Position := (readCodes 25 0x963863b53a53953853b43a43943843732632532432b31731631531831431031730630530430).map (stepNumber 0xffffffffcccccccc nodeState386)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group386_0 : verifiedNodes 0xffffffffcccccccc target 6 group386_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 34 [133], .cut 36 [1093], .cut 36 [2176], .cut 36 [3141], .cut 6 [133], .cut 6 [133], .cut 34 [1093, 160], .cut 7 [2052], .cut 6 [3205], .cut 7 [4], .cut 34 [1093, 160], .cut 56 [67], .cut 159 [1093], .cut 56 [2115], .cut 77 [2149], .cut 6 [2], .cut 27 [1093], .cut 27 [2117], .cut 6 [2050], .cut 48 [65], .cut 16 [1060, 1060, 1], .cut 25 [1093, 1061, 1], .cut 48 [2113], .cut 26 [5], .cut 36 [2176]] (by decide +kernel)

end Rowsffffffffcccccccch11

end SixInput128114
