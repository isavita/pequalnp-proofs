import RowSlice0338

namespace SixInput128114
open SynthesisBounds TableRestriction

namespace Rowsffffffffcccccccch11
def nodeState622 : Position := ([0xc0c0c0c0, 0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x3333333388888888, 0x5555555544444444], 3689348816173566088, 2290649224, 3689348813882916864, 1)

def group622_0States : List Position := (readCodes 25 0xa60960560160860b50750350a50950550150850940540b30a30930830b20a20920820b10710).map (stepNumber 0xffffffffcccccccc nodeState622)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group622_0 : verifiedNodes 0xffffffffcccccccc target 6 group622_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 12 [2053, 1088], .cut 1 [69, 2086, 1120], .cut 6 [133, 2086, 1120], .cut 13 [2053, 1088], .cut 13 [2053, 1088], .cut 6 [3205, 2086, 1120], .cut 8 [2053, 1088], .cut 68 [2053, 1088], .cut 112 [2117], .cut 8 [2053, 1088], .cut 65 [2053, 1088], .cut 1 [1093, 2086, 1120], .cut 36 [2112, 1089], .cut 26 [1061], .cut 26 [2117, 1094], .cut 62 [1061], .cut 35 [2117], .cut 12 [], .cut 12 [], .cut 12 [2053, 1088], .cut 35 [2117], .cut 36 [1056, 97], .cut 46 [2117, 1089], .cut 36 [1056, 97], .cut 36 [2112, 1089]] (by decide +kernel)

def group622_1States : List Position := (readCodes 16 0xb61761561861751a51951551151b41741541841b60760360).map (stepNumber 0xffffffffcccccccc nodeState622)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group622_1 : verifiedNodes 0xffffffffcccccccc target 6 group622_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 18 [3232, 1088], .cut 17 [3232, 1088], .cut 18 [3232, 1088], .cut 12 [2053, 1088], .cut 65 [2053, 1088], .cut 12 [2053, 1088], .cut 12 [2053, 1088], .cut 1 [2117, 1094], .cut 1 [2117, 1094], .cut 16 [2084, 2085], .cut 35 [2117], .cut 1 [2117], .cut 35 [2117], .cut 36 [2117, 1089], .cut 36 [2117, 1089], .cut 36 [2117, 1089]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound622 : excluded 0xffffffffcccccccc target 7 nodeState622 :=
  joinSelected (ps := (group622_0States ++ (group622_1States ++ []))) (codes := (readCodes 231 0x864926824823bb08238239261c7864bb01c7866e3a826bab926826babe3abab866926866bab823823866927866866823823bab9279234dc9264dc797b2e7977979267974dcb2e4dc7978237974dca2b4dc4dc8234dc797a2b7977978667974dcbab4dc4dc8664dc797bab7971d89261d878fd3678f78f92678f1d8d361d878f82378f1d8c331d81d88231d878fc3378f78f86678f2dcc762dc2dc8662dc78fc7678f78fba77871d87977871d8ba71d878f79778f0000000a40a39260a30a3000e1c000926e1c0a30000a30008238230000000000a38230a30000000e60a30000a30008668662ab7977970a3ba70a30a37977972abba7c5c4b378f78f0a3a7a0a30a378f78f4b3a7aa5c0000000000009269260000000000009269260000000000008238230000000000008238230000000870007977970004dc4dc0007977970004dc4dc00078f78f0002dc2dc00078f78f0002dc2dc000000b8f)) (by decide) (by decide) (by decide +kernel) (verified_append group622_0 (verified_append group622_1 (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro)))

def group621_2States : List Position := (readCodes 6 0xb72772970570960560).map (stepNumber 0xffffffffcccccccc nodeState621)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group621_2 : verifiedNodes 0xffffffffcccccccc target 7 group621_2States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 35 [2117], .cut 16 [2084, 2085], .cut 36 [2117], .cut 1 [2117, 1062], .cut 36 [2117], .cut 36 [2117]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound621 : excluded 0xffffffffcccccccc target 8 nodeState621 :=
  joinSelected (ps := (group621_0States ++ (group621_1States ++ ([nodeState622] ++ (group621_2States ++ []))))) (codes := (readCodes 180 0x864926824823bb0823823926823864bb0863866e3a826bab926826babe3abab866926866bab823823866927866866823823bab9279234dc9264dc797b2e7977979267974dcb2e4dc797823797c7aa2b82bc7a823823797a2b7977978667974dcbab4dc4dc8664dc797bab7971d89261d878fd3678f78f92678f1d8d361d878f82378fa7ac33833a7a82382378fc3378f78f86678f2dcc762dc2dc8662dc78fc7678f78fba77871d87977871d8ba71d878f79778f0000000a40000001c70000000000000000000008668660000000000008668660004dc4dc0007977970004dc4dc0007977970001d81d800078f78f0001d81d800078f78f0000000e4000000000000000000000000000000000000)) (by decide) (by decide) (by decide +kernel) (verified_append group621_0 (verified_append group621_1 (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState622] from ⟨nodeBound622, True.intro⟩) (verified_append group621_2 (show verifiedNodes 0xffffffffcccccccc target 7 [] from True.intro)))))

def group401_9States : List Position := (readCodes 2 0xc32f61).map (stepNumber 0xffffffffcccccccc nodeState401)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group401_9 : verifiedNodes 0xffffffffcccccccc target 8 group401_9States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 28 [], .cut 3 [2117]] (by decide +kernel)

def nodeState623 : Position := ([0xc0c0c0c0, 0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xffffff00cccccc, 0xf0f0f0f0c0c0c0c, 0x3333333300000000, 0x5555555544444444], 72057589756382412, 281470681795788, 71777214291247308, 1)

def group623_0States : List Position := (readCodes 9 0xa40640240940540140840440040).map (stepNumber 0xffffffffcccccccc nodeState623)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group623_0 : verifiedNodes 0xffffffffcccccccc target 7 group623_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 13 [69], .cut 13 [69], .cut 43 [2117], .cut 13 [1124], .cut 147 [2117], .cut 13 [1124], .cut 13 [], .cut 13 [69], .cut 13 [1124]] (by decide +kernel)

def nodeState624 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xffffff000c0c0c, 0xf0f0f0f0c0c0c0c, 0x3333333300000000, 0x5555555544444444], 72057589743750156, 3233857728, 72057589756382412, 3)

def group624_0States : List Position := (readCodes 10 0xb40740540840730630530430610410).map (stepNumber 0xffffffffcccccccc nodeState624)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group624_0 : verifiedNodes 0xffffffffcccccccc target 6 group624_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 70 [3170], .cut 0 [2117, 1157, 3073], .cut 53 [67], .cut 11 [1157], .cut 12 [], .cut 11 [3205], .cut 12 [1124, 3078], .cut 65 [1124, 3075], .cut 12 [1124, 3078], .cut 12 [1124, 3078]] (by decide +kernel)

def nodeState625 : Position := ([0xffff0000cccc, 0xff00ff00cc00cc, 0xffffff000c0c0c, 0xf0f0f0f0c0c0c0c, 0x33333333cccccccc, 0x5555555544444444], 3689348817318890700, 3435973836, 3689348813882916864, 1)

def group625_0States : List Position := (readCodes 14 0xb42842a32932b51851a31931b40840a30930a20920).map (stepNumber 0xffffffffcccccccc nodeState625)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group625_0 : verifiedNodes 0xffffffffcccccccc target 5 group625_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 75 [2117, 3232, 1127], .cut 70 [3170, 1094], .cut 13 [69, 1157, 3073, 1160], .cut 6 [2117, 1157, 3073, 1160], .cut 70 [3170, 1094], .cut 147 [2117, 1094], .cut 147 [2117, 1094], .cut 8 [2117, 1157, 3073, 1160], .cut 41 [2117, 1157, 3073, 1160], .cut 42 [2117, 1094], .cut 7 [2117, 1094], .cut 53 [3205, 1094], .cut 176 [36, 1094], .cut 147 [2117, 1094]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound625 : excluded 0xffffffffcccccccc target 6 nodeState625 :=
  joinSelected (ps := (group625_0States ++ [])) (codes := (readCodes 180 0xe41c71c70a3bb00a30a31c71c70e4bb0fa00e669c69cbab1c71c7bab69c69c0e61c71c7bab0a30a30e69270e60e60a30a3bab9279231e6926d189071c71c79079269071e61c71c70000a30a39076bb9079070a39070006bbb8f9070e6087000fbb0870000e60e6907fbb9070001c71c77973cf3c77971c71c70003cf1cfba70a3f977972ab7977970a3797ba72ab2a37970e6797000babba30000e6697797bab697797907907ba7b0f90fba7907907797b0fb071d81c71c778f69c78f78f1c71c71d869c1d70000a3f8f78f4b378f78f0a378f0004b34a378f0e678f0004f60f60000e668f78f4f668f78f907907000d1791700090790778fd17d0778fba77871d87977871d8ba71d878f79778f)) (by decide) (by decide) (by decide +kernel) (verified_append group625_0 (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro))

def nodeState626 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xffffff000c0c0c, 0xf0f0f0f0c0c0c0c, 0x33333333cccccccc, 0x5555555544444444], 3689348817318890700, 3435973836, 3689348813882916864, 1)

def group626_0States : List Position := (readCodes 1 0x131).map (stepNumber 0xffffffffcccccccc nodeState626)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group626_0 : verifiedNodes 0xffffffffcccccccc target 5 group626_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 8 [1124, 1094]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound626 : excluded 0xffffffffcccccccc target 6 nodeState626 :=
  joinSelected (ps := (group626_0States ++ [])) (codes := (readCodes 65 0x1c78231c786369c1c769c1c78238668239239261c79261c7823e3b823e3b087087866fbb1c73c71c71cf823797797a23797ba36976977974dcba77971c778f1c71d782378f78fc2378f87668f68f78f2dc00078f7877871d878f1c79261c7e1c0a3)) (by decide) (by decide) (by decide +kernel) (verified_append group626_0 (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro))

def group624_1States : List Position := (readCodes 25 0xa43943843b62862a52952a42942732632532432a51951a41941731a31631931531131431950).map (stepNumber 0xffffffffcccccccc nodeState624)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group624_1 : verifiedNodes 0xffffffffcccccccc target 6 group624_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 16 [2084, 1124, 3073], .cut 6 [3205], .cut 8 [1124], .cut 8 [1124], .cut 75 [2117, 3232], .cut 6 [133], .cut 70 [3170], .cut 8 [3172], .cut 13 [69, 1157, 3073], .cut 6 [2117, 1157, 3073], .cut 48 [2117, 1157, 3073], .cut 19 [2117, 1157, 3073], .cut 8 [], .cut 138 [2117, 3232], .cut 8 [], .cut 53 [3205], .cut 147 [2117], .cut 8 [2117, 1157, 3073], .cut 1 [2117, 1157, 3073], .cut 40 [2117, 1157, 3073], .cut 41 [2117, 1157, 3073], .cut 42 [2117], .cut 6 [67], .cut 7 [2117], .cut 53 [3205]] (by decide +kernel)

end Rowsffffffffcccccccch11

end SixInput128114
