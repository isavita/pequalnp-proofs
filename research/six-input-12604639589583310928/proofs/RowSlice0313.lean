import RowSlice0312

namespace SixInput128114
open SynthesisBounds TableRestriction

namespace Rowsffffffffcccccccch11
def group456_1States : List Position := (readCodes 1 0xd50).map (stepNumber 0xffffffffcccccccc nodeState456)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group456_1 : verifiedNodes 0xffffffffcccccccc target 7 group456_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 36 [2117, 1088]] (by decide +kernel)

def nodeState467 : Position := ([0x88888888, 0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x33333333c0c0c0c0, 0x5555555544444444], 2290649224, 3435973836, 6148914690950186052, 2)

def group467_0States : List Position := (readCodes 25 0x750350a50950550150850b40740340a40940540140840b30a30930830b20a20920820b10710).map (stepNumber 0xffffffffcccccccc nodeState467)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group467_0 : verifiedNodes 0xffffffffcccccccc target 6 group467_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 35 [2117, 1088], .cut 1 [5, 2150, 1120], .cut 15 [2117, 1088], .cut 0 [2117, 1088], .cut 0 [2117, 1088], .cut 15 [2117, 1088], .cut 8 [2117, 1088], .cut 133 [1061], .cut 35 [2117, 1088], .cut 8 [2117, 1088], .cut 12 [1061], .cut 27 [2117, 1088], .cut 35 [2117, 1088], .cut 27 [2117, 1088], .cut 12 [2053, 1094], .cut 12 [1061], .cut 12 [2053, 1094], .cut 12 [1061], .cut 12 [2053, 1094], .cut 26 [1061], .cut 26 [2053, 1094], .cut 12 [1061], .cut 12 [1061], .cut 27 [2117, 1088], .cut 35 [2117, 1088]] (by decide +kernel)

def group467_1States : List Position := (readCodes 5 0xb61761960560b50).map (stepNumber 0xffffffffcccccccc nodeState467)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group467_1 : verifiedNodes 0xffffffffcccccccc target 6 group467_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 27 [2117, 1088], .cut 36 [2117, 1088], .cut 1 [2117, 1088, 1095], .cut 36 [2117, 1088], .cut 36 [2117, 1088]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound467 : excluded 0xffffffffcccccccc target 7 nodeState467 :=
  joinSelected (ps := (group467_0States ++ (group467_1States ++ []))) (codes := (readCodes 177 0x864926824823bb0823823926823864bb0863866e3a826bab926826babe3abab866926866bab823823866927866866823087bab9270874dc9264dc797b2e7977979267974dcb2e4dc4dc8234dc797a2b7977978237974dca2b4dc7978667974dcbab4dc4dc8664dc797bab7971d89261d878fd3678f78f92678f1d8d361d82dc8232dc78fc3378f78f82378f2dcc332dc78f86678f2dcc762dc2dc8662dc78fc7678f78fba77871d87977871d8ba71d878f79778f0000000a40000001c70000000000008238230000000000008238230000000000008668660000000000008668660004dc4dc0007977970004dc4dc0007977970001d81d800078f78f0001d81d800078f78f0000000e4)) (by decide) (by decide) (by decide +kernel) (verified_append group467_0 (verified_append group467_1 (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro)))

def group456_2States : List Position := (readCodes 2 0xc21f50).map (stepNumber 0xffffffffcccccccc nodeState456)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group456_2 : verifiedNodes 0xffffffffcccccccc target 7 group456_2States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 28 [1058], .cut 3 [2117, 1088]] (by decide +kernel)

def nodeState468 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xffffff00cccccc, 0xf0f0f0f0c0c0c0c, 0x33333333c0c0c0c0, 0x5555555544444444], 72057589756382412, 281470681795788, 71777214291247308, 1)

def group468_0States : List Position := (readCodes 10 0xa41941b31731b21621730630530430).map (stepNumber 0xffffffffcccccccc nodeState468)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group468_0 : verifiedNodes 0xffffffffcccccccc target 6 group468_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 0 [2117, 1088], .cut 7 [2117, 1088], .cut 0 [2117, 1088], .cut 7 [2117, 1088], .cut 3 [1124, 2150, 1120], .cut 3 [1124, 2150, 1120], .cut 1 [3172, 2150, 1120], .cut 3 [1124, 2150, 1120], .cut 13 [1124, 102, 1120], .cut 6 [1124, 2150, 1120]] (by decide +kernel)

def nodeState469 : Position := ([0xcccccccc, 0x33330000c0c0, 0xff00ff00cc00cc, 0xffffff00cccccc, 0xf0f0f0f0c0c0c0c, 0x33333333c0c0c0c0, 0x5555555544444444], 56294136398016, 281470681795788, 3689348817116774592, 0)

def group469_0States : List Position := (readCodes 1 0x321).map (stepNumber 0xffffffffcccccccc nodeState469)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group469_0 : verifiedNodes 0xffffffffcccccccc target 5 group469_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 3 [1124, 2150, 1120]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound469 : excluded 0xffffffffcccccccc target 6 nodeState469 :=
  joinSelected (ps := (group469_0States ++ [])) (codes := (readCodes 55 0x1c769c1c769c69c1c769c1c7c238660970971c729c1c72dc2dce3bc232dc8662dc2dcbbb1c73c71c71cfc23c2bc23ba7ba3ba3866a667971c769c1c71d78231d8bab8661d878f0001d81d83d8d07907907917)) (by decide) (by decide) (by decide +kernel) (verified_append group469_0 (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro))

def group468_1States : List Position := (readCodes 5 0xb32732a61961b51).map (stepNumber 0xffffffffcccccccc nodeState468)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group468_1 : verifiedNodes 0xffffffffcccccccc target 6 group468_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 47 [2116, 1088], .cut 45 [2117, 1088], .cut 15 [1124, 2150, 1120], .cut 1 [2148, 2150, 1120], .cut 3 [1124, 2150, 1120]] (by decide +kernel)

def nodeState470 : Position := ([0xcccccccc, 0xffff0000cccc, 0xffffff00cccccc, 0xf0f0f0f0c0c0c0c, 0xfff0fff0ccc0ccc, 0x33333333c0c0c0c0, 0x5555555544444444], 1152657617735912652, 71777214291247308, 1085102592520621068, 1)

def group470_0States : List Position := (readCodes 3 0x254042032).map (stepNumber 0xffffffffcccccccc nodeState470)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group470_0 : verifiedNodes 0xffffffffcccccccc target 5 group470_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 6 [67, 1124, 2183, 1152], .cut 6 [2117, 1088], .cut 8 [1124, 3170]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound470 : excluded 0xffffffffcccccccc target 6 nodeState470 :=
  joinSelected (ps := (group470_0States ++ [])) (codes := (readCodes 45 0x1c769c1c769c1c73c71c71cf823000823b2769c1c769c1c7823866087087ba31c749c1c74dc4dcc7a8234dc7977974dc0008664dc4dc000ba71d81d83d8b0790790790f)) (by decide) (by decide) (by decide +kernel) (verified_append group470_0 (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro))

def group468_2States : List Position := (readCodes 1 0xa42).map (stepNumber 0xffffffffcccccccc nodeState468)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group468_2 : verifiedNodes 0xffffffffcccccccc target 6 group468_2States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 8 [1124, 2150, 1120]] (by decide +kernel)

def nodeState471 : Position := ([0xcccccccc, 0xffff0000cccc, 0xffffff00cccccc, 0xf0f0f0f0c0c0c0c, 0x33333333c0c0c0c0, 0x33ff33ffc0ccc0cc, 0x5555555544444444], 3746770588539863244, 71777214291247308, 3689348817116774592, 1)

def group471_0States : List Position := (readCodes 1 0x52).map (stepNumber 0xffffffffcccccccc nodeState471)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group471_0 : verifiedNodes 0xffffffffcccccccc target 5 group471_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 4 [2117, 1088]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound471 : excluded 0xffffffffcccccccc target 6 nodeState471 :=
  joinSelected (ps := (group471_0States ++ [])) (codes := (readCodes 45 0x1c769c1c769c1c769c1c769c82b69c1c769c1c7ba3ba3866ba78238660870871c77971c77984dc797797000823797797e33797c7a866797ba71d81d8bb70ab9079072a3)) (by decide) (by decide) (by decide +kernel) (verified_append group471_0 (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro))

def group468_3States : List Position := (readCodes 7 0xb43a43943843b62862a52).map (stepNumber 0xffffffffcccccccc nodeState468)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group468_3 : verifiedNodes 0xffffffffcccccccc target 6 group468_3States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 8 [1124, 2150, 1120], .cut 41 [1124, 2150, 1120], .cut 42 [2117, 1088], .cut 6 [67, 2150, 1120], .cut 13 [69, 1088], .cut 13 [69, 1088], .cut 6 [3139, 2150, 1120]] (by decide +kernel)

def nodeState472 : Position := ([0xcccccccc, 0xffff0000cccc, 0x33333300c0c0c0, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x33333333c0c0c0c0, 0x5555555544444444], 14411517961224384, 72057589756382412, 3689348817116774592, 0)

def group472_0States : List Position := (readCodes 1 0x132).map (stepNumber 0xffffffffcccccccc nodeState472)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group472_0 : verifiedNodes 0xffffffffcccccccc target 5 group472_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 4 [2117, 1088]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound472 : excluded 0xffffffffcccccccc target 6 nodeState472 :=
  joinSelected (ps := (group472_0States ++ [])) (codes := (readCodes 33 0x1c769c1c769c69c1c769c1c7bab866866bab1c769c1c769c823866bab866bab7977970004dc78f78f1d82dc0a39079070a3)) (by decide) (by decide) (by decide +kernel) (verified_append group472_0 (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro))

def group468_4States : List Position := (readCodes 5 0x963863b53a53953).map (stepNumber 0xffffffffcccccccc nodeState468)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group468_4 : verifiedNodes 0xffffffffcccccccc target 6 group468_4States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 147 [2117, 1088], .cut 61 [3109], .cut 43 [2117, 1088], .cut 34 [2117, 1088], .cut 45 [2117, 1088]] (by decide +kernel)

end Rowsffffffffcccccccch11

end SixInput128114
