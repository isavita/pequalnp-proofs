import RowSlice0311

namespace SixInput128114
open SynthesisBounds TableRestriction

namespace Rowsffffffffcccccccch11
def nodeState462 : Position := ([0xcccc, 0xcccccccc, 0xff00ff00cc00cc, 0xffffff00cccccc, 0xf0f0f0f0c0c0c0c, 0x33333333c0c0c0c0, 0x5555555544444444], 72057589756382412, 281470681795788, 71777214291247308, 1)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound462 : excluded 0xffffffffcccccccc target 6 nodeState462 :=
  joinSelected (ps := []) (codes := (readCodes 42 0x1c769c1c769c69c1c769c1c78238660870871c769c1c769c823a7a823e2b866fab866bbb1c73c71c71cf82382b823a23ba3ba3866a667976bb9179176ab78f)) (by decide) (by decide) (by decide +kernel) (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro)

def group457_3States : List Position := (readCodes 5 0xb52852b42842a32).map (stepNumber 0xffffffffcccccccc nodeState457)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group457_3 : verifiedNodes 0xffffffffcccccccc target 6 group457_3States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 3 [133, 2150, 1120], .cut 6 [133, 2150, 1120], .cut 6 [133, 2150, 1120], .cut 70 [1058], .cut 61 [3109]] (by decide +kernel)

def nodeState463 : Position := ([0xcccc, 0xcccccccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x33333333c0c0c0c0, 0x5555555544444444, 0x5555ffff4444cccc], 6149102338071383244, 281470681795788, 6148914690950186052, 1)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound463 : excluded 0xffffffffcccccccc target 6 nodeState463 :=
  joinSelected (ps := []) (codes := (readCodes 42 0x69c874823823c641c78231c7863876866866c668261c7bab1c78238660870874dc7977974dc1c73c71c71cf4dc7977974dc7974dc4dc7974f49179174e41d8)) (by decide) (by decide) (by decide +kernel) (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro)

def group457_4States : List Position := (readCodes 1 0xa62).map (stepNumber 0xffffffffcccccccc nodeState457)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group457_4 : verifiedNodes 0xffffffffcccccccc target 6 group457_4States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 15 [133, 2150, 1120]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound457 : excluded 0xffffffffcccccccc target 7 nodeState457 :=
  joinSelected (ps := (group457_0States ++ ([nodeState458] ++ (group457_1States ++ ([nodeState461] ++ (group457_2States ++ ([nodeState462] ++ (group457_3States ++ ([nodeState463] ++ (group457_4States ++ [])))))))))) (codes := (readCodes 231 0x8641c71c782369c69c8231c71c786469c69c86669c69cbab1c71c7bab69c69c8661c71c7bab823823866927866866823087bab9270874dc1c71c77973cf3c77971c71c74dc3cf1cf4dc8234dc797a2b7977978237974dca2b4dc7978667974dcbab4dc4dc8664dc797bab797a7a1c71c700069c69c0001c71c7a7a69c69c000823823a7ac33833a7a823823000c33c23000866866a7ac76faba7a866866000c76c66a7aba7ba7000797797000ba7ba7a7a7977974f41c71c7d17926d17d171c71c74f4926d184b30004b3d17823d17d17000d174b3823823d17000d174b38668664b3000c17d17866c176bb797797d17ba7d17d177977976bbba7ba7d17000d17000a7aa7a0000009170001c71c700069c69c0001c71c700069c69c00000000000082382300000000000082382300000000000086686600000000000086686600000000000079779700000000000079779700000078f000000907)) (by decide) (by decide) (by decide +kernel) (verified_append group457_0 (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState458] from ⟨nodeBound458, True.intro⟩) (verified_append group457_1 (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState461] from ⟨nodeBound461, True.intro⟩) (verified_append group457_2 (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState462] from ⟨nodeBound462, True.intro⟩) (verified_append group457_3 (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState463] from ⟨nodeBound463, True.intro⟩) (verified_append group457_4 (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro))))))))))

def group456_0States : List Position := (readCodes 19 0xf40740e40d40540c40f30730e30d30530c30f20e20d20c20f10e10d10).map (stepNumber 0xffffffffcccccccc nodeState456)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group456_0 : verifiedNodes 0xffffffffcccccccc target 7 group456_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 7 [2117, 1088], .cut 0 [2117, 1088], .cut 2 [2117, 1088], .cut 8 [2117, 1088], .cut 9 [2117, 1088], .cut 133 [1061], .cut 11 [2117, 1088], .cut 12 [1061], .cut 65 [1058], .cut 65 [1058], .cut 1 [2117, 1088], .cut 12 [1061], .cut 12 [1061], .cut 1 [2117, 1088], .cut 1 [1061], .cut 16 [2084], .cut 12 [1061], .cut 1 [], .cut 1 [2117, 1088]] (by decide +kernel)

def nodeState464 : Position := ([0x44444444, 0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x33333333c0c0c0c0, 0x5555555544444444], 1145324612, 3435973836, 6148914690950186052, 0)

def group464_0States : List Position := (readCodes 11 0x840b30a30930830b20a20920820b10710).map (stepNumber 0xffffffffcccccccc nodeState464)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group464_0 : verifiedNodes 0xffffffffcccccccc target 6 group464_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 35 [2117, 1088], .cut 1 [2053, 2150, 1120], .cut 33 [2117, 1088], .cut 34 [2117, 1088], .cut 34 [2117, 1088], .cut 33 [2117, 1088], .cut 8 [2117, 1088], .cut 133 [1061], .cut 69 [2117, 1088], .cut 8 [2117, 1088], .cut 26 [2117, 1088]] (by decide +kernel)

def nodeState465 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f4c4c4c4c, 0x33333333c0c0c0c0, 0x5555555544444444], 1085102593598573644, 1145324612, 1085102592520621068, 1)

def group465_0States : List Position := (readCodes 2 0x730530).map (stepNumber 0xffffffffcccccccc nodeState465)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group465_0 : verifiedNodes 0xffffffffcccccccc target 5 group465_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 1 [1093, 2150, 1120], .cut 1 [3141, 2150, 1120]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound465 : excluded 0xffffffffcccccccc target 6 nodeState465 :=
  joinSelected (ps := (group465_0States ++ [])) (codes := (readCodes 180 0x8649260c708769c08708792608786469c69c86669c1c7bab9261c7bab69c69c866926866bab087087866927866866087087bab9274d84dc92649c79769c7977979267974dc69c4dc4dc08708779728f2877970870874dc28f08fba7866ba3797bab797797866797ba7baba661d89261d878f69c78f78f92678f1d869c1d82dc08708778f49748778f0870872dc4970971d88661d878fc7678f78f86678f1d8c761d878fba77871d87977871d8ba71d878f79778f0e469c84780792680780769c8070e4926d180a30870878078238078070870870a38230a31e60009078078668078070008071e6866c58a0f797a07807ba7807807797807a0fba780fc1778fc07807a7a80780778f807c17a7a817)) (by decide) (by decide) (by decide +kernel) (verified_append group465_0 (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro))

def group464_1States : List Position := (readCodes 1 0x540).map (stepNumber 0xffffffffcccccccc nodeState464)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group464_1 : verifiedNodes 0xffffffffcccccccc target 6 group464_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 62 [2117, 1088]] (by decide +kernel)

def nodeState466 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0xf0f0f0f4c4c4c4c, 0x33333333c0c0c0c0, 0x5555555544444444], 1085102593598573644, 1145324612, 1085102592520621068, 1)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound466 : excluded 0xffffffffcccccccc target 6 nodeState466 :=
  joinSelected (ps := []) (codes := (readCodes 81 0x82469c82369c1c71c769c92682392782392769c92669c92682392708708786649c7977974dc4dc7977974dcba7797797ba77974dc4dc7971d878f78f1d82dc78f78f2dc1d878f78f1d878f2dc2dc78f7877871d878f69c0a3d18d180a38231e60a39079070a31e61e60a38078077970a37972a378f0a378f4a3)) (by decide) (by decide) (by decide +kernel) (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro)

def group464_2States : List Position := (readCodes 18 0x761a61961561b60760b50750350a50950550150850b40740340a40).map (stepNumber 0xffffffffcccccccc nodeState464)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group464_2 : verifiedNodes 0xffffffffcccccccc target 6 group464_2States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 12 [5, 1094], .cut 26 [2117, 1088], .cut 12 [5, 1094], .cut 26 [2117, 1088], .cut 12 [5, 1094], .cut 26 [2117, 1088], .cut 12 [5, 1094], .cut 26 [2117, 1088], .cut 26 [2117, 1088], .cut 27 [], .cut 27 [2053], .cut 27 [2117, 1088], .cut 72 [2117, 1088], .cut 1 [2117, 1088, 3143], .cut 36 [3232, 2150, 1120], .cut 36 [3232, 2150, 1120], .cut 35 [2117, 1088], .cut 72 [2117, 1088]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound464 : excluded 0xffffffffcccccccc target 7 nodeState464 :=
  joinSelected (ps := (group464_0States ++ ([nodeState465] ++ (group464_1States ++ ([nodeState466] ++ (group464_2States ++ [])))))) (codes := (readCodes 183 0x864926824823bb0823823926823864bb0863866e3a826bab926826babe3abab866926866bab823823866927866866823087bab9270874dc9264dc797b2e7977979267974dcb2e4dc4dc8234dc797a2b7977978237974dca2b4dc7978667974dcbab4dc4dc8664dc797bab7971d89261d878fd3678f78f92678f1d8d361d82dc8232dc78fc3378f78f82378f2dcc332dc78f86678f2dcc762dc2dc8662dc78fc7678f78fba77871d87977871d8ba71d878f79778f0e40000e4000926926000000d180000001c70000000000008238230000000000008238230000000000008668660000000000008668660007977970004dc4dc0007977970004dc4dc00078f78f0001d81d800078f78f0001d81d8000000907)) (by decide) (by decide) (by decide +kernel) (verified_append group464_0 (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState465] from ⟨nodeBound465, True.intro⟩) (verified_append group464_1 (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState466] from ⟨nodeBound466, True.intro⟩) (verified_append group464_2 (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro))))))

end Rowsffffffffcccccccch11

end SixInput128114
