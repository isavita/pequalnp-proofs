import RowSlice0310

namespace SixInput128114
open SynthesisBounds TableRestriction

namespace Rowsffffffffcccccccch11
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound444 : excluded 0xffffffffcccccccc target 8 nodeState444 :=
  joinSelected (ps := (group444_0States ++ ([nodeState445] ++ ([nodeState448] ++ (group444_1States ++ ([nodeState449] ++ (group444_2States ++ ([nodeState450] ++ ([nodeState453] ++ (group444_3States ++ ([nodeState454] ++ (group444_4States ++ ([nodeState455] ++ (group444_5States ++ [])))))))))))))) (codes := (readCodes 258 0x8649268248231c71c78239268238641c71c786669c69cbab1c71c7bab69c69c8661c71c7bab823823866927866866823823bab9279230001c71c700069c69c0001c71c700069c69c000823823000a2ba2b000823823000a2ba2b000866866000babbab000866866000babbab0001c71c77973cf3c77971c71c70003cf1cf797823797000a2ba2b000823823797a2b797797866797000babbab000866866797bab7970000004dc1d81c71c778f69c78f78f1c71c71d869c1d778f82378fa7ac33833a7a82382378fc3378f78f86678f2dcc762dc2dc8662dc78fc7678f2dc0002dc78f00078f78f00078f2dc0002dc78f0007871d87977871d80001d878f79778f0e41c71c70a39260a30a31c71c70e49260e30000000000000000a70a30000a30008668662ab0002ab0a30000a30a30000a32ab0002ab2ab7977970a30000a30a37977972ab0002ab4b378f78f0a3a7a0a30a378f78f4b3a7a4a30001c71c700069c69c0001c71c700069c69c000000000000000087000000000000797797000000000)) (by decide) (by decide) (by decide +kernel) (verified_append group444_0 (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState445] from ⟨nodeBound445, True.intro⟩) (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState448] from ⟨nodeBound448, True.intro⟩) (verified_append group444_1 (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState449] from ⟨nodeBound449, True.intro⟩) (verified_append group444_2 (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState450] from ⟨nodeBound450, True.intro⟩) (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState453] from ⟨nodeBound453, True.intro⟩) (verified_append group444_3 (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState454] from ⟨nodeBound454, True.intro⟩) (verified_append group444_4 (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState455] from ⟨nodeBound455, True.intro⟩) (verified_append group444_5 (show verifiedNodes 0xffffffffcccccccc target 7 [] from True.intro))))))))))))))

def group401_3States : List Position := (readCodes 7 0xd40940540f30b30e30a30).map (stepNumber 0xffffffffcccccccc nodeState401)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group401_3 : verifiedNodes 0xffffffffcccccccc target 8 group401_3States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 69 [], .cut 133 [], .cut 8 [], .cut 162 [2117], .cut 65 [], .cut 1 [1093], .cut 65 []] (by decide +kernel)

def nodeState456 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x33333333c0c0c0c0, 0x5555555544444444], 3689348817116774592, 3233857728, 3689348813882916864, 1)

def nodeState457 : Position := ([0xcccc, 0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x33333333c0c0c0c0, 0x5555555544444444], 52428, 3435973836, 281470681795788, 0)

def group457_0States : List Position := (readCodes 13 0x840b30730330a30930530130830b20720b10710).map (stepNumber 0xffffffffcccccccc nodeState457)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group457_0 : verifiedNodes 0xffffffffcccccccc target 6 group457_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 0 [2117, 1088], .cut 1 [2181, 2150, 1120], .cut 2 [2117, 1088], .cut 1 [3205, 2150, 1120], .cut 3 [2117, 1088], .cut 4 [2117, 1088], .cut 5 [2117, 1088], .cut 4 [2117, 1088], .cut 3 [133, 2150, 1120], .cut 3 [2117, 1088], .cut 3 [133, 2150, 1120], .cut 3 [2117, 1088], .cut 6 [2117, 1088]] (by decide +kernel)

def nodeState458 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0ccccc, 0x33333333c0c0c0c0, 0x5555555544444444], 1085102592520670412, 52428, 1085102592520621068, 1)

def group458_0States : List Position := (readCodes 2 0x730530).map (stepNumber 0xffffffffcccccccc nodeState458)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group458_0 : verifiedNodes 0xffffffffcccccccc target 5 group458_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 1 [1093, 2150, 1120], .cut 1 [3141, 2150, 1120]] (by decide +kernel)

def nodeState459 : Position := ([0xcccccccc, 0xff00ff00cc00cc, 0xffffff00cccccc, 0xf0f0f0f0c0ccccc, 0x33333333c0c0c0c0, 0x5555555544444444], 72057589756382412, 281470681795788, 71777214291247308, 1)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound459 : excluded 0xffffffffcccccccc target 5 nodeState459 :=
  joinSelected (ps := []) (codes := (readCodes 41 0xc708708769c1c77a01c71d70871d80870971c729c1c72dc08768f0872dc78f78f1d8bbb1c73c71c71cf08728708708f1d8ba31d83d8797e0f8078076ab)) (by decide) (by decide) (by decide +kernel) (show verifiedNodes 0xffffffffcccccccc target 4 [] from True.intro)

def group458_1States : List Position := (readCodes 3 0xb31831a21).map (stepNumber 0xffffffffcccccccc nodeState458)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group458_1 : verifiedNodes 0xffffffffcccccccc target 5 group458_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 3 [133, 1120, 2183, 1152], .cut 6 [133, 1120, 2183, 1152], .cut 6 [133, 1120, 2183, 1152]] (by decide +kernel)

def nodeState460 : Position := ([0xcccccccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0ccccc, 0x33333333c0c0c0c0, 0x5555555544444444, 0x5555ffff4444cccc], 6149102338071383244, 281470681795788, 6148914690950186052, 1)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound460 : excluded 0xffffffffcccccccc target 5 nodeState460 :=
  joinSelected (ps := []) (codes := (readCodes 41 0x29c3dc0870872dc0c70870878631d878f78fc661c778f1c71d708778f0870970dc7977972dc1c73c71c71cf08728708708f7877874dc78f2dc8078074e4)) (by decide) (by decide) (by decide +kernel) (show verifiedNodes 0xffffffffcccccccc target 4 [] from True.intro)

def group458_2States : List Position := (readCodes 1 0xa51).map (stepNumber 0xffffffffcccccccc nodeState458)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group458_2 : verifiedNodes 0xffffffffcccccccc target 5 group458_2States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 15 [133, 1120, 2183, 1152]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound458 : excluded 0xffffffffcccccccc target 6 nodeState458 :=
  joinSelected (ps := (group458_0States ++ ([nodeState459] ++ (group458_1States ++ ([nodeState460] ++ (group458_2States ++ [])))))) (codes := (readCodes 180 0x8641c70c708769c0870871c708786469c69c8661c71c7bab7a07a0bab1c71c78667a07a0bab087087866927866866087087bab9274974dc1c71c77973cf3c77971c71c74dc3cf1cf4dc08708779728f2877970870874dc28f08f7978667974dcbab4dc4dc8664dc797bab7972dc1c71c700069c29c0001c71c72dc69c2dc2dc087087a7ac33487a7a0870872dcc332dc00086678f2dcc7678f2dc8662dc000c76c662dcba70dc000797797000ba7ba72dc7977970e41c71c78079268078071c71c70e4926d180a30870878078238078070870870a38230a3d17000907807866807807000807d17866c17a0f797a07807ba7807807797807a0fba780fd172dcc07807a7a8078072dc807d17a7a917)) (by decide) (by decide) (by decide +kernel) (verified_append group458_0 (verified_append (show verifiedNodes 0xffffffffcccccccc target 5 [nodeState459] from ⟨nodeBound459, True.intro⟩) (verified_append group458_1 (verified_append (show verifiedNodes 0xffffffffcccccccc target 5 [nodeState460] from ⟨nodeBound460, True.intro⟩) (verified_append group458_2 (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro))))))

def group457_1States : List Position := (readCodes 1 0x540).map (stepNumber 0xffffffffcccccccc nodeState457)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group457_1 : verifiedNodes 0xffffffffcccccccc target 6 group457_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 5 [2117, 1088]] (by decide +kernel)

def nodeState461 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0xf0f0f0f0c0ccccc, 0x33333333c0c0c0c0, 0x5555555544444444], 1085102592520670412, 52428, 1085102592520621068, 1)

def group461_0States : List Position := (readCodes 3 0x41331031).map (stepNumber 0xffffffffcccccccc nodeState461)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group461_0 : verifiedNodes 0xffffffffcccccccc target 5 group461_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 6 [133, 1120, 2183, 1152], .cut 6 [133, 1120, 2183, 1152], .cut 6 [133, 2150, 1120]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound461 : excluded 0xffffffffcccccccc target 6 nodeState461 :=
  joinSelected (ps := (group461_0States ++ [])) (codes := (readCodes 81 0x1c769c1c769c1c77a01c77a082392782392769c1c769c1c78239270870878661c73c71c71cf4dc7977974dc7974dc4dc7977974dc4dc7971c729c1c72dc2dc8338232dc78f78f2dc0000002dc2dc0000dc797ba77971c7d171c7d180a3d17d170a39079070a3d17d170a3807807797d177972a3d170a3917917)) (by decide) (by decide) (by decide +kernel) (verified_append group461_0 (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro))

def group457_2States : List Position := (readCodes 24 0x751551741541721a21921521b60a60960860b50750350a50950550150850b40740340a40).map (stepNumber 0xffffffffcccccccc nodeState457)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group457_2 : verifiedNodes 0xffffffffcccccccc target 6 group457_2States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 6 [133, 2150, 1120], .cut 6 [2117, 1088], .cut 6 [133, 2150, 1120], .cut 6 [2117, 1088], .cut 6 [133, 2150, 1120], .cut 6 [2117, 1088], .cut 6 [133, 2150, 1120], .cut 6 [2117, 1088], .cut 6 [2117, 1088], .cut 13 [], .cut 13 [133], .cut 13 [69, 1088], .cut 33 [2117, 1088], .cut 15 [2117, 1088], .cut 15 [2117, 1088], .cut 33 [2117, 1088], .cut 7 [3236, 2150, 1120], .cut 7 [3236, 2150, 1120], .cut 0 [2117, 1088], .cut 2 [2117, 1088], .cut 65 [133, 1091], .cut 12 [133, 1094], .cut 1 [133, 1094], .cut 1 [133]] (by decide +kernel)

end Rowsffffffffcccccccch11

end SixInput128114
