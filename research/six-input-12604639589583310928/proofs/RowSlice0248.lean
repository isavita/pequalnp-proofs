import RowSlice0247

namespace SixInput128114
open SynthesisBounds TableRestriction

namespace Rowsffffffffcccccccch11
def group75_0States : List Position := (readCodes 25 0x860b50750350a50950550150850940540b30a30930830b20720320a20920520120820b10710).map (stepNumber 0xffffffffcccccccc nodeState75)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group75_0 : verifiedNodes 0xffffffffcccccccc target 6 group75_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 12 [133, 1088], .cut 1 [69, 166, 1120], .cut 6 [133, 1088], .cut 13 [133, 1088], .cut 0 [2117, 1094], .cut 13 [133, 1088], .cut 13 [133, 1088], .cut 6 [3205, 166, 1120], .cut 14 [2117, 1093], .cut 6 [3205, 166, 1120], .cut 8 [133, 1088], .cut 68 [133, 1088], .cut 69 [133, 1088], .cut 8 [133, 1088], .cut 65 [133, 1088], .cut 1 [1093, 166, 1120], .cut 6 [133, 1088], .cut 12 [1061], .cut 12 [1061], .cut 13 [133, 1088], .cut 13 [133, 1088], .cut 6 [], .cut 6 [2117], .cut 6 [133, 1088], .cut 62 [133, 1088]] (by decide +kernel)

def group75_1States : List Position := (readCodes 10 0x751a51951551151b41741b60a60960).map (stepNumber 0xffffffffcccccccc nodeState75)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group75_1 : verifiedNodes 0xffffffffcccccccc target 6 group75_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 27 [133, 1088], .cut 27 [133, 1088], .cut 18 [133, 1088], .cut 12 [133, 1088], .cut 12 [133, 1088], .cut 1 [2117, 1094], .cut 1 [2117, 1094], .cut 16 [2084, 133], .cut 0 [2117, 1094], .cut 1 [2117]] (by decide +kernel)

def nodeState76 : Position := ([0xc0c0c0c0, 0xcccccccc, 0xff00ff00cc00cc, 0xffffff00cccccc, 0xf0f0f0f0c0c0c0c, 0x333333330000cccc, 0x5555555544444444], 72057589756382412, 281470681795788, 71777214291247308, 1)

def group76_0States : List Position := (readCodes 2 0x330130).map (stepNumber 0xffffffffcccccccc nodeState76)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group76_0 : verifiedNodes 0xffffffffcccccccc target 5 group76_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 13 [1124, 166, 1120], .cut 70 [3170, 1093]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound76 : excluded 0xffffffffcccccccc target 6 nodeState76 :=
  joinSelected (ps := (group76_0States ++ [])) (codes := (readCodes 45 0x1c769c1c71d769c1c769c1c78231d88231d81c769c1c769c78f78f1d8e2b866fab866bbb1c73c71c71cf1d882b1d83d8ba3ba3866a667972fa4a34a36ab000a7a000a7a)) (by decide) (by decide) (by decide +kernel) (verified_append group76_0 (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro))

def group75_2States : List Position := (readCodes 5 0xb52852b42842a32).map (stepNumber 0xffffffffcccccccc nodeState75)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group75_2 : verifiedNodes 0xffffffffcccccccc target 6 group75_2States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 3 [2117, 166, 1120], .cut 6 [2117, 166, 1120], .cut 6 [2117, 166, 1120], .cut 48 [2117, 166, 1120], .cut 48 [2117, 166, 1120]] (by decide +kernel)

def nodeState77 : Position := ([0xc0c0c0c0, 0xcccccccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x333333330000cccc, 0x5555555544444444, 0x5555ffff4444cccc], 6149102338071383244, 281470681795788, 6148914690950186052, 1)

def group77_0States : List Position := (readCodes 2 0x360160).map (stepNumber 0xffffffffcccccccc nodeState77)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group77_0 : verifiedNodes 0xffffffffcccccccc target 5 group77_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 27 [133, 1088, 3142], .cut 70 [1060, 3107]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound77 : excluded 0xffffffffcccccccc target 6 nodeState77 :=
  joinSelected (ps := (group77_0States ++ [])) (codes := (readCodes 45 0x69c1d878f78fc641c778f1c71d7876866866c668261c7bab1c782378f82378f4dc7977974dc1c73c71c71cf78778782378f7974dc4dc7974f44a34a34e4000a7a000a7a)) (by decide) (by decide) (by decide +kernel) (verified_append group77_0 (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro))

def group75_3States : List Position := (readCodes 1 0xa62).map (stepNumber 0xffffffffcccccccc nodeState75)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group75_3 : verifiedNodes 0xffffffffcccccccc target 6 group75_3States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 15 [2117, 166, 1120]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound75 : excluded 0xffffffffcccccccc target 7 nodeState75 :=
  joinSelected (ps := (group75_0States ++ (group75_1States ++ ([nodeState76] ++ (group75_2States ++ ([nodeState77] ++ (group75_3States ++ []))))))) (codes := (readCodes 201 0x8641c71c782369c69c8231c71c786469c69c86669c69cbab1c71c7bab69c69c8661c71c7bab823823866927866866823823bab9279234dc1c71c77973cf3c77971c71c74dc3cf1cf797823797c7aa2b82bc7a823823797a2b7977978667974dcbab4dc4dc8664dc797bab797a7a1c71c700069c69c0001c71c7a7a69c69c00082378fa7ac3378fa7a823823000c33c23000866866a7ac76faba7a866866000c76c66a7aba7ba7000797797000ba7ba7a7a7977974f41c71c74b39269264b31c71c74f49269264b30000a30008230a30000000004b38238230000000e60001c71c700069c69c0001c71c700069c69c0000000000008238230000000000008238230000000870007977970004dc4dc0007977970004dc4dc000000000000a7aa7a000000000000a7aa7a000000907)) (by decide) (by decide) (by decide +kernel) (verified_append group75_0 (verified_append group75_1 (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState76] from ⟨nodeBound76, True.intro⟩) (verified_append group75_2 (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState77] from ⟨nodeBound77, True.intro⟩) (verified_append group75_3 (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro)))))))

def nodeState78 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f00000000, 0xf0f0f0f0c0c0c0c, 0x333333330000cccc, 0x5555555544444444], 1085102592318504960, 3435973836, 1085102592520621068, 3)

def group78_0States : List Position := (readCodes 6 0xb50750550850930530).map (stepNumber 0xffffffffcccccccc nodeState78)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group78_0 : verifiedNodes 0xffffffffcccccccc target 6 group78_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 1 [1093, 166, 1120], .cut 71 [3236, 1088], .cut 1 [133, 3174, 1121], .cut 1 [3141, 1094], .cut 1 [3141], .cut 1 [3141, 166, 1120]] (by decide +kernel)

def nodeState79 : Position := ([0xcccccccc, 0xff00ff00cc00cc, 0xffffff00cccccc, 0xf0f0f0f00000000, 0xf0f0f0f0c0c0c0c, 0x333333330000cccc, 0x5555555544444444], 72057589756382412, 281470681795788, 71777214291247308, 1)

def group79_0States : List Position := (readCodes 5 0x42332032231131).map (stepNumber 0xffffffffcccccccc nodeState79)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group79_0 : verifiedNodes 0xffffffffcccccccc target 5 group79_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 9 [2179, 166, 1120], .cut 8 [1124, 166, 1120], .cut 53 [133, 1088], .cut 53 [3141, 166, 1120], .cut 6 [67, 3174, 199, 1152]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound79 : excluded 0xffffffffcccccccc target 6 nodeState79 :=
  joinSelected (ps := (group79_0States ++ [])) (codes := (readCodes 58 0x1c769c1c71d74980870870c7097087087487e3a1c7e3a1c78231d88231d88661c769c1c769c78f78f1d8e2b087a7a087000000a7aa7a0001c73c71c71cf1d882b1d83d808708f087287ba7000000ba7797f0f907907a7a)) (by decide) (by decide) (by decide +kernel) (verified_append group79_0 (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro))

def group78_1States : List Position := (readCodes 13 0xb51851b41841b31731331631531831431031a21).map (stepNumber 0xffffffffcccccccc nodeState78)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group78_1 : verifiedNodes 0xffffffffcccccccc target 6 group78_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 3 [3141, 166, 1120], .cut 6 [133, 1088], .cut 6 [133, 1088], .cut 6 [3141, 166, 1120], .cut 7 [3236, 1088], .cut 6 [133, 1088], .cut 6 [3141, 166, 1120], .cut 6 [3141, 166, 1120], .cut 6 [3141, 166, 1120], .cut 6 [3141, 166, 1120], .cut 6 [3141, 166, 1120], .cut 48 [133, 1088, 3207], .cut 48 [3141, 166, 1120]] (by decide +kernel)

def nodeState80 : Position := ([0xcccccccc, 0xff00ff00cc00cc, 0xf0f0f0f00000000, 0xf0f0f0f0c0c0c0c, 0x333333330000cccc, 0x5555555544444444, 0x5555ffff4444cccc], 6149102338071383244, 281470681795788, 6148914690950186052, 1)

def group80_0States : List Position := (readCodes 4 0x262062352152).map (stepNumber 0xffffffffcccccccc nodeState80)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group80_0 : verifiedNodes 0xffffffffcccccccc target 5 group80_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 36 [133, 1088, 2242], .cut 26 [133, 1088, 1094], .cut 36 [3141, 166, 1120], .cut 36 [133, 1088]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound80 : excluded 0xffffffffcccccccc target 6 nodeState80 :=
  joinSelected (ps := (group80_0States ++ [])) (codes := (readCodes 58 0x69c1d878f78fc641c778f1c71d74d80870874d84d80870870c7097087087487a7a000a7a0000001c70001c782378f82378f8664dc7977974dc1c73c71c71cf78778782378f08708f087287797c7ac7a7971f6907907a7a)) (by decide) (by decide) (by decide +kernel) (verified_append group80_0 (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro))

def group78_2States : List Position := (readCodes 15 0xb63a63963863b53a53953853b43743732632532432a61).map (stepNumber 0xffffffffcccccccc nodeState78)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group78_2 : verifiedNodes 0xffffffffcccccccc target 6 group78_2States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 15 [3141, 166, 1120], .cut 8 [133, 1088], .cut 9 [133, 1088], .cut 8 [133, 1088], .cut 9 [133, 1088], .cut 12 [133, 1088], .cut 1 [69, 166, 1120], .cut 1 [65, 166, 1120], .cut 29 [2177], .cut 25 [3141, 166, 1120], .cut 24 [133, 1088], .cut 26 [133, 1088], .cut 36 [133, 1088], .cut 36 [133, 1088], .cut 26 [133, 1088]] (by decide +kernel)

end Rowsffffffffcccccccch11

end SixInput128114
