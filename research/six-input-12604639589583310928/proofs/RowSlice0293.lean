import RowSlice0292

namespace SixInput128114
open SynthesisBounds TableRestriction

namespace Rowsffffffffcccccccch11
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound353 : excluded 0xffffffffcccccccc target 7 nodeState353 :=
  joinSelected (ps := (group353_0States ++ ([nodeState354] ++ (group353_1States ++ ([nodeState355] ++ (group353_2States ++ ([nodeState356] ++ (group353_3States ++ [])))))))) (codes := (readCodes 219 0xe41c71c70a3bb00a30a31c71c70e4bb00e31e61c71c79079269079071c71c71e6926d180000a3b8f9079279079070a39070009279274d869c4980871c708708769c0874d81c70c70000a30a30879270870870a30870009271e40000000e60001c71c700069c69c0001c71c700069c69c0000a30a30006bb6bb0000a30a30006bb6bb0009079070000000000009079070000000000000870870000000000000870870000000000001c71c7ba73cf3c7ba71c71c70003cf1cfba70a30a30002ab0ab0000a30a3ba72ab2a3ba7907907000b0fb07000907907ba7b0f90fba708708700028f08f000087087ba728f2870000007971d81c71c700069c69c0001c71c71d869c1d70000a30a31d84b31d81d80a31d80004b34a30009079071d8d17d071d8907907000d179171d80870870004970970000870871d849748700000078f000ba7ba71d80001d8)) (by decide) (by decide) (by decide +kernel) (verified_append group353_0 (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState354] from ⟨nodeBound354, True.intro⟩) (verified_append group353_1 (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState355] from ⟨nodeBound355, True.intro⟩) (verified_append group353_2 (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState356] from ⟨nodeBound356, True.intro⟩) (verified_append group353_3 (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro))))))))

def group352_1States : List Position := (readCodes 19 0xc50f40b40e40d40c40840f30b30e30d30c30830f20e20d20c20f10e10).map (stepNumber 0xffffffffcccccccc nodeState352)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group352_1 : verifiedNodes 0xffffffffcccccccc target 7 group352_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 3 [1093, 1094], .cut 3 [1093, 1094], .cut 6 [1093, 1094], .cut 13 [3141, 1094], .cut 6 [1093, 1094], .cut 6 [1093, 1094], .cut 65 [1061], .cut 65 [1061], .cut 7 [1093, 1094], .cut 2 [1093, 1094], .cut 65 [1061], .cut 65 [1061], .cut 67 [1061], .cut 67 [1061], .cut 7 [1093, 1094], .cut 2 [1093, 1094], .cut 20 [1061], .cut 20 [1061], .cut 33 [1093, 1094]] (by decide +kernel)

def nodeState357 : Position := ([0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0xf0f0f0fcccccccc, 0x33333333cccccccc, 0x5555555544444444, 0x5555ffff4444cccc], 6149102338071383244, 281470681795788, 6148914690950186052, 1)

def group357_0States : List Position := (readCodes 7 0x661561461b60760b50650).map (stepNumber 0xffffffffcccccccc nodeState357)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group357_0 : verifiedNodes 0xffffffffcccccccc target 6 group357_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 15 [1093, 1094], .cut 34 [1093, 1094], .cut 1 [1093, 1094, 3142], .cut 34 [1093, 1094], .cut 3 [3, 1126, 1127], .cut 45 [1093, 1094], .cut 3 [2051, 1126, 1127]] (by decide +kernel)

def nodeState358 : Position := ([0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0xf0f0f0fcccccccc, 0x33333333cccccccc, 0x5500ff004400cc00, 0x5555555544444444], 6125175869829860352, 71777214291247308, 6149102338071383244, 3)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound358 : excluded 0xffffffffcccccccc target 6 nodeState358 :=
  joinSelected (ps := []) (codes := (readCodes 42 0x3cf1c73cf1c71c70a31c70e30a32ab2ab0a31c79071c7d18907b0fb0f907b8f9079079274980870870c708728f28f0870a30870871e40e67971d878f78f1d8)) (by decide) (by decide) (by decide +kernel) (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro)

def group357_1States : List Position := (readCodes 12 0xb43843762662562462752552b42842b32732).map (stepNumber 0xffffffffcccccccc nodeState357)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group357_1 : verifiedNodes 0xffffffffcccccccc target 6 group357_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 1 [2117, 1094, 1094], .cut 65 [1061, 1061], .cut 29 [1089, 1061], .cut 65 [1061, 1061], .cut 27 [1093, 1094, 3142], .cut 17 [1061, 1185], .cut 6 [2, 1126, 1127], .cut 27 [1093, 1094], .cut 6 [2050, 1126, 1127], .cut 27 [1093, 1094], .cut 24 [1061, 1061], .cut 1 [2113, 1094, 1094]] (by decide +kernel)

def nodeState359 : Position := ([0xffff0000cccc, 0xff00ff00cc00cc, 0x5050f0f4444cccc, 0xf0f0f0f0c0c0c0c, 0x33333333cccccccc, 0x5555555544444444], 361711903317478604, 1085102595754478796, 6149102338071383244, 0)

def group359_0States : List Position := (readCodes 6 0xb42842a32932b20820).map (stepNumber 0xffffffffcccccccc nodeState359)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group359_0 : verifiedNodes 0xffffffffcccccccc target 5 group359_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 34 [1093, 160, 1127], .cut 34 [1093, 160, 1127], .cut 27 [1093, 1094], .cut 27 [2117, 1094], .cut 74 [1028, 1094], .cut 118 [2176, 1094]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound359 : excluded 0xffffffffcccccccc target 6 nodeState359 :=
  joinSelected (ps := (group359_0States ++ [])) (codes := (readCodes 72 0xe41c71c70a3bb00a30a31c71c70e4bb0fa01e61c71c7907d189079071c71c71e6d18d180000a3b8f9079279079070a39070009279279070870870004d84d80000870879074d89074dc907907797b0fb077979079074dcb0f90f00090790778fd17d0778f907907000d17917)) (by decide) (by decide) (by decide +kernel) (verified_append group359_0 (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro))

def group357_2States : List Position := (readCodes 13 0xb65765764664564464b63763363663563863463).map (stepNumber 0xffffffffcccccccc nodeState357)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group357_2 : verifiedNodes 0xffffffffcccccccc target 6 group357_2States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 65 [1028, 1094], .cut 45 [1093, 1094], .cut 36 [1093, 1094], .cut 65 [1028, 1094], .cut 36 [1061, 1126], .cut 36 [1093, 1094], .cut 65 [1061, 1061], .cut 29 [1089, 1061], .cut 36 [1093, 1094], .cut 155 [2176, 1094], .cut 36 [1093, 1094], .cut 1 [2052, 1126, 1127], .cut 15 [1093, 1094]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound357 : excluded 0xffffffffcccccccc target 7 nodeState357 :=
  joinSelected (ps := (group357_0States ++ ([nodeState358] ++ (group357_1States ++ ([nodeState359] ++ (group357_2States ++ [])))))) (codes := (readCodes 171 0x69c4f40004f40a30000a30a30000a34f40004f40e41c71c70a3bb00a30a31c71c70e4bb00e30000000009070009079070009070000000001e61c71c79079269079071c71c71e69261e60000a3b8f9079279079070a39070009279274d80004d80870000870870000874d80004d84d80004d80871c70870870000874d81c70c70000a30a30879270870870a30870009271e40000000e64dc0004dc7970007977970007974dc0004dc4dc1c71c77973cf3c77971c71c74dc3cf1cfba70a30a37972ab7977970a3797ba72ab2a3ba7907907797b0fb07797907907ba7b0f90f7970870874dc28f08f4dc08708779728f2870000001d80001c71c778f00078f)) (by decide) (by decide) (by decide +kernel) (verified_append group357_0 (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState358] from ⟨nodeBound358, True.intro⟩) (verified_append group357_1 (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState359] from ⟨nodeBound359, True.intro⟩) (verified_append group357_2 (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro))))))

def group352_2States : List Position := (readCodes 3 0xc21f50e50).map (stepNumber 0xffffffffcccccccc nodeState352)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group352_2 : verifiedNodes 0xffffffffcccccccc target 7 group352_2States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 15 [1093, 1094], .cut 34 [1093, 1094], .cut 50 [1093, 1094]] (by decide +kernel)

def nodeState360 : Position := ([0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0xf0f0f0fcccccccc, 0xfff0fff0ccc0ccc, 0x33333333cccccccc, 0x5555555544444444], 1152657617735912652, 71777214291247308, 1085102592520621068, 1)

def group360_0States : List Position := (readCodes 25 0x853743643543443b52852b42742b32732a61961b51851b41741b31831b21621740640540440).map (stepNumber 0xffffffffcccccccc nodeState360)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group360_0 : verifiedNodes 0xffffffffcccccccc target 6 group360_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 3 [68, 1126, 1127], .cut 13 [3141, 1094], .cut 3 [2116, 1126, 1127], .cut 13 [3141, 1094], .cut 8 [1093, 1094], .cut 38 [1093, 1094], .cut 8 [1093, 1094], .cut 65 [2146, 1094], .cut 1 [3139, 1126, 1127], .cut 38 [1093, 1094], .cut 8 [1093, 1094], .cut 143 [98, 1094], .cut 77 [1093, 1094], .cut 56 [1093, 1124, 1127], .cut 1 [2117, 1124, 1127], .cut 65 [2146, 1094], .cut 1 [2115, 1126, 1127], .cut 8 [1093, 1094], .cut 29 [1089, 1124], .cut 65 [2146, 1094], .cut 8 [1093, 1094], .cut 8 [1093, 1094], .cut 65 [2146, 1094], .cut 8 [1093, 1094], .cut 24 [1061, 1124]] (by decide +kernel)

def group360_1States : List Position := (readCodes 1 0xb53).map (stepNumber 0xffffffffcccccccc nodeState360)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group360_1 : verifiedNodes 0xffffffffcccccccc target 6 group360_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 1 [1091, 2146, 1127]] (by decide +kernel)

def nodeState361 : Position := ([0xffff0000cccc, 0xff00ff00cc00cc, 0x33303330ccc0ccc, 0xf0f0f0f0c0c0c0c, 0xf0f0f0fcccccccc, 0x5555555544444444], 230531523718941900, 1152657617735912652, 3689348817318890700, 0)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound361 : excluded 0xffffffffcccccccc target 6 nodeState361 :=
  joinSelected (ps := []) (codes := (readCodes 60 0xe41c71c70a33cf3cf0a31c71c70e43cf3cf9279079070a3b0fb0f0a3907907927b0fb0f9270870870a33ec28f0a30870879273ec1e4b270a37974dc2ab7974dc0a34dcb272ab2a378f0a378f1d84b31d81d80a31d878f4b378f)) (by decide) (by decide) (by decide +kernel) (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro)

end Rowsffffffffcccccccch11

end SixInput128114
