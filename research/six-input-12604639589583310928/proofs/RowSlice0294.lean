import RowSlice0293

namespace SixInput128114
open SynthesisBounds TableRestriction

namespace Rowsffffffffcccccccch11
def group360_2States : List Position := (readCodes 11 0xb64a64964864b54a54654254954854454).map (stepNumber 0xffffffffcccccccc nodeState360)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group360_2 : verifiedNodes 0xffffffffcccccccc target 6 group360_2States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 55 [1061, 3174], .cut 29 [1091, 1122], .cut 8 [1093, 1094], .cut 9 [1061, 1126], .cut 65 [1061, 2179], .cut 9 [1061, 1126], .cut 65 [2146, 1094], .cut 79 [1093, 1094], .cut 27 [1093, 1094], .cut 27 [1093, 1094], .cut 17 [1061, 2177]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound360 : excluded 0xffffffffcccccccc target 7 nodeState360 :=
  joinSelected (ps := (group360_0States ++ (group360_1States ++ ([nodeState361] ++ (group360_2States ++ []))))) (codes := (readCodes 159 0xe41c71c70a3bb00a30a31c71c70e4bb00e30001c71c70003cf3cf0001c71c70003cf3cf0000a30a30000000000000a30a30000000001e61c71c79079269079071c71c71e6926d180000a3b8f9079279079070a3907000927927b0f000b0f907000907907000907b0f000b0f4d869c4980871c708708769c0874d81c70c70000a30a30879270870870a30870009271e400000028f0000000e64dc1c71c70003cf3cf0001c71c74dc3cf3cf0000a30a34dc2ab4dc4dc0a34dc0002ab2a30000007970009079074dcb0fb0f4dc907907000b0fb0f0000870874dc0004dc78f00078f1d80001d81d80001d878f00078f)) (by decide) (by decide) (by decide +kernel) (verified_append group360_0 (verified_append group360_1 (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState361] from ⟨nodeBound361, True.intro⟩) (verified_append group360_2 (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro)))))

def group352_3States : List Position := (readCodes 1 0xe21).map (stepNumber 0xffffffffcccccccc nodeState352)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group352_3 : verifiedNodes 0xffffffffcccccccc target 7 group352_3States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 8 [1093, 1094]] (by decide +kernel)

def nodeState362 : Position := ([0xffff0000cccc, 0xff00ff00cc00cc, 0xf000f000c000c00, 0xf0f0f0f0c0c0c0c, 0xf0f0f0fcccccccc, 0x33333333cccccccc, 0x5555555544444444], 1080880403444665344, 71777214291247308, 1085102592520621068, 3)

def group362_0States : List Position := (readCodes 25 0xb53853b43743b62a62962862b52a52952852b42742342b32732b61861921521720620520420).map (stepNumber 0xffffffffcccccccc nodeState362)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group362_0 : verifiedNodes 0xffffffffcccccccc target 6 group362_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 3 [68, 1126, 1127], .cut 103 [3141, 1094], .cut 3 [2116, 1126, 1127], .cut 6 [3139, 1126, 1127], .cut 1 [1093, 1124, 1127], .cut 38 [1093, 1094], .cut 41 [3139, 1126, 1127], .cut 135 [1122, 1094], .cut 50 [1093, 1094], .cut 1 [67, 1126, 1127], .cut 50 [2117, 1094], .cut 50 [2117, 1094], .cut 65 [1122, 1094], .cut 143 [3170, 1094], .cut 8 [1093, 1094], .cut 9 [1093, 1094], .cut 156 [1091, 1094], .cut 26 [1093, 1094], .cut 104 [1093, 1094], .cut 46 [1093, 1094], .cut 26 [1093, 1094], .cut 1 [2117, 3172, 1127], .cut 65 [1122, 1094], .cut 29 [3139, 1122], .cut 65 [1122, 1094]] (by decide +kernel)

def group362_1States : List Position := (readCodes 2 0xb54854).map (stepNumber 0xffffffffcccccccc nodeState362)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group362_1 : verifiedNodes 0xffffffffcccccccc target 6 group362_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 24 [1061, 3172], .cut 1 [3139, 2146, 1127]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound362 : excluded 0xffffffffcccccccc target 7 nodeState362 :=
  joinSelected (ps := (group362_0States ++ (group362_1States ++ []))) (codes := (readCodes 144 0xe41c71c70a3bb00a30a31c71c70e4bb00e31e61c71c79079269079071c71c71e6926d180000a3b8f9079279079070a39070009279274d869c4980871c708708769c0874d81c70c70000a30a30879270870870a30870009271e40000000e600069c69c0001c71c700069c69c0001c71c70002ab2ab0000a30a30002ab2ab0000a30a300000000000000028f0001c71c77973cf3c77971c71c70003cf1cfba70a30a37972ab7977970a3797ba72abb27ba7907907797b0fb07797907907ba7b0f90f0000004dc78f00078f2dc0002dc2dc0002dc78f00078f)) (by decide) (by decide) (by decide +kernel) (verified_append group362_0 (verified_append group362_1 (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro)))

def group352_4States : List Position := (readCodes 9 0xc51f41e41d41c41f31e31d31c31).map (stepNumber 0xffffffffcccccccc nodeState352)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group352_4 : verifiedNodes 0xffffffffcccccccc target 7 group352_4States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 50 [1093, 1094], .cut 9 [1093, 1094], .cut 8 [1093, 1094], .cut 65 [1061], .cut 81 [1093, 1094], .cut 9 [1093, 1094], .cut 8 [1093, 1094], .cut 143 [1061], .cut 41 [1093, 1094]] (by decide +kernel)

def nodeState363 : Position := ([0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0xf0f0f0fcccccccc, 0x33333333cccccccc, 0x5555555544444444, 0x55ff55ff44cc44cc], 6196766167144350924, 71777214291247308, 6148914690950186052, 1)

def group363_0States : List Position := (readCodes 25 0x463b43843b62762362662562862462062752552b42842b32732b61761b51651760660560460).map (stepNumber 0xffffffffcccccccc nodeState363)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group363_0 : verifiedNodes 0xffffffffcccccccc target 6 group363_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 3 [4, 1126, 1127], .cut 45 [1093, 1094], .cut 3 [2052, 1126, 1127], .cut 108 [1093, 1094], .cut 56 [1093, 1094], .cut 106 [1093, 1094], .cut 1 [1093, 1094, 3141], .cut 106 [1093, 1094], .cut 1 [2117, 1094, 1093], .cut 65 [1061, 1060], .cut 29 [1089, 1060], .cut 65 [1061, 1060], .cut 27 [1093, 1094, 3141], .cut 17 [1061, 1153], .cut 17 [3170, 1094], .cut 17 [3170, 1094], .cut 106 [1093, 1094], .cut 27 [1093, 1094], .cut 46 [1093, 1094], .cut 27 [1093, 1094], .cut 27 [1093, 1094], .cut 106 [1093, 1094], .cut 24 [1061, 1060], .cut 1 [2113, 1094, 1093], .cut 65 [1027, 1094]] (by decide +kernel)

def group363_1States : List Position := (readCodes 11 0xb65765764664564464654454763663563).map (stepNumber 0xffffffffcccccccc nodeState363)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group363_1 : verifiedNodes 0xffffffffcccccccc target 6 group363_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 36 [1093, 1094], .cut 65 [1027, 1094], .cut 36 [1093, 1094], .cut 28 [1061, 1153], .cut 155 [1061, 2177], .cut 29 [1089, 1060], .cut 36 [1093, 1094], .cut 155 [2144, 1094], .cut 36 [1093, 1094], .cut 1 [2051, 1126, 1127], .cut 56 [1093, 1094]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound363 : excluded 0xffffffffcccccccc target 7 nodeState363 :=
  joinSelected (ps := (group363_0States ++ (group363_1States ++ []))) (codes := (readCodes 123 0x3cf2ec0002ec0a30000a30a30000a32ec0002ec0e41c71c70a30000a30a31c71c70e40000e33ee0003ee9070009079070009073ee0003ee1e61c71c79079269079071c71c71e6926d180000a3b8f9079279079070a39070009279270000000000870000870870000870000000004d80004980871c70870870000874d81c70c70000a30a30879270870870a30870009271e40000000e60000004dc0001c71c77970007972dc0002dc78f00078f78f00078f2dc0002dc)) (by decide) (by decide) (by decide +kernel) (verified_append group363_0 (verified_append group363_1 (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro)))

def group352_5States : List Position := (readCodes 25 0xf53e53d53c53f43b43e43d43c43843f52e52d52c52f42b42e42d42c42842f32b32732f51e51).map (stepNumber 0xffffffffcccccccc nodeState352)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group352_5 : verifiedNodes 0xffffffffcccccccc target 7 group352_5States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 56 [1093, 1094], .cut 135 [1061], .cut 1 [2117, 1094], .cut 65 [1061], .cut 65 [1061], .cut 29 [1089], .cut 29 [1089], .cut 24 [1093, 1094], .cut 71 [1061], .cut 65 [1061], .cut 65 [1061], .cut 26 [1093, 1094], .cut 27 [1093, 1094], .cut 17 [1061], .cut 17 [1061], .cut 24 [1061], .cut 24 [1061, 1126], .cut 24 [1093, 1094], .cut 71 [1061], .cut 1 [2113, 1094], .cut 24 [1093, 1094], .cut 65 [1061], .cut 36 [1093, 1094], .cut 65 [1061], .cut 65 [1061]] (by decide +kernel)

def group352_6States : List Position := (readCodes 4 0xf54e54d54c54).map (stepNumber 0xffffffffcccccccc nodeState352)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group352_6 : verifiedNodes 0xffffffffcccccccc target 7 group352_6States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 28 [1061], .cut 36 [1093, 1094], .cut 155 [1061], .cut 155 [1061]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound352 : excluded 0xffffffffcccccccc target 8 nodeState352 :=
  joinSelected (ps := (group352_0States ++ ([nodeState353] ++ (group352_1States ++ ([nodeState357] ++ (group352_2States ++ ([nodeState360] ++ (group352_3States ++ ([nodeState362] ++ (group352_4States ++ ([nodeState363] ++ (group352_5States ++ (group352_6States ++ []))))))))))))) (codes := (readCodes 228 0xe41c71c70000a3bb00a30000a31c71c70000e4bb00e30001e61c71c70009079269070009071c71c70001e6926d180000000a3b8f0009079279070009070a39070000009279270004d869c4980000871c708700008769c0870004d81c70c70000000a30a30000879270870000870a30870000009271e40000000000e60004dc1c71c70007973cf3c70007971c71c70004dc3cf1cf000ba70a30a30007972ab7970007970a3797000ba72ab2a3000ba7907907000797b0fb07000797907907000ba7b0f90f0007970870870004dc28f08f0004dc08708700079728f2870001d81c71c700078f69c78f00078f1c71c70001d869c1d70000000a30a300078f4b378f00078f0a378f0000004b34a300000090790700078fd17d0700078f907907000000d1791700078f0870870002dc4970970002dc08708700078f49748700078fba77870001d87977870001d8ba71d800078f79778f)) (by decide) (by decide) (by decide +kernel) (verified_append group352_0 (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState353] from ⟨nodeBound353, True.intro⟩) (verified_append group352_1 (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState357] from ⟨nodeBound357, True.intro⟩) (verified_append group352_2 (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState360] from ⟨nodeBound360, True.intro⟩) (verified_append group352_3 (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState362] from ⟨nodeBound362, True.intro⟩) (verified_append group352_4 (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState363] from ⟨nodeBound363, True.intro⟩) (verified_append group352_5 (verified_append group352_6 (show verifiedNodes 0xffffffffcccccccc target 7 [] from True.intro)))))))))))))

end Rowsffffffffcccccccch11

end SixInput128114
