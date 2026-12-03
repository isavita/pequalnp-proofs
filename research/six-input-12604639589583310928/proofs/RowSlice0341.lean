import RowSlice0340

namespace SixInput128114
open SynthesisBounds TableRestriction

namespace Rowsffffffffcccccccch11
def group632_0States : List Position := (readCodes 5 0x143330230130030).map (stepNumber 0xffffffffcccccccc nodeState632)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group632_0 : verifiedNodes 0xffffffffcccccccc target 6 group632_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 27 [], .cut 46 [2117], .cut 27 [2117], .cut 27 [1124, 32], .cut 15 [2117]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound632 : excluded 0xffffffffcccccccc target 7 nodeState632 :=
  joinSelected (ps := (group632_0States ++ [])) (codes := (readCodes 37 0x86469c82369c69c7a069c7a08238668239231c7864823864823866bab866bab4dc79700079778f1d81d878f0a30e40e40a3000000000000)) (by decide) (by decide) (by decide +kernel) (verified_append group632_0 (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro))

def group623_3States : List Position := (readCodes 1 0xb74).map (stepNumber 0xffffffffcccccccc nodeState623)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group623_3 : verifiedNodes 0xffffffffcccccccc target 7 group623_3States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 34 [2117]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound623 : excluded 0xffffffffcccccccc target 8 nodeState623 :=
  joinSelected (ps := (group623_0States ++ ([nodeState624] ++ ([nodeState627] ++ (group623_1States ++ ([nodeState630] ++ (group623_2States ++ ([nodeState632] ++ (group623_3States ++ []))))))))) (codes := (readCodes 180 0x8649268248231c71c78239268238641c71c786669c69cbab1c71c7bab69c69c8661c71c7bab823823866927866866823823bab9279230001c71c700069c69c0001c71c700069c69c000823823000e3be3b000823823000e3be3b000866866000fbbfbb000866866000fbbfbb0001c71c7ba73cf3c7ba71c71c70003cf1cfba7823823000a2b82b000823823ba7a2ba23ba7866ba3000babba3000866866ba7baba660000007971d81c71c700069c69c0001c71c71d869c1d71d88231d8000c338330008238231d8c331d81d88661d8000c768760008668661d8c761d800000078f000ba7ba71d80001d86bb0006bb0a30000a30a30000a36bb0006bb000000000000000000000000000000000000)) (by decide) (by decide) (by decide +kernel) (verified_append group623_0 (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState624] from ⟨nodeBound624, True.intro⟩) (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState627] from ⟨nodeBound627, True.intro⟩) (verified_append group623_1 (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState630] from ⟨nodeBound630, True.intro⟩) (verified_append group623_2 (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState632] from ⟨nodeBound632, True.intro⟩) (verified_append group623_3 (show verifiedNodes 0xffffffffcccccccc target 7 [] from True.intro)))))))))

def group401_10States : List Position := (readCodes 11 0xc62f52e52d52c52f42e42d42c42f32e32).map (stepNumber 0xffffffffcccccccc nodeState401)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group401_10 : verifiedNodes 0xffffffffcccccccc target 8 group401_10States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 3 [2117], .cut 3 [2117], .cut 6 [2117], .cut 13 [69], .cut 6 [2117], .cut 6 [2117], .cut 48 [2117], .cut 48 [2117], .cut 19 [2117], .cut 48 [2117], .cut 33 [2117]] (by decide +kernel)

def nodeState633 : Position := ([0xc0c0c0c0, 0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x3333333300000000, 0x5555555544444444, 0x5555ffff4444cccc], 6149102338071383244, 281470681795788, 6148914690950186052, 1)

def group633_0States : List Position := (readCodes 9 0xa70670270970570170870470070).map (stepNumber 0xffffffffcccccccc nodeState633)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group633_0 : verifiedNodes 0xffffffffcccccccc target 7 group633_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 27 [2117], .cut 27 [2117], .cut 45 [2117], .cut 27 [3076], .cut 46 [2117], .cut 27 [3076], .cut 27 [], .cut 27 [2117], .cut 27 [3076]] (by decide +kernel)

def nodeState634 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x3333333300000000, 0x5555555544444444, 0x5555ffff04040c0c], 6149102336993397772, 3233857728, 6149102338071383244, 3)

def group634_0States : List Position := (readCodes 4 0xb30830610410).map (stepNumber 0xffffffffcccccccc nodeState634)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group634_0 : verifiedNodes 0xffffffffcccccccc target 6 group634_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 70 [3074], .cut 0 [2117, 1061, 3073], .cut 12 [1028, 3078], .cut 12 [1028, 3078]] (by decide +kernel)

def nodeState635 : Position := ([0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x33333333cccccccc, 0x5555555544444444, 0x5555ffff04040c0c], 3689348817318890700, 3435973836, 3689348813882916864, 1)

def group635_0States : List Position := (readCodes 12 0x653453752552742542a50950b30830a20920).map (stepNumber 0xffffffffcccccccc nodeState635)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group635_0 : verifiedNodes 0xffffffffcccccccc target 5 group635_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 13 [1061, 102, 1094, 3073], .cut 6 [1061, 2150, 1094, 3073], .cut 70 [1061, 3107], .cut 177 [1061, 2150], .cut 34 [1061, 2150, 3264], .cut 70 [1061, 3107], .cut 27 [1061, 2150, 3142, 1025], .cut 17 [1061, 3235], .cut 36 [1061, 2150], .cut 36 [1061, 1126], .cut 178 [1, 1094], .cut 46 [2117, 1094]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound635 : excluded 0xffffffffcccccccc target 6 nodeState635 :=
  joinSelected (ps := (group635_0States ++ [])) (codes := (readCodes 180 0x1c79071c79261e6d189269079071c71e61c74f49079070a30000a30a39079074f4000b8f0e41c71c70a3bb00a30a31c71c70e4bb00e34d80000870e69070870e60000e64d89079074d80004d8bab1c71c7bab0004d74d81c71c7bab0a30a34d89274d84d80a34d8bab927923797907907ba7b0f90fba7907907797b0fb074dc1c71c77973cf3c77971c71c74dc3cf1cfba70a30a37972ab7977970a3797ba72ab2a37974d87974dcbab4dc4dc4d84d8797bab79778f907907000d1791700090790778fd17d071d81c71c778f7a078f78f1c71c71d87a01d70000a30a378f4b378f78f0a378f0004b34a378f0e678f0004d84d80000e63dc78f4d878f78fba77871d87977871d8ba71d878f79778f)) (by decide) (by decide) (by decide +kernel) (verified_append group635_0 (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro))

def nodeState636 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x33333333cccccccc, 0x5555555544444444, 0x5555ffff04040c0c], 3689348817318890700, 3435973836, 3689348813882916864, 1)

def group636_0States : List Position := (readCodes 3 0x161360260).map (stepNumber 0xffffffffcccccccc nodeState636)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group636_0 : verifiedNodes 0xffffffffcccccccc target 5 group636_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 12 [1061], .cut 36 [1061], .cut 34 [1061]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound636 : excluded 0xffffffffcccccccc target 6 nodeState636 :=
  joinSelected (ps := (group636_0States ++ [])) (codes := (readCodes 69 0x1c769c9261c7c74823823c741c78231c78630870878664d84d81c74d71c78234d84d8923797ba7ba77971c73c71c71cf823797797a237974dc4d879778f2dc00078f1c778f1c71d782378f78fc2378f4d83dc78f7877871d878f0000009079071c79261c79260a3)) (by decide) (by decide) (by decide +kernel) (verified_append group636_0 (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro))

def group634_1States : List Position := (readCodes 25 0x663563463753553762662562462761a61661961561161461a41941a31931760660560460940).map (stepNumber 0xffffffffcccccccc nodeState634)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group634_1 : verifiedNodes 0xffffffffcccccccc target 6 group634_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 16 [2084, 1060, 3073], .cut 12 [], .cut 36 [], .cut 12 [], .cut 36 [], .cut 13 [69, 1061, 3073], .cut 6 [2117, 1061, 3073], .cut 48 [2117, 1061, 3073], .cut 19 [2117, 1061, 3073], .cut 6 [3205], .cut 34 [], .cut 34 [], .cut 34 [2117, 3232], .cut 6 [133], .cut 70 [3074], .cut 34 [], .cut 41 [100], .cut 147 [2149], .cut 41 [3172], .cut 147 [1125], .cut 27 [2117, 3109, 1025], .cut 17 [3202], .cut 6 [2], .cut 36 [2117], .cut 6 [2050]] (by decide +kernel)

def group634_2States : List Position := (readCodes 9 0x765665565465764664564464763).map (stepNumber 0xffffffffcccccccc nodeState634)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group634_2 : verifiedNodes 0xffffffffcccccccc target 6 group634_2States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 36 [1093], .cut 48 [], .cut 48 [2117, 1061, 3073], .cut 48 [], .cut 16 [2084, 1060, 3073], .cut 26 [3077], .cut 27 [3076], .cut 26 [5], .cut 27 [4]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound634 : excluded 0xffffffffcccccccc target 7 nodeState634 :=
  joinSelected (ps := (group634_0States ++ ([nodeState635] ++ ([nodeState636] ++ (group634_1States ++ (group634_2States ++ [])))))) (codes := (readCodes 243 0x1c70001c792600069c9260009261c70001c7c74000c74823000823823000823c74000c748649268248231c71c78239268238641c71c74d80000878660000878660008664d80004d84d80004d8bab1c71c7bab0004d74d81c71c74d88234d88669278668668238234d89274d8797000797ba7000ba7ba7000ba77970007974dc1c71c77973cf3c77971c71c74dc3cf1cf797823797c7aa2b82bc7a823823797a2b7977974d87974dcbab4dc4dc4d84d8797bab79778f00078f0000002dc00000000078f00078f1d81c71c778f7a078f78f1c71c71d87a01d778f82378f000c3383300082382378fc3378f78f86678f0004d84d80008663dc78f4d878f78fba77871d87977871d8ba71d878f79778f4f40004f40a30000a30a3000b8f4f4000b8f0e41c71c70a39260a30a31c71c70e49260e30000000000004d84d80a38660a30a34d84d80008668662ab7977970a3ba70a30a37977972abba72a34b378f78f0a30000a30a378f78f4b30004a3)) (by decide) (by decide) (by decide +kernel) (verified_append group634_0 (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState635] from ⟨nodeBound635, True.intro⟩) (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState636] from ⟨nodeBound636, True.intro⟩) (verified_append group634_1 (verified_append group634_2 (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro))))))

end Rowsffffffffcccccccch11

end SixInput128114
