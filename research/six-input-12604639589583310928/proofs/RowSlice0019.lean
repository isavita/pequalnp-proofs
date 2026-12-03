import RowSlice0018

namespace SixInput128114
open SynthesisBounds TableRestriction

namespace Rowsffffff00cccccc00h10
def group8_1States : List Position := (readCodes 17 0xe53d53c53f43e43d43c43f52e52d52c52f42e42d42c42f32e32).map (stepNumber 0xffffff00cccccc00 nodeState8)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group8_1 : verifiedNodes 0xffffff00cccccc00 target 7 group8_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 2 [], .cut 2 [], .cut 4 [], .cut 4 [], .cut 4 [], .cut 4 [], .cut 2 [], .cut 2 [], .cut 2 [], .cut 2 [], .cut 4 [], .cut 4 [], .cut 4 [], .cut 4 [], .cut 10 [1091], .cut 11 [], .cut 12 []] (by decide +kernel)

def nodeState9 : Position := ([0xcccccc00, 0xff000000cc00, 0xffff0000cccc00, 0xf0f0f000c0c0c00, 0x3333330000000000, 0x5050500040404000, 0x5555550044444400], 5787213483179261952, 1085102528096111616, 6148914325877965824, 3)

def group9_0States : List Position := (readCodes 20 0xb65765754654554454953553752652552452751651551451750650550450).map (stepNumber 0xffffff00cccccc00 nodeState9)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group9_0 : verifiedNodes 0xffffff00cccccc00 target 6 group9_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 16 [1124], .cut 6 [1091, 3141], .cut 16 [1124], .cut 6 [1091, 1093], .cut 2 [3074], .cut 2 [], .cut 2 [3074], .cut 2 [], .cut 2 [3074], .cut 2 [], .cut 2 [3074], .cut 2 [], .cut 4 [1025], .cut 11 [], .cut 4 [], .cut 4 [3073], .cut 4 [], .cut 4 [3073], .cut 10 [1091], .cut 4 [1]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound9 : excluded 0xffffff00cccccc00 target 7 nodeState9 :=
  joinSelected (ps := (group9_0States ++ [])) (codes := (readCodes 66 0x3cfa6ce3aa2ca2b69c69ca2be3aa2ba6c69c69ca2b000a2bd37000d37d37000d37a2b000a2b00000028f4dc0004dc7970007977970007974dc0004dc3d80003d8bb7000bb7bb7000bb73d80003d82ab0002abb8f000b8fb8f000b8f2ab0002ab)) (by decide) (by decide) (by decide +kernel) (verified_append group9_0 (show verifiedNodes 0xffffff00cccccc00 target 6 [] from True.intro))

def group8_2States : List Position := (readCodes 4 0xf54e54d54c54).map (stepNumber 0xffffff00cccccc00 nodeState8)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group8_2 : verifiedNodes 0xffffff00cccccc00 target 7 group8_2States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 4 [], .cut 4 [], .cut 4 [], .cut 4 []] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound8 : excluded 0xffffff00cccccc00 target 8 nodeState8 :=
  joinSelected (ps := (group8_0States ++ (group8_1States ++ ([nodeState9] ++ (group8_2States ++ []))))) (codes := (readCodes 164 0xa6cb2ea2c000a2b3cf3cf000a2bb2ea2b000a6c3cf3cf0004d869c49800028f3cf28f00028f69c28f0004d83cf2cf00028fa2b28f000a6ed37a6e000a6ea2ba2b00028fd3728f0004dc3cf3cf00079769c7970007973cf3cf0004dc69c798000797a2b797000c7ae3bc7a000c7aa2ba2b000797e3b79700079728f28f0004dcfbb4dc0004dc28f28f000797fbb6970003d83cf3cf000bb769c69c000bb73cf3cf0003d869c3d70003d8a2b3d8000000c33a33000000a2ba2b0003d8c333d80003d828f28f00000049729700000028f28f0003d849748f00000000078f0006bb797797000b8ffb7b8f000b8f797b8f0006bbfb76b3)) (by decide) (by decide) (by decide +kernel) (verified_append group8_0 (verified_append group8_1 (verified_append (show verifiedNodes 0xffffff00cccccc00 target 7 [nodeState9] from ⟨nodeBound9, True.intro⟩) (verified_append group8_2 (show verifiedNodes 0xffffff00cccccc00 target 7 [] from True.intro)))))

def group0_3States : List Position := (readCodes 25 0xe52d52c52f42e42d42c42f32e32d32c32f51e51d51c51f41e41d41c41f31e31d31c31d21921).map (stepNumber 0xffffff00cccccc00 nodeState0)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group0_3 : verifiedNodes 0xffffff00cccccc00 target 8 group0_3States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 4 [], .cut 4 [], .cut 8 [], .cut 2 [], .cut 0 [], .cut 2 [], .cut 4 [], .cut 4 [], .cut 4 [], .cut 4 [], .cut 0 [], .cut 2 [], .cut 9 [], .cut 2 [], .cut 4 [], .cut 4 [], .cut 4 [], .cut 4 [], .cut 4 [], .cut 4 [], .cut 4 [], .cut 4 [], .cut 4 [], .cut 4 [], .cut 4 []] (by decide +kernel)

def group0_4States : List Position := (readCodes 8 0xe53d53c53f43e43d43c43f52).map (stepNumber 0xffffff00cccccc00 nodeState0)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group0_4 : verifiedNodes 0xffffff00cccccc00 target 8 group0_4States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 4 [], .cut 4 [], .cut 4 [], .cut 4 [], .cut 4 [], .cut 10 [], .cut 11 [], .cut 12 []] (by decide +kernel)

def nodeState10 : Position := ([0xcccccc00, 0xff000000cc00, 0xff000000cc0000, 0xf0f0f000c0c0c00, 0x3333330000000000, 0x5050500040404000, 0x5555550044444400], 5787213483179261952, 1085102528096111616, 6148914325877965824, 3)

def group10_0States : List Position := (readCodes 5 0x650d50550c50450).map (stepNumber 0xffffff00cccccc00 nodeState10)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group10_0 : verifiedNodes 0xffffff00cccccc00 target 7 group10_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 16 [], .cut 16 [3074], .cut 6 [3108], .cut 3 [3073], .cut 16 []] (by decide +kernel)

def nodeState11 : Position := ([0x8c8c8c00, 0xcccccc00, 0xff000000cc00, 0xff000000cc0000, 0xf0f0f000c0c0c00, 0x3333330000000000, 0x5050500040404000, 0x5555550044444400], 2358021120, 3435973632, 5787213483179261952, 2)

def nodeState12 : Position := ([0xcccccc00, 0xff000000cc00, 0xff000000cc0000, 0xf0f0f000c0c0c00, 0x333333008c8c8c00, 0x5050500040404000, 0x5555550044444400], 3689348597197605888, 2358021120, 3689348594839584768, 1)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound12 : excluded 0xffffff00cccccc00 target 6 nodeState12 :=
  joinSelected (ps := []) (codes := (readCodes 74 0xb2e69ca2b69ca6ba2bd37d37a2b49869c4d8baba2b4d84d8d3749c7977974dc4dc7977974dc7974dc4dc7977974dc4d879729c78f78f2dc2dc78f78f2dc78f2dc2dc78f78f4d82dc78f3d869cb8fb8fe1c3eeb8fb8f3eeb8f2abb0fb0fb8f2ee4d8b8fb8ff97797b8f78fb8f78fa5c)) (by decide) (by decide) (by decide +kernel) (show verifiedNodes 0xffffff00cccccc00 target 5 [] from True.intro)

def group11_0States : List Position := (readCodes 2 0x361160).map (stepNumber 0xffffff00cccccc00 nodeState11)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group11_0 : verifiedNodes 0xffffff00cccccc00 target 6 group11_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 6 [3108], .cut 3 [3073]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound11 : excluded 0xffffff00cccccc00 target 7 nodeState11 :=
  joinSelected (ps := ([nodeState12] ++ (group11_0States ++ []))) (codes := (readCodes 74 0xb2ea2c69ca2b69ca2bd37d37a2b49869c4d8bab4d8a6ea2b4d849c7977974dc4dc7977974dc797a2bc337977974dc4d879729c78f78f2dc2dc78f78f2dc78fc33a2b78f78f4d82dc78f3d869cb8fb8fe3a00069ce3a69ce3a0000004d8a6e4d8a6e4dc7974dc7972dc78f2dc78f2ab)) (by decide) (by decide) (by decide +kernel) (verified_append (show verifiedNodes 0xffffff00cccccc00 target 6 [nodeState12] from ⟨nodeBound12, True.intro⟩) (verified_append group11_0 (show verifiedNodes 0xffffff00cccccc00 target 6 [] from True.intro)))

def group10_1States : List Position := (readCodes 25 0xd54554c54454d53953553f52752e52652d52552c52452f51751e51651d51551c51451f50750).map (stepNumber 0xffffff00cccccc00 nodeState10)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group10_1 : verifiedNodes 0xffffff00cccccc00 target 7 group10_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 6 [1060], .cut 3 [3073], .cut 0 [], .cut 0 [3074], .cut 2 [], .cut 2 [3074], .cut 0 [], .cut 0 [3074], .cut 2 [], .cut 2 [3074], .cut 4 [], .cut 4 [3073], .cut 4 [3073], .cut 4 [3073], .cut 4 [], .cut 4 [3073], .cut 4 [3073], .cut 4 [3073], .cut 4 [1025], .cut 11 [], .cut 11 [], .cut 4 [], .cut 4 [3073], .cut 4 [3073], .cut 4 [3073]] (by decide +kernel)

def group10_2States : List Position := (readCodes 11 0xf65b65765f64e64d64c64f54754e54654).map (stepNumber 0xffffff00cccccc00 nodeState10)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group10_2 : verifiedNodes 0xffffff00cccccc00 target 7 group10_2States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 4 [], .cut 4 [3073], .cut 4 [3073], .cut 4 [3073], .cut 4 [3073], .cut 4 [3073], .cut 4 [3073], .cut 4 [3073], .cut 10 [], .cut 4 [1], .cut 10 []] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound10 : excluded 0xffffff00cccccc00 target 8 nodeState10 :=
  joinSelected (ps := (group10_0States ++ ([nodeState11] ++ (group10_1States ++ (group10_2States ++ []))))) (codes := (readCodes 88 0x3cf000a6ce3aa2c000a2b69c69c000a2be3aa2b000a6c69c69c000a2b000a2b000d37000d37000d37000d37000a2b000a2b00000000028f0004dc0004dc0007970007970007970007970004dc0004dc0002dc0002dc00078f00078f00078f00078f0002dc0002dc0002ab0002ab000b8f000b8f000b8f000b8f0002ab0002ab)) (by decide) (by decide) (by decide +kernel) (verified_append group10_0 (verified_append (show verifiedNodes 0xffffff00cccccc00 target 7 [nodeState11] from ⟨nodeBound11, True.intro⟩) (verified_append group10_1 (verified_append group10_2 (show verifiedNodes 0xffffff00cccccc00 target 7 [] from True.intro)))))

def group0_5States : List Position := (readCodes 4 0xf54e54d54c54).map (stepNumber 0xffffff00cccccc00 nodeState0)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group0_5 : verifiedNodes 0xffffff00cccccc00 target 8 group0_5States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 4 [], .cut 4 [], .cut 4 [], .cut 4 []] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound0 : excluded 0xffffff00cccccc00 target 9 nodeState0 :=
  joinSelected (ps := (group0_0States ++ ([nodeState1] ++ (group0_1States ++ ([nodeState4] ++ (group0_2States ++ ([nodeState8] ++ (group0_3States ++ (group0_4States ++ ([nodeState10] ++ (group0_5States ++ []))))))))))) (codes := (readCodes 216 0xa6cb2ea2c000a2b3cf3cf000a2bb2ea2b000a6c3cf3cf0004d869c49800028f3cf28f00028f69c28f0004d83cf2cf00028fa2b28f000a6ed37a6e000a6ea2ba2b00028fd3728f0004dcd3649c0007973cf3cf000797d367970004dc3cf3cf000797c33797000c7aa2ba2b000c7ac33c33000797a2b7970007974974970004dc28f28f0004dc49749700079728f28f0002dc3cf3cf00078f69c78f00078f3cf3cf0002dc69c2dc00078fa2b78f000a7ac33c33000a7aa2ba2b00078fc3378f00078f28f28f0002dc4974970002dc28f28f00078f49768f0000000003d80002ec3cf3cf000b8fb2eb8f000b8f3cf3cf0002ecb2efa0000000000b0f000b8f28f28f0002abbab2ab0002ab28f28f000b8fbabb8f000b8f797b8f0004b3fb7f970004b3797797000b8ffb7b8f0004b378f78f000b8fa7ab8f000b8f78f78f0004b3a7a6ab)) (by decide) (by decide) (by decide +kernel) (verified_append group0_0 (verified_append (show verifiedNodes 0xffffff00cccccc00 target 8 [nodeState1] from ⟨nodeBound1, True.intro⟩) (verified_append group0_1 (verified_append (show verifiedNodes 0xffffff00cccccc00 target 8 [nodeState4] from ⟨nodeBound4, True.intro⟩) (verified_append group0_2 (verified_append (show verifiedNodes 0xffffff00cccccc00 target 8 [nodeState8] from ⟨nodeBound8, True.intro⟩) (verified_append group0_3 (verified_append group0_4 (verified_append (show verifiedNodes 0xffffff00cccccc00 target 8 [nodeState10] from ⟨nodeBound10, True.intro⟩) (verified_append group0_5 (show verifiedNodes 0xffffff00cccccc00 target 8 [] from True.intro)))))))))))

end Rowsffffff00cccccc00h10

end SixInput128114
