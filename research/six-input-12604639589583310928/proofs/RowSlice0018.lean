import RowSlice0017

namespace SixInput128114
open SynthesisBounds TableRestriction

namespace Rowsffffff00cccccc00h10
def group0_1States : List Position := (readCodes 1 0xf30).map (stepNumber 0xffffff00cccccc00 nodeState0)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group0_1 : verifiedNodes 0xffffff00cccccc00 target 8 group0_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 3 []] (by decide +kernel)

def nodeState4 : Position := ([0xcccccc00, 0xff000000cc00, 0xff000000cc0000, 0xf0f0f000c0c0c00, 0x33333300cccccc00, 0x5555550044444400], 3689348598275558400, 3435973632, 3689348594839584768, 1)

def group4_0States : List Position := (readCodes 7 0xf50e50d50c50f40b40740).map (stepNumber 0xffffff00cccccc00 nodeState4)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group4_0 : verifiedNodes 0xffffff00cccccc00 target 7 group4_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 4 [], .cut 4 [], .cut 4 [], .cut 3 [], .cut 6 [], .cut 6 [], .cut 6 []] (by decide +kernel)

def nodeState5 : Position := ([0xcccccc00, 0xff000000cc00, 0xffff0000cccc00, 0xf0f0f000c0c0c00, 0x33333300cccccc00, 0x5555550044444400], 72056494539721728, 280375465135104, 71776119074586624, 1)

def group5_0States : List Position := (readCodes 25 0xd32c32f51e51d51c51f41e41d41c41f31e31a31d31931c31f21b21721f20b20e20d20c20820).map (stepNumber 0xffffff00cccccc00 nodeState5)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group5_0 : verifiedNodes 0xffffff00cccccc00 target 6 group5_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 2 [1059], .cut 2 [1059], .cut 1 [1060], .cut 2 [1059], .cut 2 [1059], .cut 2 [1059], .cut 4 [], .cut 4 [], .cut 4 [], .cut 2 [1059], .cut 2 [1059], .cut 2 [1059], .cut 0 [1060], .cut 2 [1059], .cut 2 [1059], .cut 2 [1059], .cut 1 [1060], .cut 2 [1059], .cut 2 [1059], .cut 2 [1059], .cut 2 [1059], .cut 9 [1091], .cut 2 [1059], .cut 2 [1059], .cut 2 [1059]] (by decide +kernel)

def group5_1States : List Position := (readCodes 17 0xe53d53c53f43e43d43c43f52e52d52c52f42e42d42c42f32e32).map (stepNumber 0xffffff00cccccc00 nodeState5)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group5_1 : verifiedNodes 0xffffff00cccccc00 target 6 group5_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 2 [1059], .cut 2 [1059], .cut 2 [1059], .cut 1 [1060], .cut 2 [1059], .cut 2 [1059], .cut 2 [1059], .cut 2 [1059], .cut 2 [1059], .cut 2 [1059], .cut 3 [1091], .cut 3 [1091], .cut 3 [1091], .cut 3 [1091], .cut 10 [1091], .cut 11 [1060], .cut 12 [1060]] (by decide +kernel)

def nodeState6 : Position := ([0xcccccc00, 0xff000000cc00, 0xffff0000cccc00, 0xf0f0f000c0c0c00, 0x33333300cccccc00, 0x5050500040404000, 0x5555550044444400], 5787213483179261952, 1085102528096111616, 6148914325877965824, 3)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound6 : excluded 0xffffff00cccccc00 target 6 nodeState6 :=
  joinSelected (ps := []) (codes := (readCodes 22 0x3cf69ca2b69ca6ba2bd37d37a2b28f4dc7977974dc3d8bb7bb73d83eeb0fb0f3ee)) (by decide) (by decide) (by decide +kernel) (show verifiedNodes 0xffffff00cccccc00 target 5 [] from True.intro)

def group5_2States : List Position := (readCodes 4 0xf54e54d54c54).map (stepNumber 0xffffff00cccccc00 nodeState5)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group5_2 : verifiedNodes 0xffffff00cccccc00 target 6 group5_2States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 3 [1091], .cut 6 [1091], .cut 6 [1091], .cut 6 [1091]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound5 : excluded 0xffffff00cccccc00 target 7 nodeState5 :=
  joinSelected (ps := (group5_0States ++ (group5_1States ++ ([nodeState6] ++ (group5_2States ++ []))))) (codes := (readCodes 164 0xa6c3cf3cf000a2bbb0a2b000a2b3cf3cf000a6cbb0a6b0004d869c49800028f3cf28f00028f69c28f0004d83cf2cf000baba2ba2b00028fd3728f00028fa2b28f000babd37b2b0004dc3cf3cf00079769c7970007973cf3cf0004dc69c798000fb7a2ba2b000797e3b797000797a2b797000fb7e3be3300079728f28f0004dcfbb4dc0004dc28f28f000797fbb6970003d83cf3cf000bb769c69c000bb73cf3cf0003d869c3d7000bb7a2ba2b0003d8c333d80003d8a2b3d8000bb7c33c2b0003d828f28f00000049729700000028f28f0003d849748f00000000078f000000797797000b0ffb7b0f000b0f797b0f000000fb7c5c)) (by decide) (by decide) (by decide +kernel) (verified_append group5_0 (verified_append group5_1 (verified_append (show verifiedNodes 0xffffff00cccccc00 target 6 [nodeState6] from ⟨nodeBound6, True.intro⟩) (verified_append group5_2 (show verifiedNodes 0xffffff00cccccc00 target 6 [] from True.intro)))))

def group4_1States : List Position := (readCodes 25 0xc52f42e42d42c42f32e32d32c32f51e51d51c51f41b41e41d41c41841f31e31d31c31d21921).map (stepNumber 0xffffff00cccccc00 nodeState4)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group4_1 : verifiedNodes 0xffffff00cccccc00 target 7 group4_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 4 [], .cut 4 [], .cut 8 [], .cut 2 [1059], .cut 0 [1060], .cut 2 [1059], .cut 3 [], .cut 3 [], .cut 1 [1060], .cut 3 [], .cut 3 [], .cut 2 [1059], .cut 0 [1060], .cut 2 [1059], .cut 9 [], .cut 2 [1059], .cut 4 [], .cut 4 [], .cut 4 [], .cut 4 [], .cut 4 [], .cut 4 [], .cut 4 [], .cut 4 [], .cut 4 []] (by decide +kernel)

def group4_2States : List Position := (readCodes 10 0xe53d53c53f43e43d43c43f52e52d52).map (stepNumber 0xffffff00cccccc00 nodeState4)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group4_2 : verifiedNodes 0xffffff00cccccc00 target 7 group4_2States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 4 [], .cut 4 [], .cut 4 [], .cut 3 [], .cut 3 [], .cut 3 [], .cut 3 [], .cut 10 [], .cut 11 [1060], .cut 12 [1060]] (by decide +kernel)

def nodeState7 : Position := ([0xcccccc00, 0xff000000cc00, 0xff000000cc0000, 0xf0f0f000c0c0c00, 0x33333300cccccc00, 0x5050500040404000, 0x5555550044444400], 5787213483179261952, 1085102528096111616, 6148914325877965824, 3)

def group7_0States : List Position := (readCodes 22 0xb65765664464754654554454953553752652552452751651551451750650550450).map (stepNumber 0xffffff00cccccc00 nodeState7)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group7_0 : verifiedNodes 0xffffff00cccccc00 target 6 group7_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 3 [3073], .cut 6 [3108], .cut 3 [3073], .cut 6 [1060], .cut 0 [1060], .cut 2 [1059], .cut 0 [1060], .cut 2 [1059], .cut 4 [], .cut 4 [3073], .cut 4 [], .cut 4 [3073], .cut 4 [1025], .cut 11 [1060], .cut 3 [3073], .cut 6 [3108], .cut 3 [3073], .cut 6 [1060], .cut 3 [3073], .cut 6 [1056], .cut 10 [], .cut 4 [1]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound7 : excluded 0xffffff00cccccc00 target 7 nodeState7 :=
  joinSelected (ps := (group7_0States ++ [])) (codes := (readCodes 66 0x3cfa6c69c69ca2b000a2ba2b69c69ca6c000a6ba2b000a2bd37000d37d37000d37a2b000a2b00000028f4dc0004dc7970007977970007974dc0004dc2dc0002dc78f00078f78f00078f2dc0002dc3ee0003eeb0f000b0fb0f000b0f3ee0003ee)) (by decide) (by decide) (by decide +kernel) (verified_append group7_0 (show verifiedNodes 0xffffff00cccccc00 target 6 [] from True.intro))

def group4_3States : List Position := (readCodes 4 0xf54e54d54c54).map (stepNumber 0xffffff00cccccc00 nodeState4)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group4_3 : verifiedNodes 0xffffff00cccccc00 target 7 group4_3States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 3 [], .cut 6 [], .cut 6 [], .cut 6 []] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound4 : excluded 0xffffff00cccccc00 target 8 nodeState4 :=
  joinSelected (ps := (group4_0States ++ ([nodeState5] ++ (group4_1States ++ (group4_2States ++ ([nodeState7] ++ (group4_3States ++ []))))))) (codes := (readCodes 168 0xa6c3cf3cf000a2bbb0a2b000a2b3cf3cf000a6cbb0a6b0004d869c49800028f3cf28f00028f69c28f0004d83cf2cf000baba2ba2b00028fd3728f00028fa2b28f000babd37b2b0004dcd3649c0007973cf3cf000797d367970004dc3cf3cf000fb7c33c33000797a2b797000797c33797000fb7a2ba2b0007974974970004dc28f28f0004dc49749700079728f28f0002dc3cf3cf00078f69c78f00078f3cf3cf0002dc69c2dc000000a2ba2b00078fc3378f00078fa2b78f000000c33e2b00078f28f28f0002dc4974970002dc28f28f00078f49768f0000000003d80003ee3cf3cf000b0fb2eb0f000b0f3cf3cf0003eeb2ed18000000000b8f)) (by decide) (by decide) (by decide +kernel) (verified_append group4_0 (verified_append (show verifiedNodes 0xffffff00cccccc00 target 7 [nodeState5] from ⟨nodeBound5, True.intro⟩) (verified_append group4_1 (verified_append group4_2 (verified_append (show verifiedNodes 0xffffff00cccccc00 target 7 [nodeState7] from ⟨nodeBound7, True.intro⟩) (verified_append group4_3 (show verifiedNodes 0xffffff00cccccc00 target 7 [] from True.intro)))))))

def group0_2States : List Position := (readCodes 6 0xf50e50d50c50d40940).map (stepNumber 0xffffff00cccccc00 nodeState0)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group0_2 : verifiedNodes 0xffffff00cccccc00 target 8 group0_2States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 4 [], .cut 4 [], .cut 16 [], .cut 6 [], .cut 6 [], .cut 6 []] (by decide +kernel)

def nodeState8 : Position := ([0xcccccc00, 0xff000000cc00, 0xffff0000cccc00, 0xf0f0f000c0c0c00, 0x3333330000000000, 0x5555550044444400], 72056494539721728, 280375465135104, 71776119074586624, 1)

def group8_0States : List Position := (readCodes 25 0xd32c32f51e51d51c51f41e41a41d41941c41f31e31a31d31931c31f21b21721f20e20d20c20).map (stepNumber 0xffffff00cccccc00 nodeState8)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group8_0 : verifiedNodes 0xffffff00cccccc00 target 7 group8_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 2 [], .cut 1 [], .cut 2 [], .cut 2 [], .cut 4 [], .cut 4 [], .cut 4 [], .cut 2 [], .cut 2 [], .cut 2 [], .cut 0 [], .cut 2 [], .cut 2 [], .cut 4 [], .cut 4 [], .cut 4 [], .cut 4 [], .cut 4 [], .cut 4 [], .cut 2 [], .cut 2 [], .cut 9 [1091], .cut 2 [], .cut 2 [], .cut 2 []] (by decide +kernel)

end Rowsffffff00cccccc00h10

end SixInput128114
