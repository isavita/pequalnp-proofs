import RowSlice0016

namespace SixInput128114
open SynthesisBounds TableRestriction

namespace Rowsffffff00cccccc00h10

def floors : List (Nat × Nat) := [(0xffff0000cccc0000,7), (0xff00cc00cc00,7), (0xee000000cc00,6), (0xcccccc00,6), (0xcc00cc00cc00cc00,7), (0xcfcfcf00c0c0c000,8), (0x44444400cccccc00,8), (0xffff000000000000,5), (0xccccc000ccccc000,7), (0xcccc4400cccc4400,7), (0xc8c8c800c8c8c800,7), (0x5f005f004c004c00,7), (0xf500f500c400c400,7), (0xc0c0c000,4), (0x7777770044444400,8), (0x4c4c4c004c4c4c00,7), (0xffffff0088888800,8)]
set_option maxRecDepth 65536 in
lemma ready : RootEleven.priceList target floors := ⟨f_ffff0000cccc0000_7,⟨f_ff00cc00cc00_7,⟨f_ee000000cc00_6,⟨f_cccccc00_6,⟨f_cc00cc00cc00cc00_7,⟨f_cfcfcf00c0c0c000_8,⟨f_44444400cccccc00_8,⟨f_ffff000000000000_5,⟨f_ccccc000ccccc000_7,⟨f_cccc4400cccc4400_7,⟨f_c8c8c800c8c8c800_7,⟨f_5f005f004c004c00_7,⟨f_f500f500c400c400_7,⟨f_c0c0c000_4,⟨f_7777770044444400_8,⟨f_4c4c4c004c4c4c00_7,⟨f_ffffff0088888800_8,True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
lemma floorAvailable : ∀ r ∈ floors, LowU true r.1 target r.2 := RootEleven.priceAt target floors ready
abbrev points := RootEleven.points
abbrev readCodes := RootEleven.readCodes
lemma validPoints : ptsMaskOK true true 0xffffff00cccccc00 target 0xaeecac0088c04000 (points 0x51135300440c8c00) = true := by decide +kernel
def nodeState0 : Position := ([0xcccccc00, 0xff000000cc00, 0xff000000cc0000, 0xf0f0f000c0c0c00, 0x3333330000000000, 0x5555550044444400], 0, 0, 0, 0)

def group0_0States : List Position := (readCodes 10 0xd30c30f20e20d20c20f10e10d10c10).map (stepNumber 0xffffff00cccccc00 nodeState0)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group0_0 : verifiedNodes 0xffffff00cccccc00 target 8 group0_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 0 [], .cut 1 [], .cut 2 [], .cut 3 [], .cut 4 [], .cut 4 [], .cut 4 [], .cut 4 [], .cut 5 [], .cut 3 []] (by decide +kernel)

def nodeState1 : Position := ([0xc0c0c000, 0xcccccc00, 0xff000000cc00, 0xff000000cc0000, 0xf0f0f000c0c0c00, 0x3333330000000000, 0x5555550044444400], 3233857536, 3435973632, 1085102528096111616, 2)

def group1_0States : List Position := (readCodes 22 0xd40940540f30b30e30a30d30930c30830f20b20e20a20d20920c20820f10b10710).map (stepNumber 0xffffff00cccccc00 nodeState1)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group1_0 : verifiedNodes 0xffffff00cccccc00 target 7 group1_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 5 [], .cut 4 [35], .cut 5 [], .cut 0 [], .cut 0 [2116], .cut 2 [], .cut 2 [2115], .cut 2 [], .cut 2 [2115], .cut 0 [], .cut 0 [2116], .cut 4 [], .cut 4 [2083], .cut 4 [2083], .cut 4 [2083], .cut 4 [2083], .cut 4 [2083], .cut 4 [], .cut 4 [2083], .cut 3 [], .cut 4 [1059], .cut 3 []] (by decide +kernel)

def nodeState2 : Position := ([0xcccccc00, 0xff000000cc00, 0xff000000cc0000, 0xf0f0f000c0c0c00, 0x33333300c0c0c000, 0x5555550044444400], 3689348598073442304, 3233857536, 3689348594839584768, 1)

def group2_0States : List Position := (readCodes 25 0x521f50e50d50c50f40740e40d40540c40f30730e30d30530c30f20e20d20c20f10e10d10c10).map (stepNumber 0xffffff00cccccc00 nodeState2)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group2_0 : verifiedNodes 0xffffff00cccccc00 target 6 group2_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 3 [], .cut 1 [2116, 1088], .cut 2 [2115, 1088], .cut 3 [], .cut 4 [2083], .cut 4 [2083], .cut 4 [2083], .cut 4 [2083], .cut 5 [1061], .cut 3 [], .cut 3 [], .cut 4 [2083], .cut 5 [1061], .cut 5 [1061], .cut 4 [2083], .cut 4 [], .cut 4 [2083], .cut 5 [1061], .cut 4 [], .cut 4 [2083], .cut 3 [], .cut 6 [2084], .cut 6 [2084], .cut 6 [2084], .cut 7 []] (by decide +kernel)

def group2_1States : List Position := (readCodes 25 0xe52d52c52f42e42d42c42f32e32d32c32f51e51d51c51f41e41d41c41f31e31d31c31d21921).map (stepNumber 0xffffff00cccccc00 nodeState2)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group2_1 : verifiedNodes 0xffffff00cccccc00 target 6 group2_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 4 [2083], .cut 4 [2083], .cut 8 [2084], .cut 2 [2115, 1088], .cut 0 [2116, 1088], .cut 2 [2115, 1088], .cut 0 [2116, 1088], .cut 2 [2115, 1088], .cut 0 [2116, 1088], .cut 2 [2115, 1088], .cut 0 [2116, 1088], .cut 2 [2115, 1088], .cut 9 [2084], .cut 2 [2115, 1088], .cut 4 [2083], .cut 4 [2083], .cut 4 [2083], .cut 4 [2083], .cut 4 [2083], .cut 4 [2083], .cut 4 [2083], .cut 4 [2083], .cut 4 [2083], .cut 4 [2083], .cut 4 [2083]] (by decide +kernel)

def group2_2States : List Position := (readCodes 13 0xf54e54d54c54f53e53d53c53f43e43d43c43f52).map (stepNumber 0xffffff00cccccc00 nodeState2)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group2_2 : verifiedNodes 0xffffff00cccccc00 target 6 group2_2States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 4 [2083], .cut 4 [2083], .cut 3 [], .cut 4 [2083], .cut 4 [2083], .cut 10 [2084], .cut 11 [2116, 1088], .cut 12 [2116, 1088], .cut 13 [], .cut 13 [], .cut 14 [2117, 1088], .cut 15 [2084], .cut 13 []] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound2 : excluded 0xffffff00cccccc00 target 7 nodeState2 :=
  joinSelected (ps := (group2_0States ++ (group2_1States ++ (group2_2States ++ [])))) (codes := (readCodes 228 0xa6c3cf3cf000a2b69c69c000a2b3cf3cf000a6c69c69c000a6e69c69c000bab3cf3cf000bab69c69c000a6e3cf3cf000baba2ba2b000a6ed37a6e000a6ea2b28f000babd3728f0004dcd3649c0007973cf3cf000797d367970004dc3cf3cf0004dcc334dc000797a2b797000797c337970004dca2b4dc000797c767970004dcbab4dc0004dcc764dc000797bab7970002dc3cf3cf00078f69c78f00078f3cf3cf0002dc69c2dc0002dca2b2dc00078fc3378f00078fa2b78f0002dcc332dc00078fbab78f0002dcc762dc0002dcbab2dc00078fc7678f0000000003d80002ec3cf3cf000b0fb2eb0f000b0f3cf3cf0002ecb2ed180002ab000b8f000b0fa2bb0f000b0f000b0f0002aba2b2ab000b0f000b0f0002abbab2ab0002ab000a0f000b0fbaba0f000b0f797b0f000d17fb7d17000d17797797000b0ffb7b0f000d1778f78f000b0fa7ab0f000b0f78f78f000d17a7ad17)) (by decide) (by decide) (by decide +kernel) (verified_append group2_0 (verified_append group2_1 (verified_append group2_2 (show verifiedNodes 0xffffff00cccccc00 target 6 [] from True.intro))))

def group1_1States : List Position := (readCodes 14 0xf41b41741f60b60e60a60d60960c60860d50950550).map (stepNumber 0xffffff00cccccc00 nodeState1)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group1_1 : verifiedNodes 0xffffff00cccccc00 target 7 group1_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 13 [], .cut 4 [2083], .cut 4 [2083], .cut 16 [], .cut 16 [2117], .cut 6 [32], .cut 13 [], .cut 6 [2080], .cut 11 [2116], .cut 16 [], .cut 13 [], .cut 5 [], .cut 5 [], .cut 5 []] (by decide +kernel)

def nodeState3 : Position := ([0xc0c0c000, 0xff000000cc00, 0xff000000cc0000, 0xf0f0f000c0c0c00, 0x33333300cccccc00, 0x5555550044444400], 3689348598275558400, 3435973632, 3689348594839584768, 1)

def group3_0States : List Position := (readCodes 25 0xc42f32e32d32c32f51e51d51c51f41b41e41d41c41841f31e31d31c31d21921521f40b40740).map (stepNumber 0xffffff00cccccc00 nodeState3)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group3_0 : verifiedNodes 0xffffff00cccccc00 target 6 group3_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 5 [], .cut 4 [35], .cut 5 [1061], .cut 7 [], .cut 4 [2083], .cut 4 [2083], .cut 8 [2084], .cut 2 [2115, 1092], .cut 0 [2116, 1093], .cut 2 [2115, 1092], .cut 3 [], .cut 3 [], .cut 1 [2116, 1093], .cut 3 [], .cut 3 [], .cut 2 [2115, 1092], .cut 0 [2116, 1093], .cut 2 [2115, 1092], .cut 9 [2084], .cut 2 [2115, 1092], .cut 4 [2083], .cut 4 [2083], .cut 4 [2083], .cut 4 [2083], .cut 4 [2083]] (by decide +kernel)

def group3_1States : List Position := (readCodes 19 0xf54e54d54c54f53e53d53c53f43e43d43c43f52e52d52c52f42e42d42).map (stepNumber 0xffffff00cccccc00 nodeState3)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group3_1 : verifiedNodes 0xffffff00cccccc00 target 6 group3_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 4 [2083], .cut 4 [2083], .cut 4 [2083], .cut 4 [2083], .cut 4 [2083], .cut 4 [2083], .cut 4 [2083], .cut 5 [1061], .cut 3 [], .cut 3 [], .cut 4 [2083], .cut 10 [2084], .cut 11 [2116, 1093], .cut 12 [2116, 1093], .cut 13 [], .cut 3 [], .cut 6 [2084], .cut 6 [2084], .cut 6 [2084]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound3 : excluded 0xffffff00cccccc00 target 7 nodeState3 :=
  joinSelected (ps := (group3_0States ++ (group3_1States ++ []))) (codes := (readCodes 152 0x2ec3cf3cf0002abbb02ab0002ab3cf3cf0002ecbb02eb0002ee69c69c000bab3cf3cf000bab69c69c0002ee3cf3cf000bab2ab2ab0002eed372ee0002ee2ab2ab000babd37b2b0004dcd3649c0007973cf3cf000797d367970004dc3cf3cf000fb74b34b30007972ab7970007974b3797000fb72ab2ab0007974f67970004dcbab4dc0004dc4f64dc000797bab7970002dc3cf3cf00078f69c78f00078f3cf3cf0002dc69c2dc0000002ab2ab00078f4b378f00078f2ab78f0000004b36ab00078fbab78f0002dc4f62dc0002dcbab2dc00078f4f678f0000000003d8000000000b8f)) (by decide) (by decide) (by decide +kernel) (verified_append group3_0 (verified_append group3_1 (show verifiedNodes 0xffffff00cccccc00 target 6 [] from True.intro)))

def group1_2States : List Position := (readCodes 25 0xe43d43c43f62e62d62c62f52e52d52c52f42e42d42c42d32932532f61e61d61c61d51951551).map (stepNumber 0xffffff00cccccc00 nodeState1)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group1_2 : verifiedNodes 0xffffff00cccccc00 target 7 group1_2States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 3 [], .cut 4 [2083], .cut 4 [2083], .cut 3 [], .cut 6 [2084], .cut 6 [2084], .cut 6 [2084], .cut 7 [], .cut 4 [2083], .cut 4 [2083], .cut 8 [2084], .cut 2 [2115], .cut 0 [2116], .cut 2 [2115], .cut 4 [2083], .cut 4 [2083], .cut 4 [2083], .cut 4 [2083], .cut 0 [2116], .cut 2 [2115], .cut 9 [2084], .cut 2 [2115], .cut 4 [2083], .cut 4 [2083], .cut 4 [2083]] (by decide +kernel)

def group1_3States : List Position := (readCodes 21 0xf65e65d65c65f64e64d64c64f54e54d54c54f63e63d63c63f53e53d53c53f43).map (stepNumber 0xffffff00cccccc00 nodeState1)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group1_3 : verifiedNodes 0xffffff00cccccc00 target 7 group1_3States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 4 [2083], .cut 4 [2083], .cut 4 [2083], .cut 4 [2083], .cut 4 [2083], .cut 4 [2083], .cut 4 [2083], .cut 4 [2083], .cut 4 [2083], .cut 4 [2083], .cut 4 [2083], .cut 4 [2083], .cut 4 [2083], .cut 10 [2084], .cut 11 [2116], .cut 12 [2116], .cut 13 [], .cut 4 [2083], .cut 4 [2083], .cut 4 [2083], .cut 4 [2083]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound1 : excluded 0xffffff00cccccc00 target 8 nodeState1 :=
  joinSelected (ps := (group1_0States ++ ([nodeState2] ++ (group1_1States ++ ([nodeState3] ++ (group1_2States ++ (group1_3States ++ []))))))) (codes := (readCodes 232 0xa6cb2ea2c000a2b3cf3cf000a2bb2ea2b000a6c3cf3cf000a6e69c69c000bab3cf3cf000bab69c69c000a6e3cf3cf000baba2ba2b000a6ed37a6e000a6ea2ba2b000babd37b2b0004dcd3649c0007973cf3cf000797d367970004dc3cf3cf000797c33797000c7aa2ba2b000c7ac33c33000797a2b797000797c767970004dcbab4dc0004dcc764dc000797bab7970002dc3cf3cf00078f69c78f00078f3cf3cf0002dc69c2dc00078fa2b78f000a7ac33c33000a7aa2ba2b00078fc3378f00078fbab78f0002dcc762dc0002dcbab2dc00078fc7678f0000000003d80002ec3cf3cf0002abb2e2ab0002ab3cf3cf0002ecb2e2eb0000000000000000000002f00000003cf3cf00000069c69c0000003cf3cf00000069c69c00000000000000000000028f0000007977970000004dc4dc0000007977970000004dc4dc00000078f78f0000002dc2dc00000078f78f0000002dc2dc000000000b8f)) (by decide) (by decide) (by decide +kernel) (verified_append group1_0 (verified_append (show verifiedNodes 0xffffff00cccccc00 target 7 [nodeState2] from ⟨nodeBound2, True.intro⟩) (verified_append group1_1 (verified_append (show verifiedNodes 0xffffff00cccccc00 target 7 [nodeState3] from ⟨nodeBound3, True.intro⟩) (verified_append group1_2 (verified_append group1_3 (show verifiedNodes 0xffffff00cccccc00 target 7 [] from True.intro)))))))

end Rowsffffff00cccccc00h10

end SixInput128114
