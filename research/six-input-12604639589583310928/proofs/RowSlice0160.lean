import RowSlice0159

namespace SixInput128114
open SynthesisBounds TableRestriction

namespace Rowscfcfcfcf0000cccch8

def floors : List (Nat × Nat) := [(0xcfcfcf0000000000,6), (0xcccc0000cccc,5), (0x300cf000000cc00,6), (0xf0fcccc0000cccc,7), (0xc0c00000c0c0,4), (0x454500004444,5), (0x303cfcf0000c0c0,7), (0xc0c00000cccc,5)]
set_option maxRecDepth 65536 in
lemma ready : RootEleven.priceList target floors := ⟨f_cfcfcf0000000000_6,⟨f_cccc0000cccc_5,⟨f_300cf000000cc00_6,⟨f_f0fcccc0000cccc_7,⟨f_c0c00000c0c0_4,⟨f_454500004444_5,⟨f_303cfcf0000c0c0_7,⟨f_c0c00000cccc_5,True.intro⟩⟩⟩⟩⟩⟩⟩⟩
lemma floorAvailable : ∀ r ∈ floors, LowU true r.1 target r.2 := RootEleven.priceAt target floors ready
abbrev points := RootEleven.points
abbrev readCodes := RootEleven.readCodes
lemma validPoints : ptsMaskOK true true 0xcfcfcfcf0000cccc target 0x8ecc8ccc00004040 (points 0x4103430300008c8c) = true := by decide +kernel
def nodeState0 : Position := ([0xcccc, 0xcfcf0000cccc, 0xcf00cf000000cc, 0x303030300000000, 0xf0f0f0f00000c0c, 0x4545454500004444], 0, 0, 0, 0)

def group0_0States : List Position := (readCodes 9 0xf20720e20d20520c20f10b10710).map (stepNumber 0xcfcfcfcf0000cccc nodeState0)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group0_0 : verifiedNodes 0xcfcfcfcf0000cccc target 6 group0_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 0 [], .cut 1 [], .cut 1 [], .cut 2 [], .cut 0 [], .cut 2 [], .cut 2 [], .cut 2 [], .cut 2 []] (by decide +kernel)

def nodeState1 : Position := ([0xcfcf0000cccc, 0xcf00cf000000cc, 0x30303030000cccc, 0xf0f0f0f00000c0c, 0x4545454500004444], 217020518463753420, 52428, 217020518463700992, 1)

def group1_0States : List Position := (readCodes 25 0xc21f40e40a40d40940c40f30b30e30d30c30830f20b20e20d20c20820f10e10a10d10910c10).map (stepNumber 0xcfcfcfcf0000cccc nodeState1)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group1_0 : verifiedNodes 0xcfcfcfcf0000cccc target 5 group1_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 1 [], .cut 1 [], .cut 1 [], .cut 2 [3108], .cut 1 [], .cut 1 [], .cut 3 [1061], .cut 1 [], .cut 1 [], .cut 1 [], .cut 1 [], .cut 1 [], .cut 4 [], .cut 1 [], .cut 1 [], .cut 1 [], .cut 1 [], .cut 1 [], .cut 1 [], .cut 1 [], .cut 1 [], .cut 5 [1027], .cut 1 [], .cut 1 [], .cut 2 [3108]] (by decide +kernel)

def group1_1States : List Position := (readCodes 25 0xf43b43e43d43c43843f42e42d42c42f32e32d32c32f41e41d41c41f31e31d31c31f21e21d21).map (stepNumber 0xcfcfcfcf0000cccc nodeState1)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group1_1 : verifiedNodes 0xcfcfcfcf0000cccc target 5 group1_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 2 [3108], .cut 2 [3108], .cut 2 [3108], .cut 2 [3108], .cut 2 [3108], .cut 2 [3108], .cut 2 [3108], .cut 2 [3108], .cut 2 [3108], .cut 2 [3108], .cut 2 [3108], .cut 6 [3109], .cut 7 [], .cut 6 [3109], .cut 7 [], .cut 5 [1027], .cut 5 [1027], .cut 5 [1027], .cut 5 [1027], .cut 4 [], .cut 4 [], .cut 4 [], .cut 4 [], .cut 5 [1027], .cut 4 []] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound1 : excluded 0xcfcfcfcf0000cccc target 6 nodeState1 :=
  joinSelected (ps := (group1_0States ++ (group1_1States ++ []))) (codes := (readCodes 160 0xe3ae3a0000871c7087000087e3a0870000001c70c70000e41c71c7000b8fbb0b8f000b8f1c71c70000e4bb00e3000b8f0870870000a3bab0a30000a3087087000b8fbabb8f000c7a1c71c7000ba73cf3c7000ba71c71c7000c7a3cf1cf000ba7087087000c7a28f08f000c7a087087000ba728f287000ba70a3b87000c7ab8fb87000c7a0a30a3000ba7b8fb8f0002fa1c71c7000000e3a2ba0000001c71c70002fae3afb00000000870870002fafbbfab0002fa087087000000fbbc07000000b8fb8f0002fac33f8f0002fab8fb8f000000c33c230002faba7ba7000000fb7fa7000000ba7ba70002fafb7bb7)) (by decide) (by decide) (by decide +kernel) (verified_append group1_0 (verified_append group1_1 (show verifiedNodes 0xcfcfcfcf0000cccc target 5 [] from True.intro)))

def group0_1States : List Position := (readCodes 25 0xc41841f31b31e31d31c31831f21e21a21d21921c21f50e50d50c50f40e40d40c40d30930530).map (stepNumber 0xcfcfcfcf0000cccc nodeState0)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group0_1 : verifiedNodes 0xcfcfcfcf0000cccc target 6 group0_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 0 [], .cut 1 [], .cut 1 [], .cut 6 [], .cut 7 [], .cut 6 [], .cut 6 [], .cut 5 [], .cut 5 [], .cut 5 [], .cut 5 [], .cut 1 [], .cut 1 [], .cut 1 [], .cut 2 [], .cut 1 [], .cut 1 [], .cut 1 [], .cut 1 [], .cut 1 [], .cut 1 [], .cut 1 [], .cut 1 [], .cut 4 [], .cut 1 []] (by decide +kernel)

def group0_2States : List Position := (readCodes 25 0xf43b43743f52e52d52c52f42e42d42c42f32e32d32c32f51e51a51d51951c51f41b41e41d41).map (stepNumber 0xcfcfcfcf0000cccc nodeState0)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group0_2 : verifiedNodes 0xcfcfcfcf0000cccc target 6 group0_2States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 1 [], .cut 1 [], .cut 1 [], .cut 1 [], .cut 1 [], .cut 1 [], .cut 1 [], .cut 5 [], .cut 1 [], .cut 1 [], .cut 1 [], .cut 1 [], .cut 1 [], .cut 1 [], .cut 2 [], .cut 2 [], .cut 2 [], .cut 2 [], .cut 2 [], .cut 2 [], .cut 2 [], .cut 2 [], .cut 1 [], .cut 4 [], .cut 1 []] (by decide +kernel)

def group0_3States : List Position := (readCodes 10 0xf54b54e54d54c54854f53e53d53c53).map (stepNumber 0xcfcfcfcf0000cccc nodeState0)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group0_3 : verifiedNodes 0xcfcfcfcf0000cccc target 6 group0_3States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 1 [], .cut 1 [], .cut 1 [], .cut 1 [], .cut 4 [], .cut 4 [], .cut 4 [], .cut 4 [], .cut 5 [], .cut 4 []] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound0 : excluded 0xcfcfcfcf0000cccc target 7 nodeState0 :=
  joinSelected (ps := (group0_0States ++ ([nodeState1] ++ (group0_1States ++ (group0_2States ++ (group0_3States ++ [])))))) (codes := (readCodes 204 0xe3ae3a0000871c7087000087e3a0870000001c70c7000864e3a8240008231c71c7000823e3a8230008641c71c7000000000827000c7a1c71c7000ba73cf3c7000ba71c71c7000c7a3cf1cf000ba7087087000c7a28f08f000c7a087087000ba728f287000ba7823823000c7aa2b82b000c7a823823000ba7a2ba23000a7a1c71c7000000e3aa3a0000001c71c7000a7ae3afb0000000087087000a7afbbfab000a7a087087000000fbbbbb000000823823000a7ac33833000a7a823823000000c33c23000a7aba7ba7000000fb7fa7000000ba7ba7000a7afb7bb70000e41c71c7000b8fbb0b8f000b8f1c71c70000e4bb00e3000b8f0870870000a3bab0a30000a3087087000b8fbabb8f000000000000000b8f000b870000a3ba7b870000a30000a3000b8fba7b8f000000000f8f)) (by decide) (by decide) (by decide +kernel) (verified_append group0_0 (verified_append (show verifiedNodes 0xcfcfcfcf0000cccc target 6 [nodeState1] from ⟨nodeBound1, True.intro⟩) (verified_append group0_1 (verified_append group0_2 (verified_append group0_3 (show verifiedNodes 0xcfcfcfcf0000cccc target 6 [] from True.intro))))))

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
lemma result : LowU true 0xcfcfcfcf0000cccc target 8 :=
  certifiedStarts (mask := 0x8ecc8ccc00004040) (flip := true) (pts := points 0x4103430300008c8c) (states := [[0xcccc, 0xcfcf0000cccc, 0xcf00cf000000cc, 0x303030300000000, 0xf0f0f0f00000c0c, 0x4545454500004444]])
    (by decide +kernel) (by decide +kernel) ⟨nodeBound0, True.intro⟩

end Rowscfcfcfcf0000cccch8

lemma f_cfcfcfcf0000cccc_8 : LowU true 0xcfcfcfcf0000cccc target 8 := Rowscfcfcfcf0000cccch8.result

end SixInput128114
