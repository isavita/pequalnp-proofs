import RowSlice0161

namespace SixInput128114
open SynthesisBounds TableRestriction

namespace Rowsffffffff000000cch8

def floors : List (Nat × Nat) := [(0xffff000000000000,5), (0xff000000cc,5), (0xcfcfcf0000000000,6), (0xf0f0000000c0,4), (0xfafafa0000000000,6), (0x555500000044,4), (0xeeee000000000000,5), (0x7777000000000000,5)]
set_option maxRecDepth 65536 in
lemma ready : RootEleven.priceList target floors := ⟨f_ffff000000000000_5,⟨f_ff000000cc_5,⟨f_cfcfcf0000000000_6,⟨f_f0f0000000c0_4,⟨f_fafafa0000000000_6,⟨f_555500000044_4,⟨f_eeee000000000000_5,⟨f_7777000000000000_5,True.intro⟩⟩⟩⟩⟩⟩⟩⟩
lemma floorAvailable : ∀ r ∈ floors, LowU true r.1 target r.2 := RootEleven.priceAt target floors ready
abbrev points := RootEleven.points
abbrev readCodes := RootEleven.readCodes
lemma validPoints : ptsMaskOK true true 0xffffffff000000cc target 0xaeecacec00000040 (points 0x511353130000008c) = true := by decide +kernel
def nodeState0 : Position := ([0xcc, 0xffff000000cc, 0xff00ff000000cc, 0xf0f0f0f0000000c, 0x3333333300000000, 0x5555555500000044], 0, 0, 0, 0)

def group0_0States : List Position := (readCodes 11 0x540f30e30d30c30f20b20720f10b10710).map (stepNumber 0xffffffff000000cc nodeState0)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group0_0 : verifiedNodes 0xffffffff000000cc target 6 group0_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 0 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 1 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 0 []] (by decide +kernel)

def nodeState1 : Position := ([0xffff000000cc, 0xff00ff000000cc, 0xf0f0f0f0000000c, 0x3333333300000000, 0x33333333000000cc, 0x5555555500000044], 3689348813882917068, 204, 3689348813882916864, 1)

def group1_0States : List Position := (readCodes 23 0xb43743732532641441631431a50950b40640840440040b30630830430b20820a10910).map (stepNumber 0xffffffff000000cc nodeState1)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group1_0 : verifiedNodes 0xffffffff000000cc target 5 group1_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 1 [1059], .cut 0 [], .cut 0 [], .cut 1 [1059], .cut 0 [], .cut 0 [], .cut 0 [], .cut 1 [1059], .cut 0 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 1 [1059], .cut 1 [1059], .cut 0 [], .cut 1 [1059], .cut 1 [1059], .cut 1 [1059], .cut 1 [1059], .cut 2 [], .cut 2 [], .cut 0 [], .cut 0 []] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound1 : excluded 0xffffffff000000cc target 6 nodeState1 :=
  joinSelected (ps := (group1_0States ++ [])) (codes := (readCodes 171 0xe41c71c70a3bb00a30a31c71c70e4bb00e31e69261e69071c71c79079269071e61c71c7000000823866e3a8260871c7087087e3a0878661c70c7bab0a30a30871e80870870a3087bab1e81e40870000878669078078660000e6087907087c7a1c71c7ba7b2eba7ba71c71c7c7ab2eb26ba70a3b87c7a000b87c7a0a30a3ba7000ba7ba7907907c7a000c7ac7a907907ba7000b07ba7087087c7ababba3c7a087087ba7baba66a7a1c71c7000d369360001c71c7a7ad36d260000a30a3a7a0000b3a7a0a30a3000000000000907907a7a000a7aa7a907907000000d07000087087a7ac76faba7a087087000c76c66a7aba7ba7000fb7fa7000ba7ba7a7afb7bb7)) (by decide) (by decide) (by decide +kernel) (verified_append group1_0 (show verifiedNodes 0xffffffff000000cc target 5 [] from True.intro))

def group0_1States : List Position := (readCodes 25 0x951c51f41b41e41d41c41841f31b31e31d31c31831f21e21a21d21921c21f50e50d50c50d40).map (stepNumber 0xffffffff000000cc nodeState0)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group0_1 : verifiedNodes 0xffffffff000000cc target 6 group0_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 0 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 1 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 1 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 1 [], .cut 0 [], .cut 0 [], .cut 1 []] (by decide +kernel)

def group0_2States : List Position := (readCodes 25 0xc54f53e53d53c53f43e43d43c43f52e52d52c52f42e42d42c42f32e32d32c32f51e51a51d51).map (stepNumber 0xffffffff000000cc nodeState0)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group0_2 : verifiedNodes 0xffffffff000000cc target 6 group0_2States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 0 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 1 [], .cut 1 [], .cut 1 [], .cut 1 [], .cut 1 [], .cut 1 [], .cut 1 [], .cut 1 [], .cut 1 [], .cut 1 [], .cut 1 [], .cut 1 [], .cut 2 [], .cut 2 [], .cut 3 [], .cut 2 [], .cut 4 [], .cut 5 [], .cut 4 [], .cut 4 [], .cut 6 []] (by decide +kernel)

def group0_3States : List Position := (readCodes 3 0xf54e54d54).map (stepNumber 0xffffffff000000cc nodeState0)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group0_3 : verifiedNodes 0xffffffff000000cc target 6 group0_3States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 7 [], .cut 7 [], .cut 7 []] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound0 : excluded 0xffffffff000000cc target 7 nodeState0 :=
  joinSelected (ps := (group0_0States ++ ([nodeState1] ++ (group0_1States ++ (group0_2States ++ (group0_3States ++ [])))))) (codes := (readCodes 204 0x8649268240008231c71c70008239268230008641c71c7000866e3a8260000871c7087000087e3a0870008661c70c7000087823087000866927866000866823823000087927087000c7a1c71c7000ba7b2eba7000ba71c71c7000c7ab2eb26000ba7823823000c7aa2b82b000c7a823823000ba7a2ba23000ba7087087000c7ababba3000c7a087087000ba7baba66000a7a1c71c7000000d369360000001c71c7000a7ad36d26000000823823000a7ac33833000a7a823823000000c33c23000000087087000a7ac76fab000a7a087087000000c76c66000a7aba7ba7000000fb7fa7000000ba7ba7000a7afb7bb70000e41c71c70000a39260a30000a31c71c70000e49260e30000000009070001e80870870000a38660a30000a30870870001e88661e4000000000b870000000000b3)) (by decide) (by decide) (by decide +kernel) (verified_append group0_0 (verified_append (show verifiedNodes 0xffffffff000000cc target 6 [nodeState1] from ⟨nodeBound1, True.intro⟩) (verified_append group0_1 (verified_append group0_2 (verified_append group0_3 (show verifiedNodes 0xffffffff000000cc target 6 [] from True.intro))))))

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
lemma result : LowU true 0xffffffff000000cc target 8 :=
  certifiedStarts (mask := 0xaeecacec00000040) (flip := true) (pts := points 0x511353130000008c) (states := [[0xcc, 0xffff000000cc, 0xff00ff000000cc, 0xf0f0f0f0000000c, 0x3333333300000000, 0x5555555500000044]])
    (by decide +kernel) (by decide +kernel) ⟨nodeBound0, True.intro⟩

end Rowsffffffff000000cch8

lemma f_ffffffff000000cc_8 : LowU true 0xffffffff000000cc target 8 := Rowsffffffff000000cch8.result

end SixInput128114
