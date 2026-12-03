import RowSlice0231

namespace SixInput128114
open SynthesisBounds TableRestriction

namespace Rowsffffffff00880088h8

def floors : List (Nat × Nat) := [(0xffff000000000000,5), (0xaa00aa0000880088,5), (0x3333ffff00000000,6), (0xaaaaffff00000000,6), (0xffccffcc00880088,7), (0xcfcfcfcf00000000,6), (0x6666666600000000,6), (0xffaaffaa00880088,7), (0xff0000000000,3), (0xff00880088,5), (0x7373737300000000,5), (0xfafafafa00000000,6), (0x4747474700000000,5)]
set_option maxRecDepth 65536 in
lemma ready : RootEleven.priceList target floors := ⟨f_ffff000000000000_5,⟨f_aa00aa0000880088_5,⟨f_3333ffff00000000_6,⟨f_aaaaffff00000000_6,⟨f_ffccffcc00880088_7,⟨f_cfcfcfcf00000000_6,⟨f_6666666600000000_6,⟨f_ffaaffaa00880088_7,⟨f_ff0000000000_3,⟨f_ff00880088_5,⟨f_7373737300000000_5,⟨f_fafafafa00000000_6,⟨f_4747474700000000_5,True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
lemma floorAvailable : ∀ r ∈ floors, LowU true r.1 target r.2 := RootEleven.priceAt target floors ready
abbrev points := RootEleven.points
abbrev readCodes := RootEleven.readCodes
lemma validPoints : ptsMaskOK true true 0xffffffff00880088 target 0xaeecacec00800000 (points 0x5113531300080088) = true := by decide +kernel
def nodeState0 : Position := ([0x880088, 0xffff00000088, 0xff00ff00880088, 0xf0f0f0f00080008, 0x3333333300000000, 0x5555555500000000], 0, 0, 0, 0)

def group0_0States : List Position := (readCodes 12 0x540f30e30d30c30f20b20720f10e10d10c10).map (stepNumber 0xffffffff00880088 nodeState0)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group0_0 : verifiedNodes 0xffffffff00880088 target 6 group0_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 0 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 1 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 0 []] (by decide +kernel)

def nodeState1 : Position := ([0xffff00000088, 0xff00ff00880088, 0xf0f0f0f00080008, 0x3333333300000000, 0x3333333300880088, 0x5555555500000000], 3689348813891829896, 8913032, 3689348813882916864, 1)

def group1_0States : List Position := (readCodes 18 0xa54954a53953b43743732532641441631431a50950b40840630430).map (stepNumber 0xffffffff00880088 nodeState1)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group1_0 : verifiedNodes 0xffffffff00880088 target 5 group1_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 0 [], .cut 0 [], .cut 0 [], .cut 2 [], .cut 3 [], .cut 0 [], .cut 4 [1061], .cut 4 [1061], .cut 4 [], .cut 4 [3173], .cut 5 [], .cut 5 [], .cut 0 [], .cut 0 [], .cut 6 [], .cut 6 [], .cut 6 [], .cut 6 []] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound1 : excluded 0xffffffff00880088 target 6 nodeState1 :=
  joinSelected (ps := (group1_0States ++ [])) (codes := (readCodes 171 0xe49260e4000bb0bb00009260e30e4bb00e31e6926d18000bb0d180009269261e6bb01e60000008234d8e3a4d8bab926826babe3abab4d89264d8bab0e40e44d81e84d84d80e44d8bab1e81e44d80004d88661e6c588660000e64d81e64d8c7a926926ba7b2eba7ba7926926c7ab2eb26ba70e40e4c7a0000ecc7a0e40e4ba7000ba7ba71e61e6c7a000c7ac7a1e61e6ba7000ba7ba74d84d8c7ababba3c7a4d84d8ba7baba661d89261d8000d369360009269261d8d361d80000e40e41d84f41d81d80e41d80004f44e41d81e61d8a7a000a7aa7a1e61e61d80001d81d88660d8a7a4d80d8a7a8668661d84d81d8a7aba7ba71d8fb71d81d8ba71d8a7afb7bb7)) (by decide) (by decide) (by decide +kernel) (verified_append group1_0 (show verifiedNodes 0xffffffff00880088 target 5 [] from True.intro))

def group0_1States : List Position := (readCodes 2 0x550d40).map (stepNumber 0xffffffff00880088 nodeState0)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group0_1 : verifiedNodes 0xffffffff00880088 target 6 group0_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 0 [], .cut 0 []] (by decide +kernel)

def nodeState2 : Position := ([0xffff00000088, 0xff00ff00880088, 0xf0f0f0f00080008, 0x3333333300000000, 0x5555555500000000, 0x5555555500880088], 6148914689813774472, 8913032, 6148914689804861440, 1)

def group2_0States : List Position := (readCodes 12 0xb54754753553743543651451641441a40940).map (stepNumber 0xffffffff00880088 nodeState2)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group2_0 : verifiedNodes 0xffffffff00880088 target 5 group2_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 3 [], .cut 0 [], .cut 7 [1029], .cut 7 [1029], .cut 7 [], .cut 7 [3173], .cut 6 [], .cut 6 [], .cut 6 [], .cut 6 [], .cut 0 [], .cut 0 []] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound2 : excluded 0xffffffff00880088 target 6 nodeState2 :=
  joinSelected (ps := (group2_0States ++ [])) (codes := (readCodes 171 0x9268640008648230e48238230008238640e40e4864000d188230e3d188230008238640e30e38660e40e44d81e84d84d80e44d88661e81e44d80e34d8bab1e71e3bab0e30e34d81e74d84d88234d88669278668668238234d89274d8c7a0e40e4ba7000ba7ba70e40e4c7a000c7ac7a0e30e3ba7000ba7ba70e3f98c7a000f98ba7823823c7aa2b82bc7a823823ba7a2ba23ba74d84d8c7ababba3c7a4d84d8ba7baba66a7a0e40e41d84f41d81d80e41d8a7a4f44e41d80e31d80004f34e30000e30e31d84f31d81d88231d8a7ac33833a7a8238231d8c331d81d88660d8a7a4d80d8a7a8668661d84d81d8a7aba7ba71d8fb71d81d8ba71d8a7afb7bb7)) (by decide) (by decide) (by decide +kernel) (verified_append group2_0 (show verifiedNodes 0xffffffff00880088 target 5 [] from True.intro))

def group0_2States : List Position := (readCodes 25 0xd42c42f32e32d32c32f51e51a51d51951c51f41e41d41c41f31e31d31c31f21e21d21c21d50).map (stepNumber 0xffffffff00880088 nodeState0)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group0_2 : verifiedNodes 0xffffffff00880088 target 6 group0_2States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 0 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 3 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 8 [], .cut 9 [], .cut 8 [], .cut 9 [], .cut 4 [], .cut 9 []] (by decide +kernel)

def group0_3States : List Position := (readCodes 18 0xf54e54d54c54f53e53d53c53f43e43d43c43f52e52d52c52f42e42).map (stepNumber 0xffffffff00880088 nodeState0)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group0_3 : verifiedNodes 0xffffffff00880088 target 6 group0_3States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 4 [], .cut 4 [], .cut 7 [], .cut 9 [], .cut 7 [], .cut 7 [], .cut 5 [], .cut 5 [], .cut 10 [], .cut 5 [], .cut 11 [], .cut 12 [], .cut 11 [], .cut 11 [], .cut 6 [], .cut 6 [], .cut 6 [], .cut 6 []] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound0 : excluded 0xffffffff00880088 target 7 nodeState0 :=
  joinSelected (ps := (group0_0States ++ ([nodeState1] ++ (group0_1States ++ ([nodeState2] ++ (group0_2States ++ (group0_3States ++ []))))))) (codes := (readCodes 204 0x864926824000823bb0823000823926823000864bb08630004d8e3a4d8000bab926826000babe3abab0004d89264d80004d88234d80008669278660008668238230004d89274d8000c7a926926000ba7b2eba7000ba7926926000c7ab2eb26000ba7823823000c7aa2b82b000c7a823823000ba7a2ba23000ba74d84d8000c7ababba3000c7a4d84d8000ba7baba660001d89261d8000000d369360000009269260001d8d361d80001d88231d8000a7ac33833000a7a8238230001d8c331d80001d88660d8000a7a4d80d8000a7a8668660001d84d81d8000a7aba7ba70001d8fb71d80001d8ba71d8000a7afb7bb70000000000e30000000001e60001e84d84d80000e48660e40000e44d84d80001e88661e40000000000ec0004f41d81d80000e4a7a0e40000e41d81d80004f4a7a4e4)) (by decide) (by decide) (by decide +kernel) (verified_append group0_0 (verified_append (show verifiedNodes 0xffffffff00880088 target 6 [nodeState1] from ⟨nodeBound1, True.intro⟩) (verified_append group0_1 (verified_append (show verifiedNodes 0xffffffff00880088 target 6 [nodeState2] from ⟨nodeBound2, True.intro⟩) (verified_append group0_2 (verified_append group0_3 (show verifiedNodes 0xffffffff00880088 target 6 [] from True.intro)))))))

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
lemma result : LowU true 0xffffffff00880088 target 8 :=
  certifiedStarts (mask := 0xaeecacec00800000) (flip := true) (pts := points 0x5113531300080088) (states := [[0x880088, 0xffff00000088, 0xff00ff00880088, 0xf0f0f0f00080008, 0x3333333300000000, 0x5555555500000000]])
    (by decide +kernel) (by decide +kernel) ⟨nodeBound0, True.intro⟩

end Rowsffffffff00880088h8

lemma f_ffffffff00880088_8 : LowU true 0xffffffff00880088 target 8 := Rowsffffffff00880088h8.result

end SixInput128114
