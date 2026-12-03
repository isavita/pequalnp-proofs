import RowSlice0227

namespace SixInput128114
open SynthesisBounds TableRestriction

namespace Rowsffffffff00cc0000h8

def floors : List (Nat × Nat) := [(0xffff000000000000,5), (0xff00000000cc0000,5), (0xccffff00cc0000,6), (0xf0fffff00000000,6), (0x3232fafa00000000,6), (0xaaaaffff00000000,6), (0xff0000000000,3), (0xcfcfcfcf00000000,6), (0x3333f3f300000000,5), (0xeeeeeeee00000000,6), (0x7777777700000000,6), (0xff000000cc0000,4), (0xccff00000000,4), (0x5555000000440000,4)]
set_option maxRecDepth 65536 in
lemma ready : RootEleven.priceList target floors := ⟨f_ffff000000000000_5,⟨f_ff00000000cc0000_5,⟨f_ccffff00cc0000_6,⟨f_f0fffff00000000_6,⟨f_3232fafa00000000_6,⟨f_aaaaffff00000000_6,⟨f_ff0000000000_3,⟨f_cfcfcfcf00000000_6,⟨f_3333f3f300000000_5,⟨f_eeeeeeee00000000_6,⟨f_7777777700000000_6,⟨f_ff000000cc0000_4,⟨f_ccff00000000_4,⟨f_5555000000440000_4,True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
lemma floorAvailable : ∀ r ∈ floors, LowU true r.1 target r.2 := RootEleven.priceAt target floors ready
abbrev points := RootEleven.points
abbrev readCodes := RootEleven.readCodes
lemma validPoints : ptsMaskOK true true 0xffffffff00cc0000 target 0xaeecacec00c00000 (points 0x51135313000c0000) = true := by decide +kernel
def nodeState0 : Position := ([0xcc0000, 0xffff00000000, 0xff00ff00cc0000, 0xf0f0f0f000c0000, 0x3333333300000000, 0x5555555500440000], 0, 0, 0, 0)

def group0_0States : List Position := (readCodes 10 0xe30d30c30830f20b20720d10910510).map (stepNumber 0xffffffff00cc0000 nodeState0)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group0_0 : verifiedNodes 0xffffffff00cc0000 target 6 group0_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 0 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 1 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 0 []] (by decide +kernel)

def nodeState1 : Position := ([0xffff00000000, 0xff00ff00cc0000, 0xf0f0f0f00000000, 0xf0f0f0f000c0000, 0x3333333300000000, 0x5555555500440000], 1085102592318504960, 13369344, 1085102592319291392, 3)

def group1_0States : List Position := (readCodes 25 0xa43943a42942b32732631431621421a50950b40840b30730330530830b20720520820a10910).map (stepNumber 0xffffffff00cc0000 nodeState1)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group1_0 : verifiedNodes 0xffffffff00cc0000 target 5 group1_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 2 [3141], .cut 0 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 3 [], .cut 0 [], .cut 0 [], .cut 3 [], .cut 0 [], .cut 3 [], .cut 0 [], .cut 4 [], .cut 5 [], .cut 0 [], .cut 6 [], .cut 6 [], .cut 6 [], .cut 6 [], .cut 0 [], .cut 0 [], .cut 7 [], .cut 8 [], .cut 7 [], .cut 8 []] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound1 : excluded 0xffffffff00cc0000 target 6 nodeState1 :=
  joinSelected (ps := (group1_0States ++ [])) (codes := (readCodes 171 0x864926d18d17bb0d17d17926d17864bb08634d8e3a498497926497497e3a4974d89264d7497823497000d17d17000823823497d174974f4e3a4f34b39269264b3e3a4b34f49269264b3823823000d17d170008238234b3d17d17000000866c7a926926f97b2ef97f97926f97c7ab2ef98f97d17d17c7aa2b82bc7ad17d17f97a2bf17f97497497c7a000c7ac7a497497f97000f97f974b3f97c7a000c7ac7a4b34b3f97000f97a7a926926000d36936000926926a7ad36d26000823917a7ad17917a7a823823000d17d17000000000a7a497497a7a0004a70004974970000004a3a7a4b34a3a7a000a7a0004b34b3a7aba7ba7000f97f97000ba7b97a7af97b97)) (by decide) (by decide) (by decide +kernel) (verified_append group1_0 (show verifiedNodes 0xffffffff00cc0000 target 5 [] from True.intro))

def group0_1States : List Position := (readCodes 2 0x540f30).map (stepNumber 0xffffffff00cc0000 nodeState0)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group0_1 : verifiedNodes 0xffffffff00cc0000 target 6 group0_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 0 [], .cut 0 []] (by decide +kernel)

def nodeState2 : Position := ([0xffff00000000, 0xff00ff00cc0000, 0xf0f0f0f000c0000, 0x3333333300000000, 0x3333333300cc0000, 0x5555555500440000], 3689348813896286208, 13369344, 3689348813882916864, 1)

def group2_0States : List Position := (readCodes 25 0xb43743642442732532641441631431a50950b40740340540840b30730530830b20820a10910).map (stepNumber 0xffffffff00cc0000 nodeState2)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group2_0 : verifiedNodes 0xffffffff00cc0000 target 5 group2_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 2 [1061], .cut 0 [], .cut 0 [], .cut 3 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 4 [], .cut 0 [], .cut 0 [], .cut 4 [], .cut 0 [], .cut 4 [], .cut 5 [], .cut 0 [], .cut 6 [], .cut 6 [], .cut 6 [], .cut 6 [], .cut 7 [], .cut 7 [], .cut 7 [], .cut 8 [], .cut 0 [], .cut 0 []] (by decide +kernel)

def group2_1States : List Position := (readCodes 2 0xb53853).map (stepNumber 0xffffffff00cc0000 nodeState2)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group2_1 : verifiedNodes 0xffffffff00cc0000 target 5 group2_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 9 [], .cut 10 []] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound2 : excluded 0xffffffff00cc0000 target 6 nodeState2 :=
  joinSelected (ps := (group2_0States ++ (group2_1States ++ []))) (codes := (readCodes 171 0x4f49269264b3bb0bb04b39269264f4bb0bb0000926d18d17bb0d17d17926d17000bb0bb00000008234d8e3a498497926497497e3a4974d89264d7bab4b3bab4970004974974b3497bab000bab497000497866d17c17866000866497d17497c7a926926ba7b2eba7ba7926926c7ab2eb26ba74b3f97c7a000f97c7a4b34b3ba7000ba7ba7d17d17c7a000c7ac7ad17d17ba7000f17ba7497497c7ababba3c7a497497ba7baba66a7a926926000d36936000926926a7ad36d26000000000a7a4b34b3a7a0004a30004b34a3000000917a7ad17917a7a000a7a000d17d17000866866a7a497497a7a866866000497497a7aba7ba7000fb7fa7000ba7ba7a7afb7bb7)) (by decide) (by decide) (by decide +kernel) (verified_append group2_0 (verified_append group2_1 (show verifiedNodes 0xffffffff00cc0000 target 5 [] from True.intro)))

def group0_2States : List Position := (readCodes 25 0xf41b41e41d41c41841f31b31e31d31c31831f21e21a21d21921c21f50750e50d50550c50d40).map (stepNumber 0xffffffff00cc0000 nodeState0)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group0_2 : verifiedNodes 0xffffffff00cc0000 target 6 group0_2States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 0 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 2 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 3 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 4 [], .cut 0 []] (by decide +kernel)

def group0_3States : List Position := (readCodes 25 0xe53d53c53f43e43d43c43f52e52d52c52f42e42d42c42f32e32d32c32f51e51a51d51951c51).map (stepNumber 0xffffffff00cc0000 nodeState0)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group0_3 : verifiedNodes 0xffffffff00cc0000 target 6 group0_3States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 0 [], .cut 5 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 6 [], .cut 11 [], .cut 6 [], .cut 11 [], .cut 6 [], .cut 11 [], .cut 6 [], .cut 12 [], .cut 6 [], .cut 13 [], .cut 6 [], .cut 11 [], .cut 7 [], .cut 7 [], .cut 8 [], .cut 7 [], .cut 4 [], .cut 13 [], .cut 4 []] (by decide +kernel)

def group0_4States : List Position := (readCodes 5 0xf54e54d54c54f53).map (stepNumber 0xffffffff00cc0000 nodeState0)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group0_4 : verifiedNodes 0xffffffff00cc0000 target 6 group0_4States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 4 [], .cut 9 [], .cut 10 [], .cut 10 [], .cut 10 []] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound0 : excluded 0xffffffff00cc0000 target 7 nodeState0 :=
  joinSelected (ps := (group0_0States ++ ([nodeState1] ++ (group0_1States ++ ([nodeState2] ++ (group0_2States ++ (group0_3States ++ (group0_4States ++ [])))))))) (codes := (readCodes 204 0x864926824000823bb0823000823926823000864bb08630004d8e3a498000497926497000497e3a4970004d89264d7000497823497000866927866000866823823000497927497000c7a926926000ba7b2eba7000ba7926926000c7ab2eb26000ba7823823000c7aa2b82b000c7a823823000ba7a2ba23000ba7497497000c7ababba3000c7a497497000ba7baba66000a7a926926000000d36936000000926926000a7ad36d26000000823823000a7ac33833000a7a823823000000c33c23000000866866000a7a497497000a7a866866000000497497000a7aba7ba7000000fb7fa7000000ba7ba7000a7afb7bb70004f40004b40004b39269260004b30004b30004f4926926000000000d170000004974970004b38668660004b3497497000000866866000000000f970000000004a3)) (by decide) (by decide) (by decide +kernel) (verified_append group0_0 (verified_append (show verifiedNodes 0xffffffff00cc0000 target 6 [nodeState1] from ⟨nodeBound1, True.intro⟩) (verified_append group0_1 (verified_append (show verifiedNodes 0xffffffff00cc0000 target 6 [nodeState2] from ⟨nodeBound2, True.intro⟩) (verified_append group0_2 (verified_append group0_3 (verified_append group0_4 (show verifiedNodes 0xffffffff00cc0000 target 6 [] from True.intro))))))))

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
lemma result : LowU true 0xffffffff00cc0000 target 8 :=
  certifiedStarts (mask := 0xaeecacec00c00000) (flip := true) (pts := points 0x51135313000c0000) (states := [[0xcc0000, 0xffff00000000, 0xff00ff00cc0000, 0xf0f0f0f000c0000, 0x3333333300000000, 0x5555555500440000]])
    (by decide +kernel) (by decide +kernel) ⟨nodeBound0, True.intro⟩

end Rowsffffffff00cc0000h8

lemma f_ffffffff00cc0000_8 : LowU true 0xffffffff00cc0000 target 8 := Rowsffffffff00cc0000h8.result

end SixInput128114
