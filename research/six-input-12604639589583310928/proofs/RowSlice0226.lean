import RowSlice0225

namespace SixInput128114
open SynthesisBounds TableRestriction

namespace Rowseeeeeeee00cc00cch8

def floors : List (Nat × Nat) := [(0x6666666600000000,6), (0xcc00cc0000cc00cc,6), (0xc4c4c4c400c400c4,6), (0xeeee000000000000,5), (0x8888cccc008800cc,6), (0xee0000000000,3), (0xee000000cc,4), (0xc0c0c0c000cc00cc,5), (0x444400000044,3), (0x2222eeee00000000,6), (0xc0c0c0c000c000c0,4), (0xaa00aa00880088,4)]
set_option maxRecDepth 65536 in
lemma ready : RootEleven.priceList target floors := ⟨f_6666666600000000_6,⟨f_cc00cc0000cc00cc_6,⟨f_c4c4c4c400c400c4_6,⟨f_eeee000000000000_5,⟨f_8888cccc008800cc_6,⟨f_ee0000000000_3,⟨f_ee000000cc_4,⟨f_c0c0c0c000cc00cc_5,⟨f_444400000044_3,⟨f_2222eeee00000000_6,⟨f_c0c0c0c000c000c0_4,⟨f_aa00aa00880088_4,True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
lemma floorAvailable : ∀ r ∈ floors, LowU true r.1 target r.2 := RootEleven.priceAt target floors ready
abbrev points := RootEleven.points
abbrev readCodes := RootEleven.readCodes
lemma validPoints : ptsMaskOK true true 0xeeeeeeee00cc00cc target 0xaeecacec00c00040 (points 0x40024202000c008c) = true := by decide +kernel
def nodeState0 : Position := ([0xcc00cc, 0xeeee000000cc, 0xee00ee00cc00cc, 0xe0e0e0e000c000c, 0x2222222200000000, 0x4444444400440044], 0, 0, 0, 0)

def group0_0States : List Position := (readCodes 25 0xe31d31c31f21e21d21c21f50e50d50c50d40940540f30e30d30c30f20b20720f10e10d10c10).map (stepNumber 0xeeeeeeee00cc00cc nodeState0)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group0_0 : verifiedNodes 0xeeeeeeee00cc00cc target 6 group0_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 0 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 1 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 2 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 3 [], .cut 3 [], .cut 3 [], .cut 3 [], .cut 3 [], .cut 3 [], .cut 3 []] (by decide +kernel)

def group0_1States : List Position := (readCodes 25 0xc43443f52e52d52c52f42e42d42c42f32e32d32c32f51e51a51d51951c51f41e41d41c41f31).map (stepNumber 0xeeeeeeee00cc00cc nodeState0)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group0_1 : verifiedNodes 0xeeeeeeee00cc00cc target 6 group0_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 3 [], .cut 3 [], .cut 3 [], .cut 3 [], .cut 3 [], .cut 3 [], .cut 4 [], .cut 3 [], .cut 3 [], .cut 3 [], .cut 3 [], .cut 5 [], .cut 6 [], .cut 5 [], .cut 7 [], .cut 2 [], .cut 2 [], .cut 2 [], .cut 2 [], .cut 5 [], .cut 8 [], .cut 5 [], .cut 6 [], .cut 2 [], .cut 2 []] (by decide +kernel)

def group0_2States : List Position := (readCodes 1 0xd43).map (stepNumber 0xeeeeeeee00cc00cc nodeState0)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group0_2 : verifiedNodes 0xeeeeeeee00cc00cc target 6 group0_2States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 2 []] (by decide +kernel)

def nodeState1 : Position := ([0xcc00cc, 0xeeee000000cc, 0xee00ee00cc00cc, 0xc0c0c0c000c000c, 0xe0e0e0e000c000c, 0x4444444400440044], 868082073855590412, 1012762419498057740, 2459565875921944576, 2)

def group1_0States : List Position := (readCodes 17 0x754a54954554753a53953553153b43743a32932a31931730530).map (stepNumber 0xeeeeeeee00cc00cc nodeState1)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group1_0 : verifiedNodes 0xeeeeeeee00cc00cc target 5 group1_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 0 [2050], .cut 0 [2050], .cut 9 [65], .cut 3 [2082], .cut 10 [], .cut 10 [], .cut 2 [], .cut 0 [2], .cut 0 [], .cut 0 [2050], .cut 0 [], .cut 0 [], .cut 10 [], .cut 2 [], .cut 2 [], .cut 2 [], .cut 10 []] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound1 : excluded 0xeeeeeeee00cc00cc target 6 nodeState1 :=
  joinSelected (ps := (group1_0States ++ [])) (codes := (readCodes 63 0x8660008660001c71c70000008678661c71c78640008630001c71c70000000008641c71c7000000087ba7864864000a6ca64000864864ba7a6cba71d88641d8000c74c640008648641d8c741d81e60001e60a38640a30a30000a31e6864864)) (by decide) (by decide) (by decide +kernel) (verified_append group1_0 (show verifiedNodes 0xeeeeeeee00cc00cc target 5 [] from True.intro))

def group0_3States : List Position := (readCodes 6 0xe53d53553c53f43e43).map (stepNumber 0xeeeeeeee00cc00cc nodeState0)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group0_3 : verifiedNodes 0xeeeeeeee00cc00cc target 6 group0_3States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 2 [], .cut 2 [], .cut 2 [], .cut 2 [], .cut 2 [], .cut 2 []] (by decide +kernel)

def nodeState2 : Position := ([0xcc00cc, 0xeeee000000cc, 0xee00ee00cc00cc, 0xe0e0e0e000c000c, 0x2222222200000000, 0x4040404000400040], 4629771060563148864, 1012762419498057740, 4919131751848345668, 3)

def group2_0States : List Position := (readCodes 8 0x954554953553a51951a50950).map (stepNumber 0xeeeeeeee00cc00cc nodeState2)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group2_0 : verifiedNodes 0xeeeeeeee00cc00cc target 5 group2_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 11 [], .cut 0 [1026], .cut 4 [2080], .cut 3 [3074], .cut 0 [3074], .cut 2 [3073], .cut 0 [2050], .cut 11 []] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound2 : excluded 0xeeeeeeee00cc00cc target 6 nodeState2 :=
  joinSelected (ps := (group2_0States ++ [])) (codes := (readCodes 42 0xbae000000087c7a1c71c7ba7bb0ba7ba71c71c7c7abb0ba81d81c71c7000fc0bc00001c71c71d8fc01d70a31c71c7000bb0bb00001c71c70a3bb00a3)) (by decide) (by decide) (by decide +kernel) (verified_append group2_0 (show verifiedNodes 0xeeeeeeee00cc00cc target 5 [] from True.intro))

def group0_4States : List Position := (readCodes 4 0xd54954554f53).map (stepNumber 0xeeeeeeee00cc00cc nodeState0)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group0_4 : verifiedNodes 0xeeeeeeee00cc00cc target 6 group0_4States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 11 [], .cut 0 [], .cut 0 [], .cut 0 []] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound0 : excluded 0xeeeeeeee00cc00cc target 7 nodeState0 :=
  joinSelected (ps := (group0_0States ++ (group0_1States ++ (group0_2States ++ ([nodeState1] ++ (group0_3States ++ ([nodeState2] ++ (group0_4States ++ [])))))))) (codes := (readCodes 204 0x8630004d80004980000871c70870000870000870004d81c70c7000087864087000866000866000866864864000087000087000c7a1c71c7000ba7bb0ba7000ba71c71c7000c7abb0ba8000ba7864864000c7aa6c86c000c7a864864000ba7a6ca64000ba7087087000c7ababba3000c7a087087000ba7baba660001d81c71c7000000fc0bc00000001c71c70001d8fc01d70001d88641d8000a7ac74874000a7a8648640001d8c741d80001d8087087000a7a497097000a7a0870870001d8497487000a7aba7ba70001d8fb71d80001d8ba71d8000a7afb7bb70000e41c71c70000a3bb00a30000a31c71c70000e4bb00e30000000001e60001e80870870000a38660a30000a30870870001e88661e4000000000b870004b31d81d80000a3a7a0a30000a31d81d80004b3a7a4a3)) (by decide) (by decide) (by decide +kernel) (verified_append group0_0 (verified_append group0_1 (verified_append group0_2 (verified_append (show verifiedNodes 0xeeeeeeee00cc00cc target 6 [nodeState1] from ⟨nodeBound1, True.intro⟩) (verified_append group0_3 (verified_append (show verifiedNodes 0xeeeeeeee00cc00cc target 6 [nodeState2] from ⟨nodeBound2, True.intro⟩) (verified_append group0_4 (show verifiedNodes 0xeeeeeeee00cc00cc target 6 [] from True.intro))))))))

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
lemma result : LowU true 0xeeeeeeee00cc00cc target 8 :=
  certifiedStarts (mask := 0xaeecacec00c00040) (flip := true) (pts := points 0x40024202000c008c) (states := [[0xcc00cc, 0xeeee000000cc, 0xee00ee00cc00cc, 0xe0e0e0e000c000c, 0x2222222200000000, 0x4444444400440044]])
    (by decide +kernel) (by decide +kernel) ⟨nodeBound0, True.intro⟩

end Rowseeeeeeee00cc00cch8

lemma f_eeeeeeee00cc00cc_8 : LowU true 0xeeeeeeee00cc00cc target 8 := Rowseeeeeeee00cc00cch8.result

end SixInput128114
