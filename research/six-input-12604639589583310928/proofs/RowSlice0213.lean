import RowSlice0212

namespace SixInput128114
open SynthesisBounds TableRestriction

namespace Rows3333ffff0000c0c0h8

def floors : List (Nat × Nat) := [(0x3232fafa00000000,6), (0xc0c00000c0c0,4), (0x300cf000000c000,6), (0xf3f30000c0c0,6), (0xf0f00000c0c0,5), (0x2222ffff00000000,6), (0x3333555500000000,5)]
set_option maxRecDepth 65536 in
lemma ready : RootEleven.priceList target floors := ⟨f_3232fafa00000000_6,⟨f_c0c00000c0c0_4,⟨f_300cf000000c000_6,⟨f_f3f30000c0c0_6,⟨f_f0f00000c0c0_5,⟨f_2222ffff00000000_6,⟨f_3333555500000000_5,True.intro⟩⟩⟩⟩⟩⟩⟩
lemma floorAvailable : ∀ r ∈ floors, LowU true r.1 target r.2 := RootEleven.priceAt target floors ready
abbrev points := RootEleven.points
abbrev readCodes := RootEleven.readCodes
lemma validPoints : ptsMaskOK true false 0x3333ffff0000c0c0 target 0x1113531300008080 (points 0x2220acec00004040) = true := by decide +kernel
def nodeState0 : Position := ([0xc0c0, 0xcccc0000c0c0, 0xffff0000c0c0, 0x3300ff000000c0, 0x3030f0f00000000, 0x1111555500004040], 0, 0, 0, 0)

def group0_0States : List Position := (readCodes 3 0xf10b10710).map (stepNumber 0x3333ffff0000c0c0 nodeState0)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group0_0 : verifiedNodes 0x3333ffff0000c0c0 target 6 group0_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 0 [], .cut 1 [], .cut 1 []] (by decide +kernel)

def nodeState1 : Position := ([0xcccc0000c0c0, 0xffff00000000, 0x3300ff000000c0, 0x3030f0f00000000, 0x1111555500004040], 281470681743360, 49344, 281470681792704, 3)

def group1_0States : List Position := (readCodes 25 0xc41f31e31d31c31f21e21d21c21f40e40d40c40f30e30d30c30f20e20d20c20f10e10d10c10).map (stepNumber 0x3333ffff0000c0c0 nodeState1)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group1_0 : verifiedNodes 0x3333ffff0000c0c0 target 5 group1_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 1 [], .cut 2 [3172], .cut 2 [3172], .cut 3 [], .cut 2 [3172], .cut 2 [3172], .cut 2 [3172], .cut 2 [3172], .cut 3 [], .cut 2 [3172], .cut 2 [3172], .cut 2 [3172], .cut 1 [], .cut 1 [], .cut 1 [], .cut 1 [], .cut 2 [3172], .cut 2 [3172], .cut 2 [3172], .cut 2 [3172], .cut 3 [], .cut 2 [3172], .cut 4 [], .cut 2 [3172], .cut 5 []] (by decide +kernel)

def group1_1States : List Position := (readCodes 15 0xf43e43d43c43f42e42d42c42f32e32d32c32f41e41d41).map (stepNumber 0x3333ffff0000c0c0 nodeState1)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group1_1 : verifiedNodes 0x3333ffff0000c0c0 target 5 group1_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 5 [], .cut 6 [], .cut 5 [], .cut 2 [3172], .cut 2 [3172], .cut 2 [3172], .cut 2 [3172], .cut 2 [3172], .cut 2 [3172], .cut 2 [3172], .cut 2 [3172], .cut 4 [], .cut 4 [], .cut 4 [], .cut 4 []] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound1 : excluded 0x3333ffff0000c0c0 target 6 nodeState1 :=
  joinSelected (ps := (group1_0States ++ (group1_1States ++ []))) (codes := (readCodes 160 0x866e3a826000bab1c71c7000babe3abab0008661c71c7000c7a1c71c7000ba73cf3c7000ba71c71c7000c7a3cf1cf000ba7866ba3000c7ababba3000c7a866866000ba7baba660001e8926926000b8f1c71c7000b8f926b8f0001e81c71c7000b8f866b8f000a7ac761e4000a7a866866000b8fc76b8f000b8fba7b8f0001e8c7a1e80001e8ba7b87000b8fc7ab870008641c71c7000d07926d07000d071c71c7000864926824000d07babd07000823866823000823babc07000d07866c07000f0fba7f07000d07c7ad07000d07ba7d07000f0fc7ad0f000d07b8fd07000823a7a823000823b8f907000d07a7a907)) (by decide) (by decide) (by decide +kernel) (verified_append group1_0 (verified_append group1_1 (show verifiedNodes 0x3333ffff0000c0c0 target 5 [] from True.intro)))

def group0_1States : List Position := (readCodes 25 0xd41c41f31e31d31c31f21b21721f50e50d50c50d40940540f30730e30d30530c30f20b20720).map (stepNumber 0x3333ffff0000c0c0 nodeState0)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group0_1 : verifiedNodes 0x3333ffff0000c0c0 target 6 group0_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 0 [], .cut 3 [], .cut 3 [], .cut 2 [], .cut 0 [], .cut 2 [], .cut 2 [], .cut 2 [], .cut 2 [], .cut 0 [], .cut 4 [], .cut 4 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 1 [], .cut 3 [], .cut 3 [], .cut 2 [], .cut 2 [], .cut 2 [], .cut 2 [], .cut 3 [], .cut 2 []] (by decide +kernel)

def group0_2States : List Position := (readCodes 25 0xc43f52e52a52d52952c52f42b42e42d42c42842f32e32a32d32932c32f51e51d51c51f41e41).map (stepNumber 0x3333ffff0000c0c0 nodeState0)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group0_2 : verifiedNodes 0x3333ffff0000c0c0 target 6 group0_2States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 2 [], .cut 2 [], .cut 1 [], .cut 1 [], .cut 1 [], .cut 1 [], .cut 2 [], .cut 2 [], .cut 2 [], .cut 2 [], .cut 2 [], .cut 2 [], .cut 4 [], .cut 3 [], .cut 2 [], .cut 2 [], .cut 2 [], .cut 2 [], .cut 3 [], .cut 3 [], .cut 3 [], .cut 6 [], .cut 3 [], .cut 3 [], .cut 2 []] (by decide +kernel)

def group0_3States : List Position := (readCodes 11 0xf54e54d54c54f53e53d53c53f43e43d43).map (stepNumber 0x3333ffff0000c0c0 nodeState0)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group0_3 : verifiedNodes 0x3333ffff0000c0c0 target 6 group0_3States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 2 [], .cut 2 [], .cut 2 [], .cut 2 [], .cut 2 [], .cut 2 [], .cut 2 [], .cut 4 [], .cut 4 [], .cut 4 [], .cut 4 []] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound0 : excluded 0x3333ffff0000c0c0 target 7 nodeState0 :=
  joinSelected (ps := (group0_0States ++ ([nodeState1] ++ (group0_1States ++ (group0_2States ++ (group0_3States ++ [])))))) (codes := (readCodes 192 0x866e3a826000bab1c71c7000babe3abab0008661c71c7000c7a1c71c7000ba73cf3c7000ba71c71c7000c7a3cf1cf000ba7866ba3000c7ababba3000c7a866866000ba7baba66000a7a1c71c7000000d369360000001c71c7000a7ad36d26000000866866000a7ac76876000a7a866866000000c76c66000a7aba7ba7000000c7a87a000000ba7ba7000a7ac7aa7a0008641c71c70008239268230008231c71c7000864926824000927bab923000823866823000823bab823000927866866000a2bba7a23000823c7a823000823ba7823000a2bc7a82b000000000c230001e81c71c7000b8f926b8f000b8f1c71c70001e89269260000000001e4000b8f000b870001e8ba7b870001e80001e8000b8fba7b8f000000000000000000000907)) (by decide) (by decide) (by decide +kernel) (verified_append group0_0 (verified_append (show verifiedNodes 0x3333ffff0000c0c0 target 6 [nodeState1] from ⟨nodeBound1, True.intro⟩) (verified_append group0_1 (verified_append group0_2 (verified_append group0_3 (show verifiedNodes 0x3333ffff0000c0c0 target 6 [] from True.intro))))))

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
lemma result : LowU true 0x3333ffff0000c0c0 target 8 :=
  certifiedStarts (mask := 0x1113531300008080) (flip := false) (pts := points 0x2220acec00004040) (states := [[0xc0c0, 0xcccc0000c0c0, 0xffff0000c0c0, 0x3300ff000000c0, 0x3030f0f00000000, 0x1111555500004040]])
    (by decide +kernel) (by decide +kernel) ⟨nodeBound0, True.intro⟩

end Rows3333ffff0000c0c0h8

lemma f_3333ffff0000c0c0_8 : LowU true 0x3333ffff0000c0c0 target 8 := Rows3333ffff0000c0c0h8.result

end SixInput128114
