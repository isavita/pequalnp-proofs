import RowSlice0143

namespace SixInput128114
open SynthesisBounds TableRestriction

namespace Rowscccc8888cccc8888h7

def floors : List (Nat × Nat) := [(0x44440000cccc0000,5), (0xcc448800cc448800,6), (0xcc888888cc888888,6), (0xcc000000cccc0000,5), (0x4444000000440000,3), (0xcccc0000,3), (0xcc0088000c000800,4), (0x4444000088888888,6), (0x444400004c4c0808,6), (0xc4008000c4008000,4), (0xc8c80808c8c80808,5)]
set_option maxRecDepth 65536 in
lemma ready : RootEleven.priceList target floors := ⟨f_44440000cccc0000_5,⟨f_cc448800cc448800_6,⟨f_cc888888cc888888_6,⟨f_cc000000cccc0000_5,⟨f_4444000000440000_3,⟨f_cccc0000_3,⟨f_cc0088000c000800_4,⟨f_4444000088888888_6,⟨f_444400004c4c0808_6,⟨f_c4008000c4008000_4,⟨f_c8c80808c8c80808_5,True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
lemma floorAvailable : ∀ r ∈ floors, LowU true r.1 target r.2 := RootEleven.priceAt target floors ready
abbrev points := RootEleven.points
abbrev readCodes := RootEleven.readCodes
lemma validPoints : ptsMaskOK true true 0xcccc8888cccc8888 target 0x8ccc888888c00000 (points 0x40000000440c8888) = true := by decide +kernel
def nodeState0 : Position := ([0xcccc8888, 0x888800008888, 0xcc008800cc0088, 0xc0c08080c0c0808, 0x4444000044440000], 0, 0, 0, 0)

def group0_0States : List Position := (readCodes 3 0xd10c10410).map (stepNumber 0xcccc8888cccc8888 nodeState0)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group0_0 : verifiedNodes 0xcccc8888cccc8888 target 5 group0_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 0 [], .cut 0 [], .cut 0 []] (by decide +kernel)

def nodeState1 : Position := ([0xcccc0000, 0xcccc8888, 0xcc008800cc0088, 0xc0c08080c0c0808, 0x4444000044440000], 3435921408, 3435956360, 150117696964744, 2)

def group1_0States : List Position := (readCodes 8 0x742542a41941a40940b10710).map (stepNumber 0xcccc8888cccc8888 nodeState1)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group1_0 : verifiedNodes 0xcccc8888cccc8888 target 4 group1_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 0 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 1 [2148], .cut 2 [2148]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound1 : excluded 0xcccc8888cccc8888 target 5 nodeState1 :=
  joinSelected (ps := (group1_0States ++ [])) (codes := (readCodes 111 0x4d869c4984977a049749769c4974d87a04d74dc00049c79769c7977970007974dc69c7987974974974dcfbb4dc4dc497497797fbb6970e469c69c000fb0fb000069c69c0e4fb00e41e84974970e4fbb0e40e44974971e8fbb1e42ec7977970e4fb70e40e47977972ecfb72e41d869c1d7000fb01d700069c69c1d8fb01d81d84974972dcfbb2dc2dc4974971d8fbb0d82dc7977971d8fb71d81d87977972dcfb70dc0000004e4)) (by decide) (by decide) (by decide +kernel) (verified_append group1_0 (show verifiedNodes 0xcccc8888cccc8888 target 4 [] from True.intro))

def group0_1States : List Position := (readCodes 6 0xf20e20d20c20f10e10).map (stepNumber 0xcccc8888cccc8888 nodeState0)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group0_1 : verifiedNodes 0xcccc8888cccc8888 target 5 group0_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 0 [], .cut 0 [], .cut 3 [], .cut 3 [], .cut 4 [], .cut 3 []] (by decide +kernel)

def nodeState2 : Position := ([0xc0c0808, 0xcccc8888, 0x888800008888, 0xcc008800cc0088, 0xc0c08080c0c0808, 0x4444000044440000], 202115080, 3435956360, 868077658830538760, 0)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound2 : excluded 0xcccc8888cccc8888 target 5 nodeState2 :=
  joinSelected (ps := []) (codes := (readCodes 42 0x69c7a069c7a049c7977977987974dc4dc7971d71d82dc2dc1d80dc7971d879769c7c069cfa01e8fbb1e469c7a069c7a04974dc7974dc7972dc1d82dc1d80e4)) (by decide) (by decide) (by decide +kernel) (show verifiedNodes 0xcccc8888cccc8888 target 4 [] from True.intro)

def group0_2States : List Position := (readCodes 20 0x541f31731e31d31531c31f21721e21d21521c21f40e40d40c40f30e30d30).map (stepNumber 0xcccc8888cccc8888 nodeState0)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group0_2 : verifiedNodes 0xcccc8888cccc8888 target 5 group0_2States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 5 [], .cut 6 [], .cut 5 [], .cut 7 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 0 []] (by decide +kernel)

def nodeState3 : Position := ([0xcccc8888, 0xcc008800cc0088, 0xc0c08080c0c0808, 0x4444000044440000, 0x4444888844448888], 4919206811837696136, 150117696964744, 4919056694140731392, 1)

def group3_0States : List Position := (readCodes 6 0xb43743732532640440).map (stepNumber 0xcccc8888cccc8888 nodeState3)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group3_0 : verifiedNodes 0xcccc8888cccc8888 target 4 group3_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 7 [], .cut 0 [], .cut 8 [3075], .cut 8 [3075], .cut 0 [], .cut 0 []] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound3 : excluded 0xcccc8888cccc8888 target 5 nodeState3 :=
  joinSelected (ps := (group3_0States ++ [])) (codes := (readCodes 75 0x69c4d82dc0d84971d84974972dc4974d81d81d84d80004d84971d71d74970000d74d81d70d74dc1d81d87972dc7977971d87974dc2dc3d84dc1d71d7797fb03d77971d71d74dcfb04dc7974974974dcfbb4dc4dc497497797fbb6974f41d81d80e40000e40e41d81d84f40004e4)) (by decide) (by decide) (by decide +kernel) (verified_append group3_0 (show verifiedNodes 0xcccc8888cccc8888 target 4 [] from True.intro))

def group0_3States : List Position := (readCodes 2 0xc32d41).map (stepNumber 0xcccc8888cccc8888 nodeState0)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group0_3 : verifiedNodes 0xcccc8888cccc8888 target 5 group0_3States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 0 [], .cut 9 []] (by decide +kernel)

def nodeState4 : Position := ([0xcccc8888, 0x888800008888, 0xcc008800cc0088, 0xc0c08080c0c0808, 0xccc08880ccc0888, 0x4444000044440000], 922121404127381640, 57421479377895560, 868077658830538760, 1)

def group4_0States : List Position := (readCodes 1 0x152).map (stepNumber 0xcccc8888cccc8888 nodeState4)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group4_0 : verifiedNodes 0xcccc8888cccc8888 target 4 group4_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 1 [1058]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound4 : excluded 0xcccc8888cccc8888 target 5 nodeState4 :=
  joinSelected (ps := (group4_0States ++ [])) (codes := (readCodes 24 0x69c7a069c7a04984974974d7fbb49c49c0004dc7974974dc3e01d81d83e03f00e40e43f0)) (by decide) (by decide) (by decide +kernel) (verified_append group4_0 (show verifiedNodes 0xcccc8888cccc8888 target 4 [] from True.intro))

def group0_4States : List Position := (readCodes 1 0xe32).map (stepNumber 0xcccc8888cccc8888 nodeState0)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group0_4 : verifiedNodes 0xcccc8888cccc8888 target 5 group0_4States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 9 []] (by decide +kernel)

def nodeState5 : Position := ([0xcccc8888, 0x888800008888, 0xcc008800cc0088, 0xc0008000c000800, 0xc0c08080c0c0808, 0x4444000044440000], 864699924749486080, 57421479377895560, 868077658830538760, 3)

def group5_0States : List Position := (readCodes 1 0x352).map (stepNumber 0xcccc8888cccc8888 nodeState5)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group5_0 : verifiedNodes 0xcccc8888cccc8888 target 4 group5_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 2 [3106]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound5 : excluded 0xcccc8888cccc8888 target 5 nodeState5 :=
  joinSelected (ps := (group5_0States ++ [])) (codes := (readCodes 22 0x4984974974d769c7a069c7a0fbb0007977977984dc1d82dc2dc1d80e42ec2ec0e4)) (by decide) (by decide) (by decide +kernel) (verified_append group5_0 (show verifiedNodes 0xcccc8888cccc8888 target 4 [] from True.intro))

def group0_5States : List Position := (readCodes 10 0xf43e43d43c43f42742e42d42542c42).map (stepNumber 0xcccc8888cccc8888 nodeState0)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group0_5 : verifiedNodes 0xcccc8888cccc8888 target 5 group0_5States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 1 [], .cut 1 [], .cut 1 [], .cut 1 [], .cut 2 [], .cut 2 [], .cut 10 [], .cut 8 [], .cut 8 [], .cut 8 []] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound0 : excluded 0xcccc8888cccc8888 target 6 nodeState0 :=
  joinSelected (ps := (group0_0States ++ ([nodeState1] ++ (group0_1States ++ ([nodeState2] ++ (group0_2States ++ ([nodeState3] ++ (group0_3States ++ ([nodeState4] ++ (group0_4States ++ ([nodeState5] ++ (group0_5States ++ [])))))))))))) (codes := (readCodes 148 0x4d869c4980004977a049700049769c4970004d87a04d70004dc00049c00079769c7970007970007970004dc69c7980007974974970004dcfbb4dc0004dc497497000797fbb6970000000001d70001d80000d80002dc4974970002dc0002dc0001d84974970002dc0000dc0001d87977970001d80001d80002dc7977970000e469c69c0004b3fc04b30004b369c69c0000e4fc0fa00001e84974970000e4fbb0e40000e44974970001e8fbb1e40002ec7977970000e4fb7f970000e47977970002ecfb72e40004b31d81d80000e40000e40000e41d81d80004b30004e4)) (by decide) (by decide) (by decide +kernel) (verified_append group0_0 (verified_append (show verifiedNodes 0xcccc8888cccc8888 target 5 [nodeState1] from ⟨nodeBound1, True.intro⟩) (verified_append group0_1 (verified_append (show verifiedNodes 0xcccc8888cccc8888 target 5 [nodeState2] from ⟨nodeBound2, True.intro⟩) (verified_append group0_2 (verified_append (show verifiedNodes 0xcccc8888cccc8888 target 5 [nodeState3] from ⟨nodeBound3, True.intro⟩) (verified_append group0_3 (verified_append (show verifiedNodes 0xcccc8888cccc8888 target 5 [nodeState4] from ⟨nodeBound4, True.intro⟩) (verified_append group0_4 (verified_append (show verifiedNodes 0xcccc8888cccc8888 target 5 [nodeState5] from ⟨nodeBound5, True.intro⟩) (verified_append group0_5 (show verifiedNodes 0xcccc8888cccc8888 target 5 [] from True.intro))))))))))))

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
lemma result : LowU true 0xcccc8888cccc8888 target 7 :=
  certifiedStarts (mask := 0x8ccc888888c00000) (flip := true) (pts := points 0x40000000440c8888) (states := [[0xcccc8888, 0x888800008888, 0xcc008800cc0088, 0xc0c08080c0c0808, 0x4444000044440000]])
    (by decide +kernel) (by decide +kernel) ⟨nodeBound0, True.intro⟩

end Rowscccc8888cccc8888h7

lemma f_cccc8888cccc8888_7 : LowU true 0xcccc8888cccc8888 target 7 := Rowscccc8888cccc8888h7.result

end SixInput128114
