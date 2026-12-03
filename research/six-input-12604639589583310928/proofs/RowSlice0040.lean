import RowSlice0039

namespace SixInput128114
open SynthesisBounds TableRestriction

namespace Rowsfffff0f0ccccc0c0h10

def floors : List (Nat × Nat) := [(0xffff0000cccc0000,7), (0xcc00c000ccccc0c0,8), (0xccccc0c0,6), (0xfffff0f0cc00c000,8), (0xffff00f0cccc00c0,8), (0xcc00c000cc00c000,6), (0xfffff0f0c0c0c0c0,8), (0xc0cc0c00c0cc0c0,7), (0xfffff0f044444040,8), (0xc0c0c0c0,4), (0xc0ccc0c0c0ccc0c0,7), (0xfffff0f000cc00c0,8), (0x55ff50f044cc40c0,8), (0xff55f050cc44c040,8), (0xc8c8c0c0c8c8c0c0,7), (0xc4c4c0c0c4c4c0c0,7), (0xfafa0000c8c80000,6), (0x5f5f00004c4c0000,6), (0xaa00f0008800c0,6), (0xcccc00c0,5), (0xeeee0000cccc0000,6), (0x55550000cccc0000,6), (0x4444404044444040,5), (0x50f0000040c0,5), (0x7777000044440000,6), (0xf0f0f0f0c000c000,6), (0xffff000000000000,5), (0xffffc0c00000c0c0,7), (0xccc0c000ccc0c0,6), (0xf0500000c040,5), (0xc0f00000c0c0,5), (0xc0c00000c0c0,4), (0x4444c0c04444c0c0,6), (0x8888c0c08888c0c0,6), (0xf000f0c0c0c0c0,6), (0x30303030c0c0c0c0,6), (0x50505050c0c0c0c0,6), (0xccccc0c088888080,6), (0x5500f0004400c000,6)]
set_option maxRecDepth 65536 in
lemma ready : RootEleven.priceList target floors := ⟨f_ffff0000cccc0000_7,⟨f_cc00c000ccccc0c0_8,⟨f_ccccc0c0_6,⟨f_fffff0f0cc00c000_8,⟨f_ffff00f0cccc00c0_8,⟨f_cc00c000cc00c000_6,⟨f_fffff0f0c0c0c0c0_8,⟨f_c0cc0c00c0cc0c0_7,⟨f_fffff0f044444040_8,⟨f_c0c0c0c0_4,⟨f_c0ccc0c0c0ccc0c0_7,⟨f_fffff0f000cc00c0_8,⟨f_55ff50f044cc40c0_8,⟨f_ff55f050cc44c040_8,⟨f_c8c8c0c0c8c8c0c0_7,⟨f_c4c4c0c0c4c4c0c0_7,⟨f_fafa0000c8c80000_6,⟨f_5f5f00004c4c0000_6,⟨f_aa00f0008800c0_6,⟨f_cccc00c0_5,⟨f_eeee0000cccc0000_6,⟨f_55550000cccc0000_6,⟨f_4444404044444040_5,⟨f_50f0000040c0_5,⟨f_7777000044440000_6,⟨f_f0f0f0f0c000c000_6,⟨f_ffff000000000000_5,⟨f_ffffc0c00000c0c0_7,⟨f_ccc0c000ccc0c0_6,⟨f_f0500000c040_5,⟨f_c0f00000c0c0_5,⟨f_c0c00000c0c0_4,⟨f_4444c0c04444c0c0_6,⟨f_8888c0c08888c0c0_6,⟨f_f000f0c0c0c0c0_6,⟨f_30303030c0c0c0c0_6,⟨f_50505050c0c0c0c0_6,⟨f_ccccc0c088888080_6,⟨f_5500f0004400c000_6,True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
lemma floorAvailable : ∀ r ∈ floors, LowU true r.1 target r.2 := RootEleven.priceAt target floors ready
abbrev points := RootEleven.points
abbrev readCodes := RootEleven.readCodes
lemma validPoints : ptsMaskOK true true 0xfffff0f0ccccc0c0 target 0xaeeca0e088c04040 (points 0x51135010440c8080) = true := by decide +kernel
def nodeState0 : Position := ([0xccccc0c0, 0xf0f00000c0c0, 0xff00f000cc00c0, 0xf0f00000c0c0000, 0x3333303000000000, 0x5555505044444040], 0, 0, 0, 0)

def nodeState1 : Position := ([0xc0c0, 0xccccc0c0, 0xff00f000cc00c0, 0xf0f00000c0c0000, 0x3333303000000000, 0x5555505044444040], 49344, 3435970752, 264913582866624, 0)

def group1_0States : List Position := (readCodes 10 0x530f20720e20d20520c20f10b10710).map (stepNumber 0xfffff0f0ccccc0c0 nodeState1)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group1_0 : verifiedNodes 0xfffff0f0ccccc0c0 target 7 group1_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 0 [], .cut 1 [2148], .cut 2 [], .cut 3 [133], .cut 0 [], .cut 0 [], .cut 4 [133], .cut 0 [], .cut 5 [67], .cut 0 []] (by decide +kernel)

def nodeState2 : Position := ([0xccccc0c0, 0xff00f000cc00c0, 0xf0f00000c0c0000, 0xf0f00000c0cc0c0, 0x3333303000000000, 0x5555505044444040], 1085086035421741248, 49344, 1085086035421691904, 1)

def group2_0States : List Position := (readCodes 25 0xc50d40940540f30b30e30630d30c30830430030f20b20e20620d20c20820420f10e10d10c10).map (stepNumber 0xfffff0f0ccccc0c0 nodeState2)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group2_0 : verifiedNodes 0xfffff0f0ccccc0c0 target 6 group2_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 1 [100, 1088], .cut 1 [100, 1088], .cut 2 [1059], .cut 1 [100, 1088], .cut 6 [133, 1120], .cut 6 [133, 1120], .cut 6 [133, 1120], .cut 2 [1059], .cut 2 [1059], .cut 2 [1059], .cut 2 [1059], .cut 2 [1059], .cut 6 [133], .cut 6 [133], .cut 7 [3108], .cut 2 [1059], .cut 2 [1059], .cut 6 [2181], .cut 2 [1059], .cut 2 [1059], .cut 2 [1059], .cut 2 [1059], .cut 1 [100, 1088], .cut 1 [100, 1088], .cut 2 [1059]] (by decide +kernel)

def group2_1States : List Position := (readCodes 8 0xc31f21e21d21c21f50e50d50).map (stepNumber 0xfffff0f0ccccc0c0 nodeState2)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group2_1 : verifiedNodes 0xfffff0f0ccccc0c0 target 6 group2_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 2 [1059], .cut 8 [133, 1120], .cut 2 [1059], .cut 5 [67, 1088], .cut 9 [], .cut 5 [67, 1088], .cut 10 [100, 1088], .cut 5 [67, 1088]] (by decide +kernel)

def nodeState3 : Position := ([0xccccc0c0, 0xff00f000cc00c0, 0xf0f00000c0c0000, 0xf0f00000c0cc0c0, 0xfff00f00cccc0c0, 0x3333303000000000, 0x5555505044444040], 1152641060637032640, 71777149866737856, 1085086035421741248, 1)

def group3_0States : List Position := (readCodes 4 0x54342340040).map (stepNumber 0xfffff0f0ccccc0c0 nodeState3)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group3_0 : verifiedNodes 0xfffff0f0ccccc0c0 target 5 group3_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 11 [133, 1120], .cut 1 [100, 1088, 3174], .cut 5 [67, 1088], .cut 1 [100, 1088]] (by decide +kernel)

def nodeState4 : Position := ([0xccccc0c0, 0xff00f000cc00c0, 0xccc00c00cccc0c0, 0xf0f00000c0c0000, 0xf0f00000c0cc0c0, 0x5555505044444040], 922112848552575168, 1152641060637032640, 3689345502463131648, 2)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound4 : excluded 0xfffff0f0ccccc0c0 target 5 nodeState4 :=
  joinSelected (ps := []) (codes := (readCodes 20 0x1c77a01c77a078f78f1d8927487c334879277977974dcc7a9179174b3927)) (by decide) (by decide) (by decide +kernel) (show verifiedNodes 0xfffff0f0ccccc0c0 target 4 [] from True.intro)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound3 : excluded 0xfffff0f0ccccc0c0 target 6 nodeState3 :=
  joinSelected (ps := (group3_0States ++ ([nodeState4] ++ []))) (codes := (readCodes 46 0x9261c79261c71c77a01c77a09270009270001c77a01c71d71d8927c331d878f3dc1c74871c7487927c334870004971c73c71c71cf4dcc7a9274dc7971d84dc0004b34b3000)) (by decide) (by decide) (by decide +kernel) (verified_append group3_0 (verified_append (show verifiedNodes 0xfffff0f0ccccc0c0 target 5 [nodeState4] from ⟨nodeBound4, True.intro⟩) (show verifiedNodes 0xfffff0f0ccccc0c0 target 5 [] from True.intro)))

def group2_2States : List Position := (readCodes 1 0xe31).map (stepNumber 0xfffff0f0ccccc0c0 nodeState2)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group2_2 : verifiedNodes 0xfffff0f0ccccc0c0 target 6 group2_2States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 5 [67, 1088]] (by decide +kernel)

def nodeState5 : Position := ([0xccccc0c0, 0xff00f000cc00c0, 0xf0000000c00c000, 0xf0f00000c0c0000, 0xf0f00000c0cc0c0, 0x3333303000000000, 0x5555505044444040], 1080863910770294784, 71777149866737856, 1085086035421741248, 3)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound5 : excluded 0xfffff0f0ccccc0c0 target 6 nodeState5 :=
  joinSelected (ps := []) (codes := (readCodes 47 0x9261c79261c71c77a01c71d71d8927c331d83dc1c74871c7487927c334874973cf1c73cf1c7e3b927e3b92778f68f48768f4871c73cf1c73cf797e3b9277974dc4b36bb6bb4b3)) (by decide) (by decide) (by decide +kernel) (show verifiedNodes 0xfffff0f0ccccc0c0 target 5 [] from True.intro)

def group2_3States : List Position := (readCodes 7 0xe51d51c51f41e41d41c41).map (stepNumber 0xfffff0f0ccccc0c0 nodeState2)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group2_3 : verifiedNodes 0xfffff0f0ccccc0c0 target 6 group2_3States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 1 [100, 1088], .cut 1 [100, 1088], .cut 1 [100, 1088], .cut 1 [100, 1088], .cut 5 [67, 1088], .cut 12 [133, 1120], .cut 13 [133, 1120]] (by decide +kernel)

def nodeState6 : Position := ([0xccccc0c0, 0xff00f000cc00c0, 0xf0f00000c0c0000, 0xf0f00000c0cc0c0, 0x3333303000000000, 0x5500500044004000, 0x5555505044444040], 6124983455294963712, 71777149866737856, 6148909171917209664, 3)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound6 : excluded 0xfffff0f0ccccc0c0 target 6 nodeState6 :=
  joinSelected (ps := []) (codes := (readCodes 39 0x3cf9261c79261c7927e3be3b9271c778f1c71d71d878f78f1d878f927c3378f3dc1c74871c748768f68f487487927c334874977974b36bb6bb4b3)) (by decide) (by decide) (by decide +kernel) (show verifiedNodes 0xfffff0f0ccccc0c0 target 5 [] from True.intro)

def group2_4States : List Position := (readCodes 21 0xd53c53f43e43a43d43943c43f52e52d52c52f42e42a42d42942c42f32b32732).map (stepNumber 0xfffff0f0ccccc0c0 nodeState2)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group2_4 : verifiedNodes 0xfffff0f0ccccc0c0 target 6 group2_4States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 1 [100], .cut 1 [100, 1088], .cut 1 [100, 1088], .cut 1 [100, 1088], .cut 1 [100, 1088], .cut 1 [100, 1088], .cut 1 [100, 1088], .cut 1 [100, 1088], .cut 1 [100, 1088], .cut 14 [100, 1088], .cut 9 [], .cut 15 [100, 1088], .cut 9 [], .cut 1 [100, 1088], .cut 1 [100, 1088], .cut 1 [100, 1088], .cut 1 [100, 1088], .cut 1 [100, 1088], .cut 1 [100, 1088], .cut 16 [], .cut 17 []] (by decide +kernel)

def nodeState7 : Position := ([0xccccc0c0, 0xff00f000cc00c0, 0xa0a000008088080, 0xf0f00000c0c0000, 0xf0f00000c0cc0c0, 0x3333303000000000, 0x5555505044444040], 723390690281160832, 1085086035421741248, 6148909171917209664, 2)

def group7_0States : List Position := (readCodes 1 0x364).map (stepNumber 0xfffff0f0ccccc0c0 nodeState7)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group7_0 : verifiedNodes 0xfffff0f0ccccc0c0 target 5 group7_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 17 []] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound7 : excluded 0xfffff0f0ccccc0c0 target 6 nodeState7 :=
  joinSelected (ps := (group7_0States ++ [])) (codes := (readCodes 23 0x9267a09267a00001c7c74927c749271d83dc4873dc4877974dc4dc7974b34f44f44b3)) (by decide) (by decide) (by decide +kernel) (verified_append group7_0 (show verifiedNodes 0xfffff0f0ccccc0c0 target 5 [] from True.intro))

def nodeState8 : Position := ([0xccccc0c0, 0xff00f000cc00c0, 0xf0f00000c0c0000, 0xf0f00000c0cc0c0, 0x3333303000000000, 0x5050505040400000, 0x5555505044444040], 5787213826776629248, 1085086035421741248, 6148909171917209664, 3)

def group8_0States : List Position := (readCodes 3 0x152250150).map (stepNumber 0xfffff0f0ccccc0c0 nodeState8)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group8_0 : verifiedNodes 0xfffff0f0ccccc0c0 target 5 group8_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 2 [1059], .cut 7 [3108], .cut 0 [1026]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound8 : excluded 0xfffff0f0ccccc0c0 target 6 nodeState8 :=
  joinSelected (ps := (group8_0States ++ [])) (codes := (readCodes 19 0x7a0c341c79271c7c33927927c3378f0004dc7977974dc4b30000004b3)) (by decide) (by decide) (by decide +kernel) (verified_append group8_0 (show verifiedNodes 0xfffff0f0ccccc0c0 target 5 [] from True.intro))

def group2_5States : List Position := (readCodes 4 0xf54e54d54c54).map (stepNumber 0xfffff0f0ccccc0c0 nodeState2)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group2_5 : verifiedNodes 0xfffff0f0ccccc0c0 target 6 group2_5States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 1 [100, 1088], .cut 1 [100, 1088], .cut 1 [100, 1088], .cut 1 [100, 1088]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound2 : excluded 0xfffff0f0ccccc0c0 target 7 nodeState2 :=
  joinSelected (ps := (group2_0States ++ (group2_1States ++ ([nodeState3] ++ (group2_2States ++ ([nodeState5] ++ (group2_3States ++ ([nodeState6] ++ (group2_4States ++ ([nodeState7] ++ ([nodeState8] ++ (group2_5States ++ [])))))))))))) (codes := (readCodes 216 0xc749269260009271c71c7000927926926000c741c71c70001d81c71c700078f7a078f00078f1c71c70001d87a01d700078fc3378f000000927927000000c33c3300078f92778f0003dc69c3dc0004871c71c700048769c4870003dc1c71c7000487c33487000000927927000000c33c330004879274870000000004970004dc1c71c70007973cf3c70007971c71c70004dc3cf1cf000797927797000c7ae3bc7a000c7a927927000797e3b7970007971d87870004dc78f7870004dc1d81d800079778f78f0007974874870004dc68f48f0004dc48748700079768f6870004f41c71c70004b39269260004b31c71c70004f4926ba000000000091700000078f78f0004b3000b8f0004b378f78f0000000000000000004874870004b30004b30004b34874870000000001f40006bb7977970004b3ba7b970004b37977970006bbba77a7)) (by decide) (by decide) (by decide +kernel) (verified_append group2_0 (verified_append group2_1 (verified_append (show verifiedNodes 0xfffff0f0ccccc0c0 target 6 [nodeState3] from ⟨nodeBound3, True.intro⟩) (verified_append group2_2 (verified_append (show verifiedNodes 0xfffff0f0ccccc0c0 target 6 [nodeState5] from ⟨nodeBound5, True.intro⟩) (verified_append group2_3 (verified_append (show verifiedNodes 0xfffff0f0ccccc0c0 target 6 [nodeState6] from ⟨nodeBound6, True.intro⟩) (verified_append group2_4 (verified_append (show verifiedNodes 0xfffff0f0ccccc0c0 target 6 [nodeState7] from ⟨nodeBound7, True.intro⟩) (verified_append (show verifiedNodes 0xfffff0f0ccccc0c0 target 6 [nodeState8] from ⟨nodeBound8, True.intro⟩) (verified_append group2_5 (show verifiedNodes 0xfffff0f0ccccc0c0 target 6 [] from True.intro))))))))))))

end Rowsfffff0f0ccccc0c0h10

end SixInput128114
