import RowSlice0083

namespace SixInput128114
open SynthesisBounds TableRestriction

namespace Rowsc8c8fafac8c8c8c8h9
def group4_1States : List Position := (readCodes 12 0x953553752652552452751a51651251951551).map (stepNumber 0xc8c8fafac8c8c8c8 nodeState4)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group4_1 : verifiedNodes 0xc8c8fafac8c8c8c8 target 6 group4_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 1 [3074], .cut 16 [], .cut 1 [], .cut 1 [], .cut 1 [3074], .cut 1 [3074], .cut 2 [3], .cut 3 [], .cut 2 [2051], .cut 3 [], .cut 1 [1026], .cut 12 []] (by decide +kernel)

def nodeState6 : Position := ([0xc8c8c8c8, 0x323200000000, 0xfafa0000c8c8, 0xc800fa00c800c8, 0x4040505040404040, 0x48085a0a48084808], 5190497570749171720, 578723590317803528, 4611773980431368192, 1)

def group6_0States : List Position := (readCodes 4 0x754554b53853).map (stepNumber 0xc8c8fafac8c8c8c8 nodeState6)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group6_0 : verifiedNodes 0xc8c8fafac8c8c8c8 target 5 group6_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 10 [3073], .cut 12 [3170], .cut 1 [1025], .cut 1 []] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound6 : excluded 0xc8c8fafac8c8c8c8 target 6 nodeState6 :=
  joinSelected (ps := (group6_0States ++ [])) (codes := (readCodes 60 0x1c70001c72cf4d82cf2cf0000c71c74d80c70004d84d84dca6e4dc4dc4d8797000a6e7971d88660d878f4d878f78f86678f1d84d81d89278668668644d84d88648668649274d84d81e84d84d8b8f866b8fb8f4d8b8f1e88661e4)) (by decide) (by decide) (by decide +kernel) (verified_append group6_0 (show verifiedNodes 0xc8c8fafac8c8c8c8 target 5 [] from True.intro))

def group4_2States : List Position := (readCodes 6 0xb65765964564954554).map (stepNumber 0xc8c8fafac8c8c8c8 nodeState4)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group4_2 : verifiedNodes 0xc8c8fafac8c8c8c8 target 6 group4_2States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 18 [], .cut 16 [], .cut 13 [1026], .cut 13 [1026], .cut 17 [], .cut 1 [2]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound4 : excluded 0xc8c8fafac8c8c8c8 target 7 nodeState4 :=
  joinSelected (ps := (group4_0States ++ ([nodeState5] ++ (group4_1States ++ ([nodeState6] ++ (group4_2States ++ [])))))) (codes := (readCodes 48 0x3cf0000000c70000000000000007971d80001d878f00078f78f00078f1d80001d88640008640000000000000000008640008640e40000e4b8f000b8fb8f000b8f0e40000e4)) (by decide) (by decide) (by decide +kernel) (verified_append group4_0 (verified_append (show verifiedNodes 0xc8c8fafac8c8c8c8 target 6 [nodeState5] from ⟨nodeBound5, True.intro⟩) (verified_append group4_1 (verified_append (show verifiedNodes 0xc8c8fafac8c8c8c8 target 6 [nodeState6] from ⟨nodeBound6, True.intro⟩) (verified_append group4_2 (show verifiedNodes 0xc8c8fafac8c8c8c8 target 6 [] from True.intro))))))

def group0_4States : List Position := (readCodes 3 0xd54954554).map (stepNumber 0xc8c8fafac8c8c8c8 nodeState0)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group0_4 : verifiedNodes 0xc8c8fafac8c8c8c8 target 7 group0_4States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 13 [], .cut 13 [], .cut 13 []] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound0 : excluded 0xc8c8fafac8c8c8c8 target 8 nodeState0 :=
  joinSelected (ps := (group0_0States ++ ([nodeState1] ++ (group0_1States ++ ([nodeState2] ++ (group0_2States ++ ([nodeState3] ++ (group0_3States ++ ([nodeState4] ++ (group0_4States ++ [])))))))))) (codes := (readCodes 204 0xc70004dc1c71c70007973cf3c70007971c71c70004dc3cf1cf0007974d87970004dca6e4dc0004dc4d84d8000797a6e7970001d81c71c700078f7a078f00078f1c71c70001d87a01d700078f86678f0002dc4d80d80002dc8662dc00078f4d878f00078fba77870001d87977870001d8ba71d800078f79778f0008649268640009271c71c70009279269260008641c71c70009278668660008644d84d80008648668640009274d84d8000a6c00086c000864797797000864000864000a6c7977970000000008740000e41c71c7000b8f926b8f000b8f1c71c70000e4926fa0000b8f4d8b8f0000e48660e40000e44d84d8000b8f866b8f000b8f797b870000e4ba7b870000e4797797000b8fba7b8f0004f478f78f000b8f000b8f000b8f78f78f0004f40004e4000000000907)) (by decide) (by decide) (by decide +kernel) (verified_append group0_0 (verified_append (show verifiedNodes 0xc8c8fafac8c8c8c8 target 7 [nodeState1] from ⟨nodeBound1, True.intro⟩) (verified_append group0_1 (verified_append (show verifiedNodes 0xc8c8fafac8c8c8c8 target 7 [nodeState2] from ⟨nodeBound2, True.intro⟩) (verified_append group0_2 (verified_append (show verifiedNodes 0xc8c8fafac8c8c8c8 target 7 [nodeState3] from ⟨nodeBound3, True.intro⟩) (verified_append group0_3 (verified_append (show verifiedNodes 0xc8c8fafac8c8c8c8 target 7 [nodeState4] from ⟨nodeBound4, True.intro⟩) (verified_append group0_4 (show verifiedNodes 0xc8c8fafac8c8c8c8 target 7 [] from True.intro))))))))))

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
lemma result : LowU true 0xc8c8fafac8c8c8c8 target 9 :=
  certifiedStarts (mask := 0x88c8a8e888c04040) (flip := true) (pts := points 0x4000521240088888) (states := [[0xc8c8c8c8, 0x323200000000, 0xfafa0000c8c8, 0xc800fa00c800c8, 0x8080a0a08080808, 0x4040505040404040]])
    (by decide +kernel) (by decide +kernel) ⟨nodeBound0, True.intro⟩

end Rowsc8c8fafac8c8c8c8h9

lemma f_c8c8fafac8c8c8c8_9 : LowU true 0xc8c8fafac8c8c8c8 target 9 := Rowsc8c8fafac8c8c8c8h9.result

end SixInput128114
