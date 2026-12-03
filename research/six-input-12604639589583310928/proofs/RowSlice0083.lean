import RowSlice0082

namespace SixInput128114
open SynthesisBounds TableRestriction

namespace Rowsc8c8fafac8c8c8c8h9

def floors : List (Nat × Nat) := [(0xc8c8c8c8,6), (0xc8c8c0c0c8c8c0c0,7), (0xc8c8c800c8c8c800,7), (0xc8c8c800c8c8c8,6), (0x808c8c80808c8c8,6), (0xf0f00000c0c0,5), (0xc8c80000,3), (0xc8c80000c8c8,4), (0xc8c84040c8c84040,6), (0x8888c8c88888c8c8,6), (0xc0c0c0c0c0c0c0c0,5), (0xfa500000c840,6), (0x50fa000040c8,6), (0x4848484848484848,6), (0x5a5a00004848,5), (0xc000f000c000c000,4), (0x8800aa00880088,4), (0xfa000000c800,5), (0xc000f000c000c0,4)]
set_option maxRecDepth 65536 in
lemma ready : RootEleven.priceList target floors := ⟨f_c8c8c8c8_6,⟨f_c8c8c0c0c8c8c0c0_7,⟨f_c8c8c800c8c8c800_7,⟨f_c8c8c800c8c8c8_6,⟨f_808c8c80808c8c8_6,⟨f_f0f00000c0c0_5,⟨f_c8c80000_3,⟨f_c8c80000c8c8_4,⟨f_c8c84040c8c84040_6,⟨f_8888c8c88888c8c8_6,⟨f_c0c0c0c0c0c0c0c0_5,⟨f_fa500000c840_6,⟨f_50fa000040c8_6,⟨f_4848484848484848_6,⟨f_5a5a00004848_5,⟨f_c000f000c000c000_4,⟨f_8800aa00880088_4,⟨f_fa000000c800_5,⟨f_c000f000c000c0_4,True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
lemma floorAvailable : ∀ r ∈ floors, LowU true r.1 target r.2 := RootEleven.priceAt target floors ready
abbrev points := RootEleven.points
abbrev readCodes := RootEleven.readCodes
lemma validPoints : ptsMaskOK true true 0xc8c8fafac8c8c8c8 target 0x88c8a8e888c04040 (points 0x4000521240088888) = true := by decide +kernel
def nodeState0 : Position := ([0xc8c8c8c8, 0x323200000000, 0xfafa0000c8c8, 0xc800fa00c800c8, 0x8080a0a08080808, 0x4040505040404040], 0, 0, 0, 0)

def group0_0States : List Position := (readCodes 22 0x721f50e50d50c50f40e40d40c40f30e30d30c30f20e20620d20c20420d10910510).map (stepNumber 0xc8c8fafac8c8c8c8 nodeState0)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group0_0 : verifiedNodes 0xc8c8fafac8c8c8c8 target 7 group0_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 0 [], .cut 1 [], .cut 1 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 1 []] (by decide +kernel)

def nodeState1 : Position := ([0xc8c8c8c8, 0xc8c80000c8c8, 0xfafa0000c8c8, 0xc800fa00c800c8, 0x8080a0a08080808, 0x4040505040404040], 220761319065800, 55190329753600, 275951648819400, 3)

def group1_0States : List Position := (readCodes 25 0xd32c32f51e51d51c51f41741e41d41541c41f31e31d31c31f21b21721f10710e10d10510c10).map (stepNumber 0xc8c8fafac8c8c8c8 nodeState1)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group1_0 : verifiedNodes 0xc8c8fafac8c8c8c8 target 6 group1_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 0 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 1 [], .cut 1 [], .cut 1 [], .cut 2 [], .cut 3 [], .cut 2 [], .cut 2 [], .cut 1 [], .cut 4 [], .cut 5 [], .cut 1 [], .cut 1 [], .cut 1 [], .cut 6 [], .cut 7 [], .cut 8 [], .cut 9 [], .cut 2 [], .cut 3 []] (by decide +kernel)

def group1_1States : List Position := (readCodes 21 0xd54954554f53e53d53c53f43e43d43c43f52e52d52c52f42e42d42c42f32e32).map (stepNumber 0xc8c8fafac8c8c8c8 nodeState1)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group1_1 : verifiedNodes 0xc8c8fafac8c8c8c8 target 6 group1_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 2 [], .cut 2 [], .cut 1 [], .cut 5 [], .cut 1 [], .cut 1 [], .cut 5 [], .cut 5 [], .cut 5 [], .cut 5 [], .cut 10 [], .cut 5 [], .cut 5 [], .cut 10 [], .cut 11 [], .cut 11 [], .cut 11 [], .cut 12 [], .cut 5 [], .cut 13 [], .cut 5 []] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound1 : excluded 0xc8c8fafac8c8c8c8 target 7 nodeState1 :=
  joinSelected (ps := (group1_0States ++ (group1_1States ++ []))) (codes := (readCodes 152 0xc70004dc1c71c70007973cf3c70007971c71c70004dc3cf1cf0007974d87970004dca6e4dc0004dc4d84d8000797a6e7970008741c71c70009377a07a00009371c71c70008747a07a00009378668660008744d84d80008748668660009374d84d8000a7cba7ba7000874797797000874ba7ba7000a7c7977970008641c71c70009277a07a00009271c71c70008647a07a00009270009270008644d84d80008640008640009274d84d8000a6cba7a64000864797797000864ba7864000a6c79779700000000078f0004f4000907000b8f864907000b8f000b8f0004f4864864)) (by decide) (by decide) (by decide +kernel) (verified_append group1_0 (verified_append group1_1 (show verifiedNodes 0xc8c8fafac8c8c8c8 target 6 [] from True.intro)))

def group0_1States : List Position := (readCodes 23 0xf42e42d42c42f32e32d32c32f51e51d51c51f41e41d41c41f31731e31d31531c31f21).map (stepNumber 0xc8c8fafac8c8c8c8 nodeState0)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group0_1 : verifiedNodes 0xc8c8fafac8c8c8c8 target 7 group0_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 1 [], .cut 1 [], .cut 1 [], .cut 1 [], .cut 1 [], .cut 1 [], .cut 1 [], .cut 1 [], .cut 1 [], .cut 1 [], .cut 1 [], .cut 1 [], .cut 1 [], .cut 1 [], .cut 1 [], .cut 2 [], .cut 3 [], .cut 2 [], .cut 2 [], .cut 1 [], .cut 5 [], .cut 1 [], .cut 1 []] (by decide +kernel)

def nodeState2 : Position := ([0xc8c8c8c8, 0x323200000000, 0x505000004040, 0xfafa0000c8c8, 0xc800fa00c800c8, 0x8080a0a08080808, 0x4040505040404040], 88304527622208, 275951648819400, 4629788722542428224, 0)

def group2_0States : List Position := (readCodes 25 0x764564763a63963563b62762952552152b42a42942842b32732721621521421720620520420).map (stepNumber 0xc8c8fafac8c8c8c8 nodeState2)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group2_0 : verifiedNodes 0xc8c8fafac8c8c8c8 target 6 group2_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 0 [3], .cut 0 [], .cut 0 [3], .cut 0 [], .cut 1 [], .cut 1 [3], .cut 1 [], .cut 1 [3], .cut 8 [], .cut 1 [2051], .cut 2 [], .cut 11 [], .cut 2 [3], .cut 2 [], .cut 14 [], .cut 6 [], .cut 5 [], .cut 5 [], .cut 1 [3075], .cut 5 [], .cut 5 [], .cut 8 [], .cut 5 [], .cut 11 [], .cut 12 []] (by decide +kernel)

def group2_1States : List Position := (readCodes 2 0x965565).map (stepNumber 0xc8c8fafac8c8c8c8 nodeState2)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group2_1 : verifiedNodes 0xc8c8fafac8c8c8c8 target 6 group2_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 5 [], .cut 13 [2051]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound2 : excluded 0xc8c8fafac8c8c8c8 target 7 nodeState2 :=
  joinSelected (ps := (group2_0States ++ (group2_1States ++ []))) (codes := (readCodes 81 0x4d74dc0004dc7977a07977970007974dc7a07987974d87974dca6e4dc4dc4d84d8797a6e7971d80001d80007a07a00000001d70000001c7000000000000ba7ba7000797797000ba7ba700079779700000078f8640008649270009279270009278640008640e40000e4b8f000b8fb8f000b8f0e40000e4)) (by decide) (by decide) (by decide +kernel) (verified_append group2_0 (verified_append group2_1 (show verifiedNodes 0xc8c8fafac8c8c8c8 target 6 [] from True.intro)))

def group0_2States : List Position := (readCodes 4 0xc43f52e52d52).map (stepNumber 0xc8c8fafac8c8c8c8 nodeState0)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group0_2 : verifiedNodes 0xc8c8fafac8c8c8c8 target 7 group0_2States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 5 [], .cut 8 [], .cut 5 [], .cut 10 []] (by decide +kernel)

def nodeState3 : Position := ([0xc8c8c8c8, 0x323200000000, 0xfafa0000c8c8, 0xc800fa00c800c8, 0x8080a0a08080808, 0x8c80afa08c808c8, 0x4040505040404040], 632767816650983624, 56296069097062600, 578723590317803528, 1)

def group3_0States : List Position := (readCodes 25 0x564b54754a63963b53753b43643752652552452b51751351651551851451051750650550450).map (stepNumber 0xc8c8fafac8c8c8c8 nodeState3)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group3_0 : verifiedNodes 0xc8c8fafac8c8c8c8 target 6 group3_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 0 [1058], .cut 0 [], .cut 0 [1058], .cut 0 [], .cut 1 [], .cut 1 [], .cut 1 [1058], .cut 1 [1058], .cut 1 [], .cut 15 [], .cut 1 [1058], .cut 16 [], .cut 1 [67], .cut 3 [], .cut 1 [2115], .cut 3 [], .cut 17 [], .cut 10 [], .cut 1 [3106], .cut 10 [], .cut 12 [], .cut 11 [1091], .cut 1 [2082], .cut 17 [], .cut 10 []] (by decide +kernel)

def group3_1States : List Position := (readCodes 5 0xb65a65965865964).map (stepNumber 0xc8c8fafac8c8c8c8 nodeState3)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group3_1 : verifiedNodes 0xc8c8fafac8c8c8c8 target 6 group3_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 13 [1026], .cut 1 [2], .cut 12 [], .cut 11 [], .cut 1 [3074]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound3 : excluded 0xc8c8fafac8c8c8c8 target 7 nodeState3 :=
  joinSelected (ps := (group3_0States ++ (group3_1States ++ []))) (codes := (readCodes 75 0x1c71c70003cf3cf0001c71c70003cf3cf0000000c7000000a6e4dc1c71c70003cf3cf0001c71c74dc3cf3cf0000007970004d84d84dc0004dc78f00078f1d80001d81d80001d878f00078f000000000864000864864000864000000000b8f000b8f0e40000e40e40000e4b8f000b8f)) (by decide) (by decide) (by decide +kernel) (verified_append group3_0 (verified_append group3_1 (show verifiedNodes 0xc8c8fafac8c8c8c8 target 6 [] from True.intro)))

def group0_3States : List Position := (readCodes 5 0xe53d53c53f43e43).map (stepNumber 0xc8c8fafac8c8c8c8 nodeState0)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group0_3 : verifiedNodes 0xc8c8fafac8c8c8c8 target 7 group0_3States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 17 [], .cut 10 [], .cut 17 [], .cut 12 [], .cut 11 []] (by decide +kernel)

def nodeState4 : Position := ([0xc8c8c8c8, 0x323200000000, 0xfafa0000c8c8, 0xc800fa00c800c8, 0x8080a0a08080808, 0x4000500040004000, 0x4040505040404040], 4611773980431368192, 56296069097062600, 4629788722542428224, 3)

def group4_0States : List Position := (readCodes 5 0x451750650550450).map (stepNumber 0xc8c8fafac8c8c8c8 nodeState4)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group4_0 : verifiedNodes 0xc8c8fafac8c8c8c8 target 6 group4_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 0 [3074], .cut 0 [], .cut 0 [3074], .cut 0 [], .cut 1 []] (by decide +kernel)

def nodeState5 : Position := ([0xc8c8c8c8, 0xfafa0000c8c8, 0xc800fa00c800c8, 0x8080a0a08080808, 0x4000723240004000, 0x4040505040404040], 4611811578575077376, 55190329753600, 4611773980431368192, 1)

def group5_0States : List Position := (readCodes 16 0x953553a52952a42942b32832651451641441721521740540).map (stepNumber 0xc8c8fafac8c8c8c8 nodeState5)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group5_0 : verifiedNodes 0xc8c8fafac8c8c8c8 target 5 group5_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 0 [], .cut 0 [], .cut 3 [2], .cut 2 [3074], .cut 2 [3], .cut 2 [2051], .cut 12 [2083], .cut 12 [2083], .cut 10 [3073], .cut 10 [3073], .cut 12 [2083], .cut 1 [3074], .cut 12 [2083], .cut 11 [3075, 1026], .cut 13 [1026], .cut 13 [1026]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound5 : excluded 0xc8c8fafac8c8c8c8 target 6 nodeState5 :=
  joinSelected (ps := (group5_0States ++ [])) (codes := (readCodes 123 0x8649263cf9271c71c79279269268641c71c70000000c74d88644d88669278668668648644d89274d84dc1c71c7000b2e3c70001c71c74dcb2e4dc4dc8644dc000a6c86c0008647974dca6c7970004d84d84dca6e4dc4dc4d84d8000a6ea661d81c71c778f00078f78f1c71c71d80001d71d88641d878f00078f78f86478f1d80001d878f86678f2dc4d80d82dc8662dc78f4d878f78f00078f1d84dc1d81d80001d878f4dc78f0e40000e4b0f864b0fb0f0009070e4864907)) (by decide) (by decide) (by decide +kernel) (verified_append group5_0 (show verifiedNodes 0xc8c8fafac8c8c8c8 target 5 [] from True.intro))

end Rowsc8c8fafac8c8c8c8h9

end SixInput128114
