import RowSlice0068

namespace SixInput128114
open SynthesisBounds TableRestriction

namespace Rowsf2f2f2f2c0c0c0c0h8

def floors : List (Nat × Nat) := [(0xf0f00000c0c0,5), (0xf0f0c0c0c0c0,6), (0x50505050c000c000,6), (0xf000f0c0c0c0c0,6), (0xc0c0c000c0c0c000,5), (0xc0c0c000c0c0c0,5), (0xc0c0c0c0,4), (0xc0c0c0c0c0c0c0c0,5), (0x8080c0c08080c0c0,5), (0x4040c0c04040c0c0,5), (0xc000c000c000c000,4), (0x80808080c0c0c0c0,5), (0x50f050f040c040c0,6), (0xe2e2e2e2c0c0c0c0,7)]
set_option maxRecDepth 65536 in
lemma ready : RootEleven.priceList target floors := ⟨f_f0f00000c0c0_5,⟨f_f0f0c0c0c0c0_6,⟨f_50505050c000c000_6,⟨f_f000f0c0c0c0c0_6,⟨f_c0c0c000c0c0c000_5,⟨f_c0c0c000c0c0c0_5,⟨f_c0c0c0c0_4,⟨f_c0c0c0c0c0c0c0c0_5,⟨f_8080c0c08080c0c0_5,⟨f_4040c0c04040c0c0_5,⟨f_c000c000c000c000_4,⟨f_80808080c0c0c0c0_5,⟨f_50f050f040c040c0_6,⟨f_e2e2e2e2c0c0c0c0_7,True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
lemma floorAvailable : ∀ r ∈ floors, LowU true r.1 target r.2 := RootEleven.priceAt target floors ready
abbrev points := RootEleven.points
abbrev readCodes := RootEleven.readCodes
lemma validPoints : ptsMaskOK true true 0xf2f2f2f2c0c0c0c0 target 0xa2e0a0e080c04040 (points 0x5012521240008080) = true := by decide +kernel
def nodeState0 : Position := ([0xc0c0c0c0, 0xf2f20000c0c0, 0xf200f200c000c0, 0x202020200000000, 0x3232323200000000, 0x5050505040404040], 0, 0, 0, 0)

def group0_0States : List Position := (readCodes 10 0xf20e20d20c20f10b10e10d10c10810).map (stepNumber 0xf2f2f2f2c0c0c0c0 nodeState0)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group0_0 : verifiedNodes 0xf2f2f2f2c0c0c0c0 target 6 group0_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 0 [], .cut 0 [], .cut 1 [], .cut 1 [], .cut 1 [], .cut 1 [], .cut 2 [], .cut 3 [], .cut 2 [], .cut 2 []] (by decide +kernel)

def nodeState1 : Position := ([0xf2f20000c0c0, 0xf200f200c000c0, 0x2020202c0c0c0c0, 0x3232323200000000, 0x5050505040404040], 144680348876325056, 3233857728, 144680345642467328, 1)

def group1_0States : List Position := (readCodes 25 0xd31c31431f21e21d21c21f40e40d40c40f30e30d30c30f20b20e20d20c20820f10e10d10c10).map (stepNumber 0xf2f2f2f2c0c0c0c0 nodeState1)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group1_0 : verifiedNodes 0xf2f2f2f2c0c0c0c0 target 5 group1_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 4 [], .cut 5 [], .cut 5 [], .cut 5 [], .cut 6 [], .cut 0 [], .cut 1 [], .cut 1 [], .cut 1 [], .cut 1 [], .cut 7 [], .cut 7 [], .cut 7 [], .cut 7 [], .cut 8 [], .cut 8 [], .cut 9 [], .cut 8 [], .cut 2 [], .cut 3 [], .cut 2 [], .cut 2 [], .cut 7 [], .cut 7 [], .cut 7 []] (by decide +kernel)

def group1_1States : List Position := (readCodes 19 0xf43e43d43c43f42e42d42c42f32e32d32c32f41e41d41c41f31e31631).map (stepNumber 0xf2f2f2f2c0c0c0c0 nodeState1)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group1_1 : verifiedNodes 0xf2f2f2f2c0c0c0c0 target 5 group1_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 10 [], .cut 7 [], .cut 7 [], .cut 2 [], .cut 2 [], .cut 2 [], .cut 10 [], .cut 7 [], .cut 7 [], .cut 7 [], .cut 7 [], .cut 11 [], .cut 2 [], .cut 2 [], .cut 2 [], .cut 7 [], .cut 7 [], .cut 7 [], .cut 7 []] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound1 : excluded 0xf2f2f2f2c0c0c0c0 target 6 nodeState1 :=
  joinSelected (ps := (group1_0States ++ (group1_1States ++ []))) (codes := (readCodes 160 0xc58926c580009271c71c7000927926847000c581c71c70008661c71c7000b8f926b8f000b8f1c71c7000866926fa0000b8fc58b8f000866927866000866c58907000b8f927907000c7a1c71c70007973cf3c70007971c71c7000c7a3cf1cf000797c58797000c7a000c60000c7ac58c58000797000797000ba7866b87000797b8fb87000797866797000ba7b8fb8f0001d81c71c700078f7a078f00078f1c71c70001d87a01d700078f92778f000a7ac58858000a7a92792700078fc5878f000000b8fb8f00078fc7678f00078fb8f78f000000c76c6600078fba77870001d87977870001d8ba71d800078f79778f)) (by decide) (by decide) (by decide +kernel) (verified_append group1_0 (verified_append group1_1 (show verifiedNodes 0xf2f2f2f2c0c0c0c0 target 5 [] from True.intro)))

def group0_1States : List Position := (readCodes 25 0xe51d51c51f41e41d41c41f31e31d31c31f21e21d21c21f50e50d50c50d40940540d30930530).map (stepNumber 0xf2f2f2f2c0c0c0c0 nodeState0)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group0_1 : verifiedNodes 0xf2f2f2f2c0c0c0c0 target 6 group0_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 6 [], .cut 7 [], .cut 7 [], .cut 6 [], .cut 7 [], .cut 7 [], .cut 11 [], .cut 2 [], .cut 2 [], .cut 2 [], .cut 4 [], .cut 5 [], .cut 5 [], .cut 5 [], .cut 7 [], .cut 7 [], .cut 7 [], .cut 7 [], .cut 7 [], .cut 7 [], .cut 7 [], .cut 7 [], .cut 8 [], .cut 8 [], .cut 9 []] (by decide +kernel)

def group0_2States : List Position := (readCodes 19 0x553f43b43743f52e52d52c52f42e42642d42c42442f32e32d32c32f51).map (stepNumber 0xf2f2f2f2c0c0c0c0 nodeState0)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group0_2 : verifiedNodes 0xf2f2f2f2c0c0c0c0 target 6 group0_2States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 8 [], .cut 7 [], .cut 7 [], .cut 7 [], .cut 7 [], .cut 7 [], .cut 7 [], .cut 7 [], .cut 10 [], .cut 7 [], .cut 7 [], .cut 2 [], .cut 2 [], .cut 2 [], .cut 10 [], .cut 7 [], .cut 7 [], .cut 7 [], .cut 7 []] (by decide +kernel)

def nodeState2 : Position := ([0xc0c0c0c0, 0xf2f20000c0c0, 0xf200f200c000c0, 0x3232323200000000, 0x5050505040404040, 0x5252525240404040], 5931894172419113024, 144680345642467328, 5787213826776645696, 1)

def group2_0States : List Position := (readCodes 15 0xb54754b53653853453053b43643843443b52852750550).map (stepNumber 0xf2f2f2f2c0c0c0c0 nodeState2)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group2_0 : verifiedNodes 0xf2f2f2f2c0c0c0c0 target 5 group2_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 2 [], .cut 2 [], .cut 2 [], .cut 12 [], .cut 7 [], .cut 7 [], .cut 7 [], .cut 13 [1026], .cut 7 [], .cut 7 [], .cut 7 [], .cut 7 [], .cut 13 [1026], .cut 7 [], .cut 7 []] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound2 : excluded 0xf2f2f2f2c0c0c0c0 target 6 nodeState2 :=
  joinSelected (ps := (group2_0States ++ [])) (codes := (readCodes 63 0x1c7000866866927000927927866866000000000000f3af3a927000927927f3a867000000867000866866797a6e797797866797000a6ea661d88661d878fc7678f78f86678f1d8c761d81e80001e8b8f866b8fb8f000b8f1e8866866)) (by decide) (by decide) (by decide +kernel) (verified_append group2_0 (show verifiedNodes 0xf2f2f2f2c0c0c0c0 target 5 [] from True.intro))

def group0_3States : List Position := (readCodes 7 0xf54b54e54d54c54854d53).map (stepNumber 0xf2f2f2f2c0c0c0c0 nodeState0)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group0_3 : verifiedNodes 0xf2f2f2f2c0c0c0c0 target 6 group0_3States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 7 [], .cut 7 [], .cut 7 [], .cut 7 [], .cut 7 [], .cut 13 [], .cut 7 []] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound0 : excluded 0xf2f2f2f2c0c0c0c0 target 7 nodeState0 :=
  joinSelected (ps := (group0_0States ++ ([nodeState1] ++ (group0_1States ++ (group0_2States ++ ([nodeState2] ++ (group0_3States ++ []))))))) (codes := (readCodes 192 0x9269260009271c71c70009279269260000001c71c7000000000f3a000000000868000c7a1c71c70007973cf3c70007971c71c7000c7a3cf1cf000797927797000c7a000c7a000c7a927927000797000797000797866797000c7aa6e86e000c7a866866000797a6e7970001d81c71c700078f7a078f00078f1c71c70001d87a01d700078f92778f000a7ad37937000a7a92792700078fd3778f00078f86678f000a7ac76876000a7a86686600078fc7678f00078fba77870001d87977870001d8ba71d800078f79778f0001e81c71c7000b8f926b8f000b8f1c71c70001e8926fa0000000000907000000000000000b8f797b870001e8ba7b870001e8797797000b8fba7b8f00000078f78f000b8fa7ab8f000b8f78f78f000000a7aa7a)) (by decide) (by decide) (by decide +kernel) (verified_append group0_0 (verified_append (show verifiedNodes 0xf2f2f2f2c0c0c0c0 target 6 [nodeState1] from ⟨nodeBound1, True.intro⟩) (verified_append group0_1 (verified_append group0_2 (verified_append (show verifiedNodes 0xf2f2f2f2c0c0c0c0 target 6 [nodeState2] from ⟨nodeBound2, True.intro⟩) (verified_append group0_3 (show verifiedNodes 0xf2f2f2f2c0c0c0c0 target 6 [] from True.intro)))))))

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
lemma result : LowU true 0xf2f2f2f2c0c0c0c0 target 8 :=
  certifiedStarts (mask := 0xa2e0a0e080c04040) (flip := true) (pts := points 0x5012521240008080) (states := [[0xc0c0c0c0, 0xf2f20000c0c0, 0xf200f200c000c0, 0x202020200000000, 0x3232323200000000, 0x5050505040404040]])
    (by decide +kernel) (by decide +kernel) ⟨nodeBound0, True.intro⟩

end Rowsf2f2f2f2c0c0c0c0h8

lemma f_f2f2f2f2c0c0c0c0_8 : LowU true 0xf2f2f2f2c0c0c0c0 target 8 := Rowsf2f2f2f2c0c0c0c0h8.result

end SixInput128114
