import RowSlice0070

namespace SixInput128114
open SynthesisBounds TableRestriction

namespace Rowsffffffffc0c0c0c0h9

def floors : List (Nat × Nat) := [(0xc0c0c0c0,4), (0xcf00cf00c000c000,7), (0xf3f30000c0c0,6), (0xffff000000000000,5), (0xf0f00000c0c0,5), (0xcccc0000c0c0,5), (0xc0c0c0c0c0c0c0c0,5), (0xf0fcfcf0000c0c0,7), (0x303cfcf0000c0c0,7), (0xf3f3f3f3c0c0c0c0,8), (0xff00c000c000,6), (0xffff0000c0c0c0c0,7), (0x55005500c000c000,6), (0xaa00aa00c000c000,6), (0xf0f0c0c0c0c0,6), (0x50505050c0c0c0c0,6), (0x30303030c0c0c0c0,6), (0x50f050f040c040c0,6), (0x7777777700000000,6), (0x8888cccc8080c0c0,6), (0x4444cccc4040c0c0,6)]
set_option maxRecDepth 65536 in
lemma ready : RootEleven.priceList target floors := ⟨f_c0c0c0c0_4,⟨f_cf00cf00c000c000_7,⟨f_f3f30000c0c0_6,⟨f_ffff000000000000_5,⟨f_f0f00000c0c0_5,⟨f_cccc0000c0c0_5,⟨f_c0c0c0c0c0c0c0c0_5,⟨f_f0fcfcf0000c0c0_7,⟨f_303cfcf0000c0c0_7,⟨f_f3f3f3f3c0c0c0c0_8,⟨f_ff00c000c000_6,⟨f_ffff0000c0c0c0c0_7,⟨f_55005500c000c000_6,⟨f_aa00aa00c000c000_6,⟨f_f0f0c0c0c0c0_6,⟨f_50505050c0c0c0c0_6,⟨f_30303030c0c0c0c0_6,⟨f_50f050f040c040c0_6,⟨f_7777777700000000_6,⟨f_8888cccc8080c0c0_6,⟨f_4444cccc4040c0c0_6,True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
lemma floorAvailable : ∀ r ∈ floors, LowU true r.1 target r.2 := RootEleven.priceAt target floors ready
abbrev points := RootEleven.points
abbrev readCodes := RootEleven.readCodes
lemma validPoints : ptsMaskOK true true 0xffffffffc0c0c0c0 target 0xaeecacec80c04040 (points 0x5113531340008080) = true := by decide +kernel
def nodeState0 : Position := ([0xc0c0c0c0, 0xffff0000c0c0, 0xff00ff00c000c0, 0xf0f0f0f00000000, 0x3333333300000000, 0x5555555540404040], 0, 0, 0, 0)

def nodeState1 : Position := ([0xc0c0, 0xffff0000c0c0, 0xff00ff00c000c0, 0xf0f0f0f00000000, 0x3333333300000000, 0x5555555540404040], 49344, 3233857728, 281470681792704, 0)

def group1_0States : List Position := (readCodes 25 0xf21e21a21d21921c21f50e50d50c50d40940540d30930530f20720e20d20520c20f10b10710).map (stepNumber 0xffffffffc0c0c0c0 nodeState1)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group1_0 : verifiedNodes 0xffffffffc0c0c0c0 target 6 group1_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 0 [], .cut 1 [3172], .cut 2 [], .cut 1 [100], .cut 3 [], .cut 1 [100], .cut 1 [100], .cut 1 [100], .cut 1 [100], .cut 3 [], .cut 4 [], .cut 4 [], .cut 3 [], .cut 5 [], .cut 5 [], .cut 3 [], .cut 3 [], .cut 3 [], .cut 3 [], .cut 1 [100], .cut 1 [100], .cut 1 [100], .cut 1 [100], .cut 1 [100], .cut 1 [100]] (by decide +kernel)

def group1_1States : List Position := (readCodes 25 0xe42d42c42f32e32d32c32f51e51a51d51951c51f41b41e41d41c41841f31b31e31d31c31831).map (stepNumber 0xffffffffc0c0c0c0 nodeState1)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group1_1 : verifiedNodes 0xffffffffc0c0c0c0 target 6 group1_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 6 [67], .cut 6 [67], .cut 7 [], .cut 7 [], .cut 6 [67], .cut 6 [67], .cut 6 [67], .cut 6 [67], .cut 8 [], .cut 8 [], .cut 6 [67], .cut 6 [67], .cut 2 [], .cut 2 [], .cut 2 [], .cut 3 [], .cut 2 [], .cut 2 [], .cut 1 [100], .cut 1 [100], .cut 1 [100], .cut 1 [100], .cut 1 [100], .cut 1 [100], .cut 1 [100]] (by decide +kernel)

def group1_2States : List Position := (readCodes 17 0xf54e54d54c54f53e53d53c53f43e43d43c43f52e52d52c52f42).map (stepNumber 0xffffffffc0c0c0c0 nodeState1)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group1_2 : verifiedNodes 0xffffffffc0c0c0c0 target 6 group1_2States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 1 [100], .cut 1 [100], .cut 1 [100], .cut 1 [100], .cut 1 [100], .cut 1 [100], .cut 1 [100], .cut 9 [133], .cut 1 [100], .cut 6 [67], .cut 4 [], .cut 6 [67], .cut 4 [], .cut 6 [67], .cut 5 [], .cut 6 [67], .cut 5 []] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound1 : excluded 0xffffffffc0c0c0c0 target 7 nodeState1 :=
  joinSelected (ps := (group1_0States ++ (group1_1States ++ (group1_2States ++ [])))) (codes := (readCodes 204 0x864926d18000d171c71c7000d17926d170008641c71c7000866e3a826000bab1c71c7000babe3abab0008661c71c7000bab823c17000866d17c17000866823823000babd17d17000c7a1c71c70007973cf3c70007971c71c7000c7a3cf1cf000797d17797000c7aa2b82b000c7ad17d17000797a2b797000797866797000c7ababba3000c7a866866000797bab797000a7a1c71c70000007a07a00000001c71c7000a7a7a07a0000000823917000a7ad17917000a7a823823000000d17d17000000866866000a7ac767ab000a7a866866000000c76c66000a7aba77a7000000797797000000ba7b97000a7a7977970001e81c71c7000b8f7a0b8f000b8f1c71c70001e87a07a00000000009070000000001e4000b8f000b870001e8797b870001e80001e8000b8f797b8f00000000078f)) (by decide) (by decide) (by decide +kernel) (verified_append group1_0 (verified_append group1_1 (verified_append group1_2 (show verifiedNodes 0xffffffffc0c0c0c0 target 6 [] from True.intro))))

def group0_0States : List Position := (readCodes 9 0xf20e20d20c20f10b10e10d10c10).map (stepNumber 0xffffffffc0c0c0c0 nodeState0)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group0_0 : verifiedNodes 0xffffffffc0c0c0c0 target 7 group0_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 3 [], .cut 10 [], .cut 7 [], .cut 11 [], .cut 0 [], .cut 1 [], .cut 1 [], .cut 1 [], .cut 1 []] (by decide +kernel)

def nodeState2 : Position := ([0xc0c0c0c0, 0xffff0000c0c0, 0xff00ff00c000c0, 0xf0f0f0fc0c0c0c0, 0x3333333300000000, 0x5555555540404040], 1085102595552362688, 3233857728, 1085102592318504960, 1)

def group2_0States : List Position := (readCodes 25 0xc51f41e41d41c41f31b31e31d31c31831f21e21d21c21f50e50d50c50d40940540f30b30730).map (stepNumber 0xffffffffc0c0c0c0 nodeState2)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group2_0 : verifiedNodes 0xffffffffc0c0c0c0 target 6 group2_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 1 [], .cut 1 [1092], .cut 1 [1092], .cut 0 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 12 [1092], .cut 0 [], .cut 13 [1092], .cut 1 [1092], .cut 1 [1092], .cut 1 [1092], .cut 1 [1092], .cut 0 [], .cut 0 [], .cut 10 [1092], .cut 0 [], .cut 0 [], .cut 2 [1092], .cut 6 [], .cut 8 [3141], .cut 0 [], .cut 6 [], .cut 3 []] (by decide +kernel)

def group2_1States : List Position := (readCodes 25 0xd54c54f53e53d53c53f43e43d43c43f52e52d52c52f42e42d42c42f32e32d32c32f51e51d51).map (stepNumber 0xffffffffc0c0c0c0 nodeState2)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group2_1 : verifiedNodes 0xffffffffc0c0c0c0 target 6 group2_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 2 [1092], .cut 3 [], .cut 2 [1092], .cut 1 [1092], .cut 1 [1092], .cut 1 [1092], .cut 1 [1092], .cut 1 [1092], .cut 1 [1092], .cut 1 [1092], .cut 1 [1092], .cut 1 [1092], .cut 1 [1092], .cut 1 [1092], .cut 1 [1092], .cut 1 [1092], .cut 1 [1092], .cut 9 [1093], .cut 1 [1092], .cut 0 [], .cut 12 [1092], .cut 0 [], .cut 13 [1092], .cut 6 [], .cut 0 []] (by decide +kernel)

def group2_2States : List Position := (readCodes 2 0xf54e54).map (stepNumber 0xffffffffc0c0c0c0 nodeState2)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group2_2 : verifiedNodes 0xffffffffc0c0c0c0 target 6 group2_2States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 6 [], .cut 0 []] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound2 : excluded 0xffffffffc0c0c0c0 target 7 nodeState2 :=
  joinSelected (ps := (group2_0States ++ (group2_1States ++ (group2_2States ++ [])))) (codes := (readCodes 184 0x8649268240008231c71c70008239268230008641c71c70008661c71c7000bab926826000bab1c71c7000866926866000bab823823000866927866000866823823000bab927923000c7a1c71c70007973cf3c70007971c71c7000c7a3cf1cf000797823797000c7aa2b82b000c7a823823000797a2b797000ba7866ba3000797bab797000797866797000ba7baba660001d81c71c700078f7a078f00078f1c71c70001d87a01d700078f82378f000a7ac33833000a7a82382300078fc3378f00000086686600078fc7678f00078f86678f000000c76c6600078fba77870001d87977870001d8ba71d800078f79778f0001e41c71c70007bb9269260007bb1c71c70001e49261e3000000000807000000000b8f)) (by decide) (by decide) (by decide +kernel) (verified_append group2_0 (verified_append group2_1 (verified_append group2_2 (show verifiedNodes 0xffffffffc0c0c0c0 target 6 [] from True.intro))))

def nodeState3 : Position := ([0xffff0000c0c0, 0xff00ff00c000c0, 0xf0f0f0f00000000, 0xf0f0f0fc0c0c0c0, 0x3333333300000000, 0x5555555540404040], 1085102595552362688, 3233857728, 1085102592318504960, 1)

def group3_0States : List Position := (readCodes 25 0xf50e50d50c50f40e40d40c40f30b30e30630d30c30830430030f20e20d20c20f10e10d10c10).map (stepNumber 0xffffffffc0c0c0c0 nodeState3)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group3_0 : verifiedNodes 0xffffffffc0c0c0c0 target 6 group3_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 1 [1092], .cut 1 [1092], .cut 1 [1092], .cut 1 [1092], .cut 6 [], .cut 6 [], .cut 6 [], .cut 6 [], .cut 11 [], .cut 4 [], .cut 0 [], .cut 4 [], .cut 10 [1092], .cut 14 [], .cut 14 [], .cut 14 [], .cut 2 [1092], .cut 6 [], .cut 6 [], .cut 6 [], .cut 6 [], .cut 4 [], .cut 2 [1092], .cut 4 [], .cut 2 [1092]] (by decide +kernel)

def group3_1States : List Position := (readCodes 25 0xf42e42a42d42942c42f32b32732f51e51d51c51f41e41d41c41f31e31d31c31f21e21d21c21).map (stepNumber 0xffffffffc0c0c0c0 nodeState3)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group3_1 : verifiedNodes 0xffffffffc0c0c0c0 target 6 group3_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 1 [1092], .cut 1 [1092], .cut 1 [1092], .cut 1 [1092], .cut 1 [1092], .cut 1 [1092], .cut 1 [1092], .cut 1 [1092], .cut 1 [1092], .cut 1 [1092], .cut 1 [1092], .cut 1 [1092], .cut 1 [1092], .cut 1 [1092], .cut 1 [1092], .cut 1 [1092], .cut 1 [], .cut 1 [1092], .cut 1 [1092], .cut 1 [1092], .cut 1 [1092], .cut 1 [1092], .cut 9 [1093], .cut 9 [1093], .cut 1 [1092]] (by decide +kernel)

def group3_2States : List Position := (readCodes 18 0xf54e54d54c54f53e53d53c53f43e43a43d43943c43f52e52d52c52).map (stepNumber 0xffffffffc0c0c0c0 nodeState3)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group3_2 : verifiedNodes 0xffffffffc0c0c0c0 target 6 group3_2States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 6 [], .cut 6 [], .cut 6 [], .cut 6 [], .cut 1 [1092], .cut 1 [1092], .cut 1 [1092], .cut 9 [], .cut 9 [1093], .cut 1 [1092], .cut 0 [], .cut 12 [1092], .cut 15 [], .cut 13 [1092], .cut 6 [], .cut 6 [], .cut 6 [], .cut 6 []] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound3 : excluded 0xffffffffc0c0c0c0 target 7 nodeState3 :=
  joinSelected (ps := (group3_0States ++ (group3_1States ++ (group3_2States ++ [])))) (codes := (readCodes 228 0x8649268240008231c71c70008239268230008641c71c70001e81c71c7000b8f926b8f000b8f1c71c70001e8926fa0000b8f823b8f000000927927000000823907000b8f9279070001e4e3a1e30007bb1c71c70007bbe3ae3a0001e41c71c70001e48238070000009278070000008238230001e49271e4000000000866000c7a1c71c70007973cf3c70007971c71c7000c7a3cf1cf000797823797000c7aa2b82b000c7a823823000797a2b797000ba71e8b87000797b8fb870007971e8797000ba7b8fb8f0007971e4797000c7a3ec3e4000c7a1e41e40007973ec7970001d81c71c700078f7a078f00078f1c71c70001d87a01d700078f82378f000a7ac33833000a7a82382300078fc3378f000000b8fb8f00078f00078f00078fb8f78f00000000000000078f1e478f000a7a7bb7ab000a7a1e41e400078f7bb78f00078fba77870001d87977870001d8ba71d800078f79778f)) (by decide) (by decide) (by decide +kernel) (verified_append group3_0 (verified_append group3_1 (verified_append group3_2 (show verifiedNodes 0xffffffffc0c0c0c0 target 6 [] from True.intro))))

end Rowsffffffffc0c0c0c0h9

end SixInput128114
