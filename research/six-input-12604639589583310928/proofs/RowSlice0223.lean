import RowSlice0222

namespace SixInput128114
open SynthesisBounds TableRestriction

namespace Rowsffffffff00c000c0h8

def floors : List (Nat × Nat) := [(0xffff000000000000,5), (0xcc00cc0000c000c0,5), (0xf0fffff00000000,6), (0xaaaaffff00000000,6), (0xff0000000000,3), (0xcfcfcfcf00000000,6), (0xf0f0000000c0,4), (0x5f5f5f5f00000000,5), (0xfafafafa00000000,6), (0x33003300c000c0,5), (0x7777777700000000,6), (0xff000000c0,4), (0xeeeeeeee00000000,6)]
set_option maxRecDepth 65536 in
lemma ready : RootEleven.priceList target floors := ⟨f_ffff000000000000_5,⟨f_cc00cc0000c000c0_5,⟨f_f0fffff00000000_6,⟨f_aaaaffff00000000_6,⟨f_ff0000000000_3,⟨f_cfcfcfcf00000000_6,⟨f_f0f0000000c0_4,⟨f_5f5f5f5f00000000_5,⟨f_fafafafa00000000_6,⟨f_33003300c000c0_5,⟨f_7777777700000000_6,⟨f_ff000000c0_4,⟨f_eeeeeeee00000000_6,True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
lemma floorAvailable : ∀ r ∈ floors, LowU true r.1 target r.2 := RootEleven.priceAt target floors ready
abbrev points := RootEleven.points
abbrev readCodes := RootEleven.readCodes
lemma validPoints : ptsMaskOK true true 0xffffffff00c000c0 target 0xaeecacec00c00040 (points 0x5113531300000080) = true := by decide +kernel
def nodeState0 : Position := ([0xc000c0, 0xffff000000c0, 0xff00ff00c000c0, 0xf0f0f0f00000000, 0x3333333300000000, 0x5555555500400040], 0, 0, 0, 0)

def group0_0States : List Position := (readCodes 10 0x530f20b20720f10b10e10d10c10810).map (stepNumber 0xffffffff00c000c0 nodeState0)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group0_0 : verifiedNodes 0xffffffff00c000c0 target 6 group0_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 0 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 1 [], .cut 0 [], .cut 0 []] (by decide +kernel)

def nodeState1 : Position := ([0xffff000000c0, 0xff00ff00c000c0, 0xf0f0f0f00000000, 0xf0f0f0f00c000c0, 0x3333333300000000, 0x5555555500400040], 1085102592331088064, 12583104, 1085102592318504960, 1)

def group1_0States : List Position := (readCodes 23 0xa53953a43943a52952a42942b32732631431621421a50950b30630830430030620420).map (stepNumber 0xffffffff00c000c0 nodeState1)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group1_0 : verifiedNodes 0xffffffff00c000c0 target 5 group1_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 0 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 2 [], .cut 3 [], .cut 0 [], .cut 4 [], .cut 4 [], .cut 4 [], .cut 4 [], .cut 0 [], .cut 0 [], .cut 5 [], .cut 6 [], .cut 7 [], .cut 8 [], .cut 5 [], .cut 6 [], .cut 7 [], .cut 8 []] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound1 : excluded 0xffffffff00c000c0 target 6 nodeState1 :=
  joinSelected (ps := (group1_0States ++ [])) (codes := (readCodes 171 0x8649268248231c71c78239268238641c71c71e81c71c70009269260001c71c71e89269261e88238230009279270008239071e89279071e4e3a1e30001c71c7000e3ae3a1e41c71c71e48238070009278070008238231e49271e4000000866c7a1c71c7ba7b2eba7ba71c71c7c7ab2eb26ba7823823c7aa2b82bc7a823823ba7a2ba23ba71e8b87c7a000b87c7a1e81e8ba7000ba7ba71e41e4c7a000c7ac7a1e41e4ba7000ba71d81c71c7000d369360001c71c71d8d361d71d88231d8a7ac33833a7a8238231d8c331d80001e81e81d80001d81d81e81d80000000001d81e41d8a7a000a7aa7a1e41e41d80001d8a7aba7ba71d8fb71d81d8ba71d8a7afb7bb7)) (by decide) (by decide) (by decide +kernel) (verified_append group1_0 (show verifiedNodes 0xffffffff00c000c0 target 5 [] from True.intro))

def group0_1States : List Position := (readCodes 5 0xc50d40940540d30).map (stepNumber 0xffffffff00c000c0 nodeState0)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group0_1 : verifiedNodes 0xffffffff00c000c0 target 6 group0_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 0 [], .cut 0 [], .cut 9 [], .cut 0 [], .cut 0 []] (by decide +kernel)

def nodeState2 : Position := ([0xffff000000c0, 0xff00ff00c000c0, 0xf0f0f0f00000000, 0x3333333300000000, 0x5555555500400040, 0x5555555500c000c0], 6148914689817444544, 12583104, 6148914689809055808, 1)

def group2_0States : List Position := (readCodes 21 0xb54754753553743543752552742542651451641441650450a40640240940440).map (stepNumber 0xffffffff00c000c0 nodeState2)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group2_0 : verifiedNodes 0xffffffff00c000c0 target 5 group2_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 0 [], .cut 3 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 4 [], .cut 4 [], .cut 4 [], .cut 4 [], .cut 7 [], .cut 8 [], .cut 7 [], .cut 8 [], .cut 10 [], .cut 10 [], .cut 10 [], .cut 10 [], .cut 0 [], .cut 0 []] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound2 : excluded 0xffffffff00c000c0 target 6 nodeState2 :=
  joinSelected (ps := (group2_0States ++ [])) (codes := (readCodes 171 0x9268640008649071e89079070009078641e8864864000d189071c71c79070009078641c71c7866000866bab1e81e8bab0001e48661e81e48660001e3bab1c71c7bab000bab8661c71c7bab823807866907807866823823bab907907c7a1e81e8b87000b87b871e8b87c7a000c7ac7a1c71c7b87000b87b871c71c7c7a000f98b87907907c7aa2b82bc7a907907b87a2bb07b87866b87c7ababba3c7a866866b87babb87a7a1e81e81d80001d81d81e81d8a7a000a7a1d81c71c70000000000001c71c71d80001d71d8907907a7ad17917a7a9079071d8d17d071d88661d8a7ac76faba7a8668661d8c761d8a7ab87b871d8f97f871d8b87b87a7af97b97)) (by decide) (by decide) (by decide +kernel) (verified_append group2_0 (show verifiedNodes 0xffffffff00c000c0 target 5 [] from True.intro))

def group0_2States : List Position := (readCodes 25 0xe32d32c32f51e51a51d51951c51f41e41d41c41f31e31d31c31f21e21d21c21f50e50a50d50).map (stepNumber 0xffffffff00c000c0 nodeState0)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group0_2 : verifiedNodes 0xffffffff00c000c0 target 6 group0_2States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 0 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 3 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 4 [], .cut 11 [], .cut 4 []] (by decide +kernel)

def group0_3States : List Position := (readCodes 21 0xf54e54d54c54f53e53d53c53f43e43d43c43f52e52d52c52f42e42d42c42f32).map (stepNumber 0xffffffff00c000c0 nodeState0)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group0_3 : verifiedNodes 0xffffffff00c000c0 target 6 group0_3States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 6 [], .cut 4 [], .cut 11 [], .cut 4 [], .cut 11 [], .cut 4 [], .cut 11 [], .cut 4 [], .cut 11 [], .cut 5 [], .cut 5 [], .cut 6 [], .cut 5 [], .cut 8 [], .cut 7 [], .cut 8 [], .cut 8 [], .cut 12 [], .cut 10 [], .cut 10 [], .cut 10 []] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound0 : excluded 0xffffffff00c000c0 target 7 nodeState0 :=
  joinSelected (ps := (group0_0States ++ ([nodeState1] ++ (group0_1States ++ ([nodeState2] ++ (group0_2States ++ (group0_3States ++ []))))))) (codes := (readCodes 204 0x8649268240008231c71c70008239268230008641c71c7000866e3a826000bab1c71c7000babe3abab0008661c71c7000bab823823000866927866000866823823000bab927923000c7a1c71c7000ba7b2eba7000ba71c71c7000c7ab2eb26000ba7823823000c7aa2b82b000c7a823823000ba7a2ba23000ba7866ba3000c7ababba3000c7a866866000ba7baba660001d81c71c7000000d369360000001c71c70001d8d361d70001d88231d8000a7ac33833000a7a8238230001d8c331d80001d88661d8000a7ac76fab000a7a8668660001d8c761d8000a7aba7ba70001d8fb71d80001d8ba71d8000a7afb7bb70001e81c71c70000009269260000001c71c70001e89269260000000009070000000001e4000000000b870000001d81d80001e8a7a1e80001e81d81d8000000a7aa7a)) (by decide) (by decide) (by decide +kernel) (verified_append group0_0 (verified_append (show verifiedNodes 0xffffffff00c000c0 target 6 [nodeState1] from ⟨nodeBound1, True.intro⟩) (verified_append group0_1 (verified_append (show verifiedNodes 0xffffffff00c000c0 target 6 [nodeState2] from ⟨nodeBound2, True.intro⟩) (verified_append group0_2 (verified_append group0_3 (show verifiedNodes 0xffffffff00c000c0 target 6 [] from True.intro)))))))

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
lemma result : LowU true 0xffffffff00c000c0 target 8 :=
  certifiedStarts (mask := 0xaeecacec00c00040) (flip := true) (pts := points 0x5113531300000080) (states := [[0xc000c0, 0xffff000000c0, 0xff00ff00c000c0, 0xf0f0f0f00000000, 0x3333333300000000, 0x5555555500400040]])
    (by decide +kernel) (by decide +kernel) ⟨nodeBound0, True.intro⟩

end Rowsffffffff00c000c0h8

lemma f_ffffffff00c000c0_8 : LowU true 0xffffffff00c000c0 target 8 := Rowsffffffff00c000c0h8.result

end SixInput128114
