import RowSlice0165

namespace SixInput128114
open SynthesisBounds TableRestriction

namespace Rowsffffcccc0000cccch8

def floors : List (Nat × Nat) := [(0xcc000000cc00,4), (0xffff00cc000000cc,7), (0xffff000000000000,5), (0xccffcc000000cc00,7), (0xc0c00000c0c0,4), (0xc0c00000cccc,5), (0x44440000cccc,5), (0xcccc0000cccc,5), (0xfafa000000000000,4), (0x333300000000cccc,6), (0x444400004444,4), (0x55ff44cc000044cc,7), (0x5f5f000000000000,4), (0xccc00000ccc0,5), (0xff0000000000cc,5), (0xc0cc0000c0cc,5), (0x44cc000044cc,5), (0xcc440000cc44,5), (0xc4c40000c4c4,5)]
set_option maxRecDepth 65536 in
lemma ready : RootEleven.priceList target floors := ⟨f_cc000000cc00_4,⟨f_ffff00cc000000cc_7,⟨f_ffff000000000000_5,⟨f_ccffcc000000cc00_7,⟨f_c0c00000c0c0_4,⟨f_c0c00000cccc_5,⟨f_44440000cccc_5,⟨f_cccc0000cccc_5,⟨f_fafa000000000000_4,⟨f_333300000000cccc_6,⟨f_444400004444_4,⟨f_55ff44cc000044cc_7,⟨f_5f5f000000000000_4,⟨f_ccc00000ccc0_5,⟨f_ff0000000000cc_5,⟨f_c0cc0000c0cc_5,⟨f_44cc000044cc_5,⟨f_cc440000cc44_5,⟨f_c4c40000c4c4_5,True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
lemma floorAvailable : ∀ r ∈ floors, LowU true r.1 target r.2 := RootEleven.priceAt target floors ready
abbrev points := RootEleven.points
abbrev readCodes := RootEleven.readCodes
lemma validPoints : ptsMaskOK true true 0xffffcccc0000cccc target 0xaeec8ccc00004040 (points 0x5113400000008c8c) = true := by decide +kernel
def nodeState0 : Position := ([0xcccc, 0xff00cc000000cc, 0xf0f0c0c00000c0c, 0x3333000000000000, 0x5555444400004444], 0, 0, 0, 0)

def group0_0States : List Position := (readCodes 7 0xc20f10710e10d10510c10).map (stepNumber 0xffffcccc0000cccc nodeState0)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group0_0 : verifiedNodes 0xffffcccc0000cccc target 6 group0_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 0 [], .cut 1 [], .cut 1 [], .cut 2 [], .cut 3 [], .cut 0 [], .cut 4 []] (by decide +kernel)

def nodeState1 : Position := ([0xcccc, 0xff00cc000000cc, 0xf0f0c0c00000c0c, 0xf0f0c0c0000cccc, 0x3333000000000000, 0x5555444400004444], 1085099280898772172, 52428, 1085099280898722828, 1)

def group1_0States : List Position := (readCodes 15 0x852a42942b32732731631531431940540b30730b20620).map (stepNumber 0xffffcccc0000cccc nodeState1)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group1_0 : verifiedNodes 0xffffcccc0000cccc target 5 group1_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 2 [], .cut 5 [], .cut 5 [], .cut 5 [], .cut 2 [], .cut 5 [], .cut 0 [], .cut 1 [1091], .cut 0 [], .cut 1 [3139], .cut 4 [], .cut 2 [], .cut 5 [], .cut 5 [], .cut 4 []] (by decide +kernel)

def nodeState2 : Position := ([0xcccc, 0xff00cc000000cc, 0xf0f0c0c0000cccc, 0x3333000000000000, 0x5050404000004040, 0x5555444400004444], 5787196164793188416, 1085099280898722828, 6148895925092762692, 3)

def group2_0States : List Position := (readCodes 2 0x242240).map (stepNumber 0xffffcccc0000cccc nodeState2)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group2_0 : verifiedNodes 0xffffcccc0000cccc target 4 group2_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 2 [], .cut 6 [1056]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound2 : excluded 0xffffcccc0000cccc target 5 nodeState2 :=
  joinSelected (ps := (group2_0States ++ [])) (codes := (readCodes 29 0xc7c24c23c23c63c23087d27087c36c36e3ac76087000087babc23d27c23d2708728708708f0870000870a3)) (by decide) (by decide) (by decide +kernel) (verified_append group2_0 (show verifiedNodes 0xffffcccc0000cccc target 4 [] from True.intro))

def group1_1States : List Position := (readCodes 7 0xa53953853b43a43943843).map (stepNumber 0xffffcccc0000cccc nodeState1)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group1_1 : verifiedNodes 0xffffcccc0000cccc target 5 group1_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 7 [], .cut 5 [], .cut 5 [], .cut 7 [], .cut 8 [], .cut 6 [], .cut 6 []] (by decide +kernel)

def nodeState3 : Position := ([0xcccc, 0xff00cc000000cc, 0xf0f0c0c00000c0c, 0x3333000000000000, 0x5050404000000000, 0x5555444400004444], 5787196164793171968, 1085099280898772172, 6148895925092762692, 3)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound3 : excluded 0xffffcccc0000cccc target 5 nodeState3 :=
  joinSelected (ps := []) (codes := (readCodes 15 0xbb0c241c7c231c7c23d27d27c23babc7aba7ba7c7ab8f)) (by decide) (by decide) (by decide +kernel) (show verifiedNodes 0xffffcccc0000cccc target 4 [] from True.intro)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound1 : excluded 0xffffcccc0000cccc target 6 nodeState1 :=
  joinSelected (ps := (group1_0States ++ ([nodeState2] ++ (group1_1States ++ ([nodeState3] ++ []))))) (codes := (readCodes 135 0xc64d36c24c231c71c7c23d36c23c641c71c70001c71c7000bb0bb00001c71c7000bb0bb0000c23c23000d27d27000c23c23000d27d27000e3ae3a0871c7087087e3a0870001c70c7087c23087000d27d27000c23c23087d27087000000babc7a1c71c7ba73cf3c7ba71c71c7c7a3cf1cfba7c23c23c7ae2bc2bc7ac23c23ba7e2be23ba7000ba7c7a000c7ac7a000c7aba7000ba7ba7087087c7a28f08fc7a087087ba728f2870e41c71c70a3bb00a30a31c71c70e4bb00e30000002fa000000b8f0000870870a30000a3)) (by decide) (by decide) (by decide +kernel) (verified_append group1_0 (verified_append (show verifiedNodes 0xffffcccc0000cccc target 5 [nodeState2] from ⟨nodeBound2, True.intro⟩) (verified_append group1_1 (verified_append (show verifiedNodes 0xffffcccc0000cccc target 5 [nodeState3] from ⟨nodeBound3, True.intro⟩) (show verifiedNodes 0xffffcccc0000cccc target 5 [] from True.intro)))))

def group0_1States : List Position := (readCodes 8 0xe40d40c40d30930530f20e20).map (stepNumber 0xffffcccc0000cccc nodeState0)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group0_1 : verifiedNodes 0xffffcccc0000cccc target 6 group0_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 2 [], .cut 5 [], .cut 9 [], .cut 9 [], .cut 9 [], .cut 2 [], .cut 6 [], .cut 10 []] (by decide +kernel)

def nodeState4 : Position := ([0xcccc, 0xff00cc000000cc, 0xf0f0c0c00000c0c, 0x3333000000000000, 0x5555444400000000, 0x5555444400004444], 6148895925092745216, 52428, 6148895925092762692, 3)

def group4_0States : List Position := (readCodes 9 0x642542442741641541441940540).map (stepNumber 0xffffcccc0000cccc nodeState4)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group4_0 : verifiedNodes 0xffffcccc0000cccc target 5 group4_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 6 [], .cut 6 [], .cut 0 [], .cut 11 [2149], .cut 0 [], .cut 11 [1125], .cut 5 [], .cut 12 [], .cut 5 []] (by decide +kernel)

def nodeState5 : Position := ([0xcccc, 0xff00cc000000cc, 0xf0f0c0c00000c0c, 0x3333000000000000, 0x5050404000000000, 0x5555444400004444], 5787196164793171968, 1085099280898722828, 6148895925092745216, 3)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound5 : excluded 0xffffcccc0000cccc target 5 nodeState5 :=
  joinSelected (ps := []) (codes := (readCodes 19 0xbb0c241c7c231c7c23d27d27c23c360870870c7babc7aba7ba7c7ab8f)) (by decide) (by decide) (by decide +kernel) (show verifiedNodes 0xffffcccc0000cccc target 4 [] from True.intro)

def group4_1States : List Position := (readCodes 1 0x552).map (stepNumber 0xffffcccc0000cccc nodeState4)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group4_1 : verifiedNodes 0xffffcccc0000cccc target 5 group4_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 10 []] (by decide +kernel)

def nodeState6 : Position := ([0xcccc, 0xff00cc000000cc, 0xf0f0c0c00000c0c, 0x3333000000000000, 0x5050404000004040, 0x5555444400000000], 5787196164793188416, 1085099280898722828, 6148895925092762692, 3)

def group6_0States : List Position := (readCodes 2 0x154240).map (stepNumber 0xffffcccc0000cccc nodeState6)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group6_0 : verifiedNodes 0xffffcccc0000cccc target 4 group6_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 2 [], .cut 5 [3073]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound6 : excluded 0xffffcccc0000cccc target 5 nodeState6 :=
  joinSelected (ps := (group6_0States ++ [])) (codes := (readCodes 21 0x1c7bb00001c7c24c23c23c63c231c7d271c70871c73c71c71cf1c70001c70a4)) (by decide) (by decide) (by decide +kernel) (verified_append group6_0 (show verifiedNodes 0xffffcccc0000cccc target 4 [] from True.intro))

def group4_2States : List Position := (readCodes 8 0xb54754753553743643543443).map (stepNumber 0xffffcccc0000cccc nodeState4)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group4_2 : verifiedNodes 0xffffcccc0000cccc target 5 group4_2States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 7 [], .cut 6 [], .cut 7 [], .cut 6 [], .cut 6 [], .cut 6 [], .cut 2 [], .cut 10 []] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound4 : excluded 0xffffcccc0000cccc target 6 nodeState4 :=
  joinSelected (ps := (group4_0States ++ ([nodeState5] ++ (group4_1States ++ ([nodeState6] ++ (group4_2States ++ [])))))) (codes := (readCodes 114 0xbb0c64000c64c231c71c7c23000c23c641c71c7c64000c64c23000c23c23000c23c64000c64c76000c760871c7087087000087c761c70c7087000087bab000babbab000bab087000087087c23087c76d27c27c76c23c23087d27087c7a1c71c7ba73cf3c7ba71c71c7c7a3cf1cfc7a000c7aba7000ba7ba7000ba7c7a000c7aba7c23c23c7ae2bc2bc7ac23c23ba7e2be23ba7087087c7a28f08fc7a087087ba728f287000000b8f)) (by decide) (by decide) (by decide +kernel) (verified_append group4_0 (verified_append (show verifiedNodes 0xffffcccc0000cccc target 5 [nodeState5] from ⟨nodeBound5, True.intro⟩) (verified_append group4_1 (verified_append (show verifiedNodes 0xffffcccc0000cccc target 5 [nodeState6] from ⟨nodeBound6, True.intro⟩) (verified_append group4_2 (show verifiedNodes 0xffffcccc0000cccc target 5 [] from True.intro))))))

def group0_2States : List Position := (readCodes 19 0xe42d42c42f32e32d32c32f41e41d41c41f31e31d31c31f21e21d21c21).map (stepNumber 0xffffcccc0000cccc nodeState0)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group0_2 : verifiedNodes 0xffffcccc0000cccc target 6 group0_2States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 13 [], .cut 14 [], .cut 0 [], .cut 15 [], .cut 7 [], .cut 0 [], .cut 0 [], .cut 7 [], .cut 0 [], .cut 16 [], .cut 17 [], .cut 11 [], .cut 7 [], .cut 4 [], .cut 4 [], .cut 7 [], .cut 4 [], .cut 10 [], .cut 18 []] (by decide +kernel)

def nodeState7 : Position := ([0xcccc, 0xff00cc000000cc, 0xf0f0c0c00000c0c, 0x3333000000000000, 0x5050404000004040, 0x5555444400004444], 5787196164793188416, 1085099280898722828, 6148895925092762692, 3)

def group7_0States : List Position := (readCodes 1 0x440).map (stepNumber 0xffffcccc0000cccc nodeState7)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group7_0 : verifiedNodes 0xffffcccc0000cccc target 5 group7_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 2 []] (by decide +kernel)

def nodeState8 : Position := ([0xcccc, 0xff00cc000000cc, 0xf0f0c0c00000c0c, 0x3333000000000000, 0x505040400000cccc, 0x5555444400004444], 5787196164793224396, 52428, 5787196164793188416, 1)

end Rowsffffcccc0000cccch8

end SixInput128114
