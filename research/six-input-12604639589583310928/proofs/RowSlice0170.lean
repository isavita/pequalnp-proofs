import RowSlice0169

namespace SixInput128114
open SynthesisBounds TableRestriction

namespace Rowsffffffff0000cccch9

def floors : List (Nat × Nat) := [(0xffff00000000cccc,7), (0xf5f50000c4c4,7), (0xffffff000000cc00,8), (0xffffffff000000cc,8), (0xff000000cc00,6), (0xffffffff0000c0c0,8), (0xf0f00000c0c0,5), (0xffff000000000000,5), (0xffffcccc0000cccc,8), (0xcfcfcfcf00000000,6), (0xfafafafa00000000,6), (0xcfcfcfcf0000cccc,8), (0xf3f30000c0c0,6), (0xffffffff00004444,8), (0xeeee000000000000,5), (0x2222777700004444,7), (0x555500004444,5), (0x7777000000000000,5), (0xffffc0c00000c0c0,7), (0x3333555500004444,7), (0xcccc0000cccc,5), (0x2222eeee0000cccc,8), (0xff000000cc,5), (0xffff00cc000000cc,7)]
set_option maxRecDepth 65536 in
lemma ready : RootEleven.priceList target floors := ⟨f_ffff00000000cccc_7,⟨f_f5f50000c4c4_7,⟨f_ffffff000000cc00_8,⟨f_ffffffff000000cc_8,⟨f_ff000000cc00_6,⟨f_ffffffff0000c0c0_8,⟨f_f0f00000c0c0_5,⟨f_ffff000000000000_5,⟨f_ffffcccc0000cccc_8,⟨f_cfcfcfcf00000000_6,⟨f_fafafafa00000000_6,⟨f_cfcfcfcf0000cccc_8,⟨f_f3f30000c0c0_6,⟨f_ffffffff00004444_8,⟨f_eeee000000000000_5,⟨f_2222777700004444_7,⟨f_555500004444_5,⟨f_7777000000000000_5,⟨f_ffffc0c00000c0c0_7,⟨f_3333555500004444_7,⟨f_cccc0000cccc_5,⟨f_2222eeee0000cccc_8,⟨f_ff000000cc_5,⟨f_ffff00cc000000cc_7,True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
lemma floorAvailable : ∀ r ∈ floors, LowU true r.1 target r.2 := RootEleven.priceAt target floors ready
abbrev points := RootEleven.points
abbrev readCodes := RootEleven.readCodes
lemma validPoints : ptsMaskOK true true 0xffffffff0000cccc target 0xaeecacec00004040 (points 0x5113531300008c8c) = true := by decide +kernel
def nodeState0 : Position := ([0xcccc, 0xffff0000cccc, 0xff00ff000000cc, 0xf0f0f0f00000c0c, 0x3333333300000000, 0x5555555500004444], 0, 0, 0, 0)

def group0_0States : List Position := (readCodes 10 0xc30f20720e20d20520c20f10b10710).map (stepNumber 0xffffffff0000cccc nodeState0)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group0_0 : verifiedNodes 0xffffffff0000cccc target 7 group0_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 0 [], .cut 1 [], .cut 1 [], .cut 2 [], .cut 3 [], .cut 4 [], .cut 2 [], .cut 2 [], .cut 2 [], .cut 5 []] (by decide +kernel)

def nodeState1 : Position := ([0xcccc, 0xffff0000cccc, 0xff00ff000000cc, 0xf0f0f0f00000c0c, 0xf0f0f0f0000cccc, 0x3333333300000000, 0x5555555500004444], 1085102592318557388, 52428, 1085102592318508044, 1)

def group1_0States : List Position := (readCodes 4 0xb40740b30630).map (stepNumber 0xffffffff0000cccc nodeState1)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group1_0 : verifiedNodes 0xffffffff0000cccc target 6 group1_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 5 [1093], .cut 5 [1093], .cut 5 [], .cut 5 [1093]] (by decide +kernel)

def nodeState2 : Position := ([0xffff0000cccc, 0xff00ff000000cc, 0xf0f0f0f00000c0c, 0xf0f0f0f0000cccc, 0x333333330000cccc, 0x5555555500004444], 3689348813882969292, 52428, 3689348813882916864, 1)

def group2_0States : List Position := (readCodes 23 0xb43843b52852b42842b32732a50950b40840b30630830430030b20620820420a10910).map (stepNumber 0xffffffff0000cccc nodeState2)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group2_0 : verifiedNodes 0xffffffff0000cccc target 5 group2_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 1 [1092, 1093], .cut 2 [1093, 1094], .cut 1 [1092, 1093], .cut 6 [1059], .cut 1 [1092, 1093], .cut 1 [1092, 1093], .cut 7 [], .cut 1 [1092, 1093], .cut 7 [], .cut 1 [1092, 1093], .cut 1 [1092, 1093], .cut 8 [1093, 1094], .cut 1 [1092, 1093], .cut 1 [1092, 1093], .cut 7 [], .cut 5 [1061], .cut 5 [1093, 1094], .cut 6 [1059], .cut 9 [], .cut 1 [1092, 1093], .cut 10 [], .cut 11 [1061], .cut 5 [3106, 1094]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound2 : excluded 0xffffffff0000cccc target 6 nodeState2 :=
  joinSelected (ps := (group2_0States ++ [])) (codes := (readCodes 171 0xe41c71c70a3bb00a30a31c71c70e4bb00e31e61c71c79079269079071c71c71e69261e60000a3b8f9079279079070a3907000927927000e3ae3a0871c7087087e3a0870001c70c70000a30a30879270870870a30870009271e40000000e6c7a1c71c7ba73cf3c7ba71c71c7c7a3cf1cfba70a30a3c7a2ab0abc7a0a30a3ba72ab2a3ba7907907c7ab0fb07c7a907907ba7b0f90fba7087087c7a28f08fc7a087087ba728f2872fa1c71c7000d369360001c71c72fad36d260000a30a32fac330b32fa0a30a3000c33c230009079072fa000d072fa9079070000000000000870872fa0002fa2fa087087000000c072faba7ba7000fb7fa7000ba7ba72fafb7bb7)) (by decide) (by decide) (by decide +kernel) (verified_append group2_0 (show verifiedNodes 0xffffffff0000cccc target 5 [] from True.intro))

def group1_1States : List Position := (readCodes 1 0x550).map (stepNumber 0xffffffff0000cccc nodeState1)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group1_1 : verifiedNodes 0xffffffff0000cccc target 6 group1_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 7 []] (by decide +kernel)

def nodeState3 : Position := ([0xffff0000cccc, 0xff00ff000000cc, 0xf0f0f0f00000c0c, 0xf0f0f0f0000cccc, 0x3333333300000000, 0x333333330000cccc, 0x5555555500004444], 3689348813882969292, 52428, 3689348813882916864, 1)

def group3_0States : List Position := (readCodes 9 0x53343243142050340330030020).map (stepNumber 0xffffffff0000cccc nodeState3)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group3_0 : verifiedNodes 0xffffffff0000cccc target 5 group3_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 7 [], .cut 7 [], .cut 5 [3140, 1094], .cut 1 [1092, 1093], .cut 8 [1093], .cut 11 [1093, 1094], .cut 12 [1060], .cut 5 [3106, 1094], .cut 11 [1061]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound3 : excluded 0xffffffff0000cccc target 6 nodeState3 :=
  joinSelected (ps := (group3_0States ++ [])) (codes := (readCodes 78 0x1c70a31c70e39261c79261c78231c79261c7926b8fb8f0a3000000000907907e3a0870870c70a30870871e40878070000878661c73c71c71cf0a30ab0a32a3ba7c7ac7aba7ba7c7ac7aba708708f0872871c79361c7d260a30b30a3000000a7a2fa2fa000a7aa7a000087a7a087000ba7fa7ba7bb7)) (by decide) (by decide) (by decide +kernel) (verified_append group3_0 (show verifiedNodes 0xffffffff0000cccc target 5 [] from True.intro))

def group1_2States : List Position := (readCodes 25 0xb43743742642542442a61961b51851b41741341641541841441041b31631831431031a21921).map (stepNumber 0xffffffff0000cccc nodeState1)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group1_2 : verifiedNodes 0xffffffff0000cccc target 6 group1_2States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 1 [1092], .cut 2 [1093], .cut 7 [], .cut 1 [1092], .cut 6 [], .cut 1 [1092], .cut 1 [1092], .cut 7 [], .cut 1 [1092], .cut 7 [], .cut 5 [1092], .cut 1 [1092], .cut 5 [3140], .cut 5 [3140], .cut 1 [1092], .cut 8 [1093], .cut 1 [1092], .cut 1 [1092], .cut 7 [], .cut 2 [67], .cut 4 [1091], .cut 2 [2115], .cut 4 [1091], .cut 5 [], .cut 5 [1093]] (by decide +kernel)

def group1_3States : List Position := (readCodes 12 0xb64a64964864b54a54954854b63863a53953).map (stepNumber 0xffffffff0000cccc nodeState1)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group1_3 : verifiedNodes 0xffffffff0000cccc target 6 group1_3States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 11 [1093], .cut 12 [1092], .cut 1 [1092], .cut 10 [], .cut 5 [34], .cut 11 [1093], .cut 12 [], .cut 5 [3106], .cut 10 [], .cut 1 [1028], .cut 1 [2052], .cut 10 []] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound1 : excluded 0xffffffff0000cccc target 7 nodeState1 :=
  joinSelected (ps := (group1_0States ++ ([nodeState2] ++ (group1_1States ++ ([nodeState3] ++ (group1_2States ++ (group1_3States ++ []))))))) (codes := (readCodes 195 0x8649268248231c71c78239268238641c71c70001c71c70009269260001c71c7000926926000823823000927927000823823000927927000e3ae3a0871c7087087e3a0870001c70c7087823087000927927000823823087927087000000866c7a1c71c7ba73cf3c7ba71c71c7c7a3cf1cfba7823823c7aa2b82bc7a823823ba7a2ba23ba7000ba7c7a000c7ac7a000c7aba7000ba7ba7087087c7a28f08fc7a087087ba728f287a7a1c71c7000d369360001c71c7a7ad36d26000823823a7ac33833a7a823823000c33c23000000000a7a000a7aa7a000a7a000000000000087087a7a000a7aa7a087087000000000a7aba7ba7000fb7fa7000ba7ba7a7afb7bb70e41c71c70a39260a30a31c71c70e49260e3000000000000000b8f0000870870a30000a3)) (by decide) (by decide) (by decide +kernel) (verified_append group1_0 (verified_append (show verifiedNodes 0xffffffff0000cccc target 6 [nodeState2] from ⟨nodeBound2, True.intro⟩) (verified_append group1_1 (verified_append (show verifiedNodes 0xffffffff0000cccc target 6 [nodeState3] from ⟨nodeBound3, True.intro⟩) (verified_append group1_2 (verified_append group1_3 (show verifiedNodes 0xffffffff0000cccc target 6 [] from True.intro)))))))

def group0_1States : List Position := (readCodes 2 0xf30e30).map (stepNumber 0xffffffff0000cccc nodeState0)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group0_1 : verifiedNodes 0xffffffff0000cccc target 7 group0_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 5 [], .cut 5 []] (by decide +kernel)

def nodeState4 : Position := ([0xcccc, 0xffff0000cccc, 0xff00ff000000cc, 0xf0f0f0f00000c0c, 0x333333330000cccc, 0x5555555500004444], 3689348813882969292, 52428, 3689348813882916864, 1)

def group4_0States : List Position := (readCodes 25 0xf41b41e41d41c41841f31b31e31d31c31831f21e21a21d21921c21f50e50d50c50f40b40740).map (stepNumber 0xffffffff0000cccc nodeState4)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group4_0 : verifiedNodes 0xffffffff0000cccc target 6 group4_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 5 [], .cut 5 [1061], .cut 5 [1061], .cut 13 [1061], .cut 13 [1061], .cut 13 [1061], .cut 7 [], .cut 1 [1060], .cut 1 [1060], .cut 1 [1060], .cut 2 [1061], .cut 1 [1060], .cut 1 [1060], .cut 7 [], .cut 1 [1060], .cut 1 [1060], .cut 1 [1060], .cut 1 [1060], .cut 1 [1060], .cut 8 [1061], .cut 1 [1060], .cut 1 [1060], .cut 1 [1060], .cut 1 [1060], .cut 1 [1060]] (by decide +kernel)

def group4_1States : List Position := (readCodes 25 0xe53d53c53f43e43d43c43f52e52d52c52f42e42d42c42f32e32d32c32f51e51a51d51951c51).map (stepNumber 0xffffffff0000cccc nodeState4)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group4_1 : verifiedNodes 0xffffffff0000cccc target 6 group4_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 1 [1060], .cut 1 [1060], .cut 1 [1060], .cut 7 [], .cut 1 [1060], .cut 1 [1060], .cut 4 [1059], .cut 4 [1059], .cut 4 [1059], .cut 4 [1059], .cut 4 [1059], .cut 4 [1059], .cut 4 [1059], .cut 4 [1059], .cut 4 [1059], .cut 4 [1059], .cut 4 [1059], .cut 4 [1059], .cut 6 [1059], .cut 9 [], .cut 12 [1060], .cut 9 [], .cut 1 [1060], .cut 1 [1060], .cut 1 [1060]] (by decide +kernel)

def group4_2States : List Position := (readCodes 5 0xf54e54d54c54f53).map (stepNumber 0xffffffff0000cccc nodeState4)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group4_2 : verifiedNodes 0xffffffff0000cccc target 6 group4_2States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 10 [], .cut 14 [], .cut 15 [3109], .cut 16 [1027], .cut 17 []] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound4 : excluded 0xffffffff0000cccc target 7 nodeState4 :=
  joinSelected (ps := (group4_0States ++ (group4_1States ++ (group4_2States ++ [])))) (codes := (readCodes 180 0x8641c71c7000823bb08230008231c71c7000864bb0863000866e3a8260000871c7087000087e3a0870008661c70c7000bab823823000087927087000087823087000bab927923000c7a1c71c7000ba73cf3c7000ba71c71c7000c7a3cf1cf000ba7823823000c7aa2b82b000c7a823823000ba7a2ba23000ba7087087000c7a28f08f000c7a087087000ba728f287000a7a1c71c7000000d369360000001c71c7000a7ad36d26000000823823000a7ac33833000a7a823823000000c33c23000000087087000a7ac76fab000a7a087087000000c76c66000a7aba7ba7000000fb7fa7000000ba7ba7000a7afb7bb70001e61c71c70009079269070009071c71c70001e69261e6000000000b8f)) (by decide) (by decide) (by decide +kernel) (verified_append group4_0 (verified_append group4_1 (verified_append group4_2 (show verifiedNodes 0xffffffff0000cccc target 6 [] from True.intro))))

end Rowsffffffff0000cccch9

end SixInput128114
