import RowSlice0217

namespace SixInput128114
open SynthesisBounds TableRestriction

namespace Rowsfff0fff0ccc0ccch8

def floors : List (Nat × Nat) := [(0xff000000cc,5), (0x33303330ccc0ccc,7), (0xf0000000c0,3), (0xccc00c0,4), (0xaaa0aaa0ccc0ccc,7), (0x777000004440000,5), (0xfff0aaa0ccc0888,7), (0xff000000cc0,5), (0xfa00fa00c800c8,6)]
set_option maxRecDepth 65536 in
lemma ready : RootEleven.priceList target floors := ⟨f_ff000000cc_5,⟨f_33303330ccc0ccc_7,⟨f_f0000000c0_3,⟨f_ccc00c0_4,⟨f_aaa0aaa0ccc0ccc_7,⟨f_777000004440000_5,⟨f_fff0aaa0ccc0888_7,⟨f_ff000000cc0_5,⟨f_fa00fa00c800c8_6,True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩
lemma floorAvailable : ∀ r ∈ floors, LowU true r.1 target r.2 := RootEleven.priceAt target floors ready
abbrev points := RootEleven.points
abbrev readCodes := RootEleven.readCodes
lemma validPoints : ptsMaskOK true true 0xfff0fff0ccc0ccc target 0xeec0cec08c00040 (points 0x1130313040c0c8c) = true := by decide +kernel
def nodeState0 : Position := ([0xccc0ccc, 0xfff00000ccc, 0xf000f000c000c0, 0xff00ff00cc00cc, 0x333033300000000, 0x555055504440444], 0, 0, 0, 0)

def group0_0States : List Position := (readCodes 4 0xf10e10d10c10).map (stepNumber 0xfff0fff0ccc0ccc nodeState0)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group0_0 : verifiedNodes 0xfff0fff0ccc0ccc target 6 group0_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 0 [], .cut 0 [], .cut 0 [], .cut 0 []] (by decide +kernel)

def nodeState1 : Position := ([0xc000c0, 0xccc0ccc, 0xfff00000ccc, 0xf000f000c000c0, 0xff00ff00cc00cc, 0x333033300000000, 0x555055504440444], 12583104, 214699212, 67555025215291584, 0)

def nodeState2 : Position := ([0xccc0ccc, 0xfff00000ccc, 0xf000f000c000c0, 0xff00ff000c000c, 0x333033300000000, 0x555055504440444], 71777214278664204, 12583104, 71777214291247308, 3)

def group2_0States : List Position := (readCodes 2 0x131140).map (stepNumber 0xfff0fff0ccc0ccc nodeState2)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group2_0 : verifiedNodes 0xfff0fff0ccc0ccc target 4 group2_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 1 [65, 3200], .cut 0 []] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound2 : excluded 0xfff0fff0ccc0ccc target 5 nodeState2 :=
  joinSelected (ps := (group2_0States ++ [])) (codes := (readCodes 57 0x8241c78231c749c1c79261c74dc82b8234dc1c72871c76982878238662872874dc0870871c729c1c71d71d88338231d81d80dc0001d82876872872971c70a31c70e30004dc0a34dc2a32878662870a31d80a31d84a3)) (by decide) (by decide) (by decide +kernel) (verified_append group2_0 (show verifiedNodes 0xfff0fff0ccc0ccc target 4 [] from True.intro))

def group1_0States : List Position := (readCodes 2 0x151150).map (stepNumber 0xfff0fff0ccc0ccc nodeState1)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group1_0 : verifiedNodes 0xfff0fff0ccc0ccc target 5 group1_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 1 [2113], .cut 1 [65]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound1 : excluded 0xfff0fff0ccc0ccc target 6 nodeState1 :=
  joinSelected (ps := ([nodeState2] ++ (group1_0States ++ []))) (codes := (readCodes 61 0x8241c78231c71c749c1c74dc4dc82b8234dc1c769c1c769c923823866823a661c729c1c71d71d88338231d80dc1d81d82dc2dc1d81d82dc1c70a31c70e30004dc0a34dc2a30a38660a71c769c1c769c0000000871d82dc1d82dc1e8)) (by decide) (by decide) (by decide +kernel) (verified_append (show verifiedNodes 0xfff0fff0ccc0ccc target 5 [nodeState2] from ⟨nodeBound2, True.intro⟩) (verified_append group1_0 (show verifiedNodes 0xfff0fff0ccc0ccc target 5 [] from True.intro)))

def group0_1States : List Position := (readCodes 25 0xc41f31731e31d31531c31f21e21d21c21f50e50d50c50d40940540f30e30d30c30f20e20d20).map (stepNumber 0xfff0fff0ccc0ccc nodeState0)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group0_1 : verifiedNodes 0xfff0fff0ccc0ccc target 6 group0_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 2 [], .cut 2 [], .cut 3 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 1 [], .cut 1 [], .cut 1 [], .cut 4 [], .cut 4 [], .cut 5 [], .cut 4 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 0 []] (by decide +kernel)

def group0_2States : List Position := (readCodes 14 0xd42c42f32b32732f51e51a51d51951c51f41e41d41).map (stepNumber 0xfff0fff0ccc0ccc nodeState0)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group0_2 : verifiedNodes 0xfff0fff0ccc0ccc target 6 group0_2States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 0 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 6 [], .cut 0 [], .cut 0 [], .cut 7 [], .cut 0 [], .cut 0 [], .cut 3 [], .cut 2 []] (by decide +kernel)

def nodeState3 : Position := ([0xccc0ccc, 0xfff00000ccc, 0xc000c000c000c0, 0xf000f000c000c0, 0xff00ff00cc00cc, 0x333033300000000, 0x555055504440444], 54044020174749888, 67555025215291584, 230531523504242688, 2)

def nodeState4 : Position := ([0xccc0ccc, 0xfff00000ccc, 0x3f003f000c000c, 0xf000f000c000c0, 0x333033300000000, 0x555055504440444], 17733194116497420, 54044020174749888, 71777214291247308, 3)

def group4_0States : List Position := (readCodes 1 0x121).map (stepNumber 0xfff0fff0ccc0ccc nodeState4)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group4_0 : verifiedNodes 0xfff0fff0ccc0ccc target 4 group4_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 0 []] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound4 : excluded 0xfff0fff0ccc0ccc target 5 nodeState4 :=
  joinSelected (ps := (group4_0States ++ [])) (codes := (readCodes 32 0x8241c78231c71c72871c769828782386628749c1c79261c74dc9278234dc4dc2870870871d80dc0001d84dc0a34dc2a3)) (by decide) (by decide) (by decide +kernel) (verified_append group4_0 (show verifiedNodes 0xfff0fff0ccc0ccc target 4 [] from True.intro))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound3 : excluded 0xfff0fff0ccc0ccc target 6 nodeState3 :=
  joinSelected (ps := ([nodeState4] ++ [])) (codes := (readCodes 32 0x8241c78231c71c749c1c74dc4dc82b8234dc1c769c1c769c9231c769c1c769c9270000872dc1d81d82dc0a31e81e80a3)) (by decide) (by decide) (by decide +kernel) (verified_append (show verifiedNodes 0xfff0fff0ccc0ccc target 5 [nodeState4] from ⟨nodeBound4, True.intro⟩) (show verifiedNodes 0xfff0fff0ccc0ccc target 5 [] from True.intro))

def group0_3States : List Position := (readCodes 3 0xd52c52f42).map (stepNumber 0xfff0fff0ccc0ccc nodeState0)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group0_3 : verifiedNodes 0xfff0fff0ccc0ccc target 6 group0_3States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 2 [], .cut 8 [], .cut 8 []] (by decide +kernel)

def nodeState5 : Position := ([0xccc0ccc, 0xfff00000ccc, 0xa000a000800080, 0xf000f000c000c0, 0xff00ff00cc00cc, 0x333033300000000, 0x555055504440444], 45036683476861056, 67555025215291584, 384219205911970884, 2)

def nodeState6 : Position := ([0xccc0ccc, 0xfff00000ccc, 0x5f005f004c004c, 0xf000f000c000c0, 0x333033300000000, 0x555055504440444], 26740530814386252, 45036683476861056, 71777214291247308, 3)

def group6_0States : List Position := (readCodes 2 0x152121).map (stepNumber 0xfff0fff0ccc0ccc nodeState6)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group6_0 : verifiedNodes 0xfff0fff0ccc0ccc target 4 group6_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 0 [], .cut 0 [1026]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound6 : excluded 0xfff0fff0ccc0ccc target 5 nodeState6 :=
  joinSelected (ps := (group6_0States ++ [])) (codes := (readCodes 32 0x82469c82369c0c7087087698087823a660871c71c70004dc4dc82b8234dc0872870874d81d80dc0001d84dc0a34dc2a3)) (by decide) (by decide) (by decide +kernel) (verified_append group6_0 (show verifiedNodes 0xfff0fff0ccc0ccc target 4 [] from True.intro))

def group5_0States : List Position := (readCodes 3 0x164352152).map (stepNumber 0xfff0fff0ccc0ccc nodeState5)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group5_0 : verifiedNodes 0xfff0fff0ccc0ccc target 5 group5_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 5 [], .cut 4 [3106], .cut 0 [1026]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound5 : excluded 0xfff0fff0ccc0ccc target 6 nodeState5 :=
  joinSelected (ps := ([nodeState6] ++ (group5_0States ++ []))) (codes := (readCodes 28 0x82469c82369c49c49c0004dc4dc82b8234dc0c71c70008230008230004d82dc1d81d82dc0a31e81e80a3)) (by decide) (by decide) (by decide +kernel) (verified_append (show verifiedNodes 0xfff0fff0ccc0ccc target 5 [nodeState6] from ⟨nodeBound6, True.intro⟩) (verified_append group5_0 (show verifiedNodes 0xfff0fff0ccc0ccc target 5 [] from True.intro)))

def group0_4States : List Position := (readCodes 8 0xd53953c53f43e43d43c43f52).map (stepNumber 0xfff0fff0ccc0ccc nodeState0)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group0_4 : verifiedNodes 0xfff0fff0ccc0ccc target 6 group0_4States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 8 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 0 []] (by decide +kernel)

def nodeState7 : Position := ([0xccc0ccc, 0xfff00000ccc, 0xaa00aa00880088, 0xf000f000c000c0, 0x333033300000000, 0x555055504440444], 47851476194164872, 71777214291247308, 384219205911970884, 2)

def group7_0States : List Position := (readCodes 6 0x952552a32932721521).map (stepNumber 0xfff0fff0ccc0ccc nodeState7)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group7_0 : verifiedNodes 0xfff0fff0ccc0ccc target 5 group7_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 0 [], .cut 0 [], .cut 8 [], .cut 8 [], .cut 0 [], .cut 0 []] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound7 : excluded 0xfff0fff0ccc0ccc target 6 nodeState7 :=
  joinSelected (ps := (group7_0States ++ [])) (codes := (readCodes 63 0x864c3a86482349c49c823c3a82386449c49c0000001c74dc8644dcc7a823823c7a8648644dc8234dc4dc4d84d80000870870004d84d84dc0870872dc0000dc1d84dc1d81d80001d82dc4dc2dc0a34dc4dc0e4c7a0e40e44dc4dc0a3c7a0a3)) (by decide) (by decide) (by decide +kernel) (verified_append group7_0 (show verifiedNodes 0xfff0fff0ccc0ccc target 5 [] from True.intro))

def group0_5States : List Position := (readCodes 6 0xf54e54d54c54f53e53).map (stepNumber 0xfff0fff0ccc0ccc nodeState0)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group0_5 : verifiedNodes 0xfff0fff0ccc0ccc target 6 group0_5States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 0 [], .cut 0 [], .cut 4 [], .cut 5 [], .cut 4 [], .cut 4 []] (by decide +kernel)

end Rowsfff0fff0ccc0ccch8

end SixInput128114
