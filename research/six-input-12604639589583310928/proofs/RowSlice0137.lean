import RowSlice0136

namespace SixInput128114
open SynthesisBounds TableRestriction

namespace Rowsffff00ffcccc00cch9

def floors : List (Nat × Nat) := [(0xffff0000cccc0000,7), (0xffff00cc000000cc,7), (0xffff000000000000,5), (0xcccc00c0,5), (0x33330033cccc00cc,7), (0xcccc00cccccc00cc,7), (0xcc0000cccc0000cc,6), (0xff000000cc,5), (0xc8c800c8,5), (0x5f5f00004c4c0000,6), (0xc4c400c4c4c400c4,6), (0xaa88880088,5), (0xccc000c0ccc000c0,6), (0xfa00fa00c800c8,6), (0x7700000044,4)]
set_option maxRecDepth 65536 in
lemma ready : RootEleven.priceList target floors := ⟨f_ffff0000cccc0000_7,⟨f_ffff00cc000000cc_7,⟨f_ffff000000000000_5,⟨f_cccc00c0_5,⟨f_33330033cccc00cc_7,⟨f_cccc00cccccc00cc_7,⟨f_cc0000cccc0000cc_6,⟨f_ff000000cc_5,⟨f_c8c800c8_5,⟨f_5f5f00004c4c0000_6,⟨f_c4c400c4c4c400c4_6,⟨f_aa88880088_5,⟨f_ccc000c0ccc000c0_6,⟨f_fa00fa00c800c8_6,⟨f_7700000044_4,True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
lemma floorAvailable : ∀ r ∈ floors, LowU true r.1 target r.2 := RootEleven.priceAt target floors ready
abbrev points := RootEleven.points
abbrev readCodes := RootEleven.readCodes
lemma validPoints : ptsMaskOK true true 0xffff00ffcccc00cc target 0xaeec00ec88c00040 (points 0x51130013440c008c) = true := by decide +kernel
def nodeState0 : Position := ([0xcccc00cc, 0xff000000cc, 0xff00ff00cc00cc, 0xf0f000f0c0c000c, 0x3333003300000000, 0x5555005544440044], 0, 0, 0, 0)

def group0_0States : List Position := (readCodes 25 0xc31f21b21721f50e50d50c50d40940540f30e30d30c30f20e20d20c20f10e10610d10c10410).map (stepNumber 0xffff00ffcccc00cc nodeState0)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group0_0 : verifiedNodes 0xffff00ffcccc00cc target 7 group0_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 0 [], .cut 0 [], .cut 0 [], .cut 1 [], .cut 0 [], .cut 0 [], .cut 2 [], .cut 3 [], .cut 2 [], .cut 3 [], .cut 2 [], .cut 3 [], .cut 2 [], .cut 3 [], .cut 4 [], .cut 5 [], .cut 5 [], .cut 2 [], .cut 3 [], .cut 2 [], .cut 3 [], .cut 0 [], .cut 6 [], .cut 0 [], .cut 0 []] (by decide +kernel)

def nodeState1 : Position := ([0xcccc00cc, 0xff00ff00cc00cc, 0xf0f000f0c0c000c, 0xf0f00ff0c0c00cc, 0x3333003300000000, 0x5555005544440044], 1085087130638352588, 1095216660684, 1085086099846201356, 1)

def group1_0States : List Position := (readCodes 25 0xf41e41d41c41f31e31631d31c31431f21e21621d21c21421f30b30e30630d30c30830430030).map (stepNumber 0xffff00ffcccc00cc nodeState1)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group1_0 : verifiedNodes 0xffff00ffcccc00cc target 6 group1_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 1 [], .cut 2 [], .cut 7 [], .cut 2 [], .cut 3 [1059], .cut 2 [], .cut 2 [], .cut 7 [], .cut 3 [1059], .cut 7 [], .cut 7 [], .cut 7 [], .cut 7 [], .cut 7 [], .cut 7 [], .cut 7 [], .cut 7 [], .cut 7 [], .cut 7 [], .cut 7 [], .cut 7 [], .cut 5 [1059], .cut 5 [1059], .cut 5 [1059], .cut 5 [1059]] (by decide +kernel)

def group1_1States : List Position := (readCodes 14 0xe52d52c52f42e42d42c42f32b32732f51e51d51c51).map (stepNumber 0xffff00ffcccc00cc nodeState1)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group1_1 : verifiedNodes 0xffff00ffcccc00cc target 6 group1_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 7 [], .cut 7 [], .cut 7 [], .cut 7 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 5 [1059], .cut 5 [1059], .cut 5 [1059], .cut 5 [1059], .cut 8 [1059], .cut 9 [], .cut 10 [1059]] (by decide +kernel)

def nodeState2 : Position := ([0xcccc00cc, 0xff00ff00cc00cc, 0xf0f000f0c0c000c, 0xf0f00ff0c0c00cc, 0x3333003300000000, 0x5050005040400040, 0x5555005544440044], 5787125865846407232, 1085086099846201356, 6148821232461807684, 3)

def group2_0States : List Position := (readCodes 5 0x263253153250150).map (stepNumber 0xffff00ffcccc00cc nodeState2)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group2_0 : verifiedNodes 0xffff00ffcccc00cc target 5 group2_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 3 [1059], .cut 2 [], .cut 0 [1026], .cut 0 [], .cut 9 []] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound2 : excluded 0xffff00ffcccc00cc target 6 nodeState2 :=
  joinSelected (ps := (group2_0States ++ [])) (codes := (readCodes 30 0x1c782469c82369c8239279278231d800069c1d81d80000001d81d89378231d80870dc7977970dc0a30000000a3)) (by decide) (by decide) (by decide +kernel) (verified_append group2_0 (show verifiedNodes 0xffff00ffcccc00cc target 5 [] from True.intro))

def group1_2States : List Position := (readCodes 9 0xd53953c53f43e43a43d43943c43).map (stepNumber 0xffff00ffcccc00cc nodeState1)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group1_2 : verifiedNodes 0xffff00ffcccc00cc target 6 group1_2States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 5 [1059], .cut 5 [1059], .cut 5 [1059], .cut 5 [1059], .cut 5 [1059], .cut 5 [1059], .cut 7 [], .cut 9 [], .cut 9 []] (by decide +kernel)

def nodeState3 : Position := ([0xcccc00cc, 0xff00ff00cc00cc, 0xa0a00aa08080088, 0xf0f000f0c0c000c, 0x3333003300000000, 0x5555005544440044], 723391420425568392, 1085087130638352588, 6148821232461807684, 2)

def group3_0States : List Position := (readCodes 10 0x952552a42942a32932621421620420).map (stepNumber 0xffff00ffcccc00cc nodeState3)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group3_0 : verifiedNodes 0xffff00ffcccc00cc target 5 group3_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 2 [], .cut 2 [], .cut 7 [], .cut 7 [], .cut 0 [], .cut 0 [], .cut 5 [1059, 2080], .cut 5 [1059, 2080], .cut 9 [], .cut 0 [1026]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound3 : excluded 0xffff00ffcccc00cc target 6 nodeState3 :=
  joinSelected (ps := (group3_0States ++ [])) (codes := (readCodes 63 0x8649368648237a07a08239368238647a07a00000001c71d88641d80008238230008648641d88231d81d88660d80000870870008668661d80870877871d87870dc0000dc0dc1d81d87870007870a31d81d80e40000e40e41d81d80a30000a3)) (by decide) (by decide) (by decide +kernel) (verified_append group3_0 (show verifiedNodes 0xffff00ffcccc00cc target 5 [] from True.intro))

def group1_3States : List Position := (readCodes 6 0xf54e54d54c54f53e53).map (stepNumber 0xffff00ffcccc00cc nodeState1)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group1_3 : verifiedNodes 0xffff00ffcccc00cc target 6 group1_3States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 7 [], .cut 7 [], .cut 5 [1059], .cut 5 [1059], .cut 5 [1059], .cut 5 [1059]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound1 : excluded 0xffff00ffcccc00cc target 7 nodeState1 :=
  joinSelected (ps := (group1_0States ++ (group1_1States ++ ([nodeState2] ++ (group1_2States ++ ([nodeState3] ++ (group1_3States ++ []))))))) (codes := (readCodes 164 0x8649268240008231c71c70008239268230008641c71c70001d81c71c70000007a07a00000001c71c70001d87a01d70001d88231d8000000d379370000008238230001d8d371d800086669c69c0000871c708700008769c0870008661c70c70000878230870008669278660008668238230000879270870000000000970000dc1c71c700079769c7970007971c71c70000dc69c79800079782379700087ae3b87a00087a823823000797e3b7970007971d87870000dc0007870000dc1d81d80007970007970007970870870000dc0000dc0000dc0870870007970006870000001d81d80000a30000a30000a31d81d8000000000000)) (by decide) (by decide) (by decide +kernel) (verified_append group1_0 (verified_append group1_1 (verified_append (show verifiedNodes 0xffff00ffcccc00cc target 6 [nodeState2] from ⟨nodeBound2, True.intro⟩) (verified_append group1_2 (verified_append (show verifiedNodes 0xffff00ffcccc00cc target 6 [nodeState3] from ⟨nodeBound3, True.intro⟩) (verified_append group1_3 (show verifiedNodes 0xffff00ffcccc00cc target 6 [] from True.intro)))))))

def group0_1States : List Position := (readCodes 11 0xc51f41e41a41d41941c41f31e31a31d31).map (stepNumber 0xffff00ffcccc00cc nodeState0)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group0_1 : verifiedNodes 0xffff00ffcccc00cc target 7 group0_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 0 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 5 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 0 []] (by decide +kernel)

def nodeState4 : Position := ([0xcccc00cc, 0xff00ff00cc00cc, 0xf0f000f0c0c000c, 0x3333003300000000, 0x5555005544440044, 0x555500ff444400cc], 6148821962606248140, 1095216660684, 6148821232461807684, 1)

def group4_0States : List Position := (readCodes 25 0xe51651d51c51451f41e41641d41c41441f31e31d31c31f21e21d21c21f50e50650d50c50450).map (stepNumber 0xffff00ffcccc00cc nodeState4)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group4_0 : verifiedNodes 0xffff00ffcccc00cc target 6 group4_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 2 [], .cut 2 [], .cut 3 [1027], .cut 2 [], .cut 2 [], .cut 3 [1027], .cut 7 [], .cut 7 [], .cut 7 [], .cut 7 [], .cut 5 [1027], .cut 5 [1027], .cut 5 [1027], .cut 5 [1027], .cut 7 [], .cut 7 [], .cut 7 [], .cut 7 [], .cut 7 [], .cut 7 [], .cut 7 [], .cut 7 [], .cut 7 [], .cut 7 [], .cut 7 []] (by decide +kernel)

def group4_1States : List Position := (readCodes 9 0xe42d42542c42f32e32d32c32f51).map (stepNumber 0xffff00ffcccc00cc nodeState4)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group4_1 : verifiedNodes 0xffff00ffcccc00cc target 6 group4_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 7 [], .cut 5 [1027], .cut 5 [1027], .cut 5 [1027], .cut 5 [1027], .cut 8 [1027], .cut 9 [], .cut 9 [], .cut 10 [1027]] (by decide +kernel)

def nodeState5 : Position := ([0xcccc00cc, 0xff00ff00cc00cc, 0xf0f000f0c0c000c, 0x3333003300000000, 0x5050005040400040, 0x555500ff444400cc], 5787125865846407232, 1085086099846201356, 6148821232461807684, 3)

def group5_0States : List Position := (readCodes 8 0xb54754942542641441a40940).map (stepNumber 0xffff00ffcccc00cc nodeState5)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group5_0 : verifiedNodes 0xffff00ffcccc00cc target 5 group5_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 8 [1027], .cut 11 [], .cut 7 [3074], .cut 7 [3074], .cut 0 [1026], .cut 9 [], .cut 8 [2051], .cut 0 [2]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound5 : excluded 0xffff00ffcccc00cc target 6 nodeState5 :=
  joinSelected (ps := (group5_0States ++ [])) (codes := (readCodes 66 0x7a0c74e3a8348231d81d8823e3a823c741d81d88239268239271c71c79279269268231c71c74d869c0988261d809882669c69c4d81d81d80000000874dc1c71c77870007877871c71c74dc0004dc0a31c71c70009269260001c71c70a39260a3)) (by decide) (by decide) (by decide +kernel) (verified_append group5_0 (show verifiedNodes 0xffff00ffcccc00cc target 5 [] from True.intro))

def group4_2States : List Position := (readCodes 5 0xe52d52552c52f42).map (stepNumber 0xffff00ffcccc00cc nodeState4)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group4_2 : verifiedNodes 0xffff00ffcccc00cc target 6 group4_2States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 11 [], .cut 7 [], .cut 9 [], .cut 9 [], .cut 7 []] (by decide +kernel)

end Rowsffff00ffcccc00cch9

end SixInput128114
