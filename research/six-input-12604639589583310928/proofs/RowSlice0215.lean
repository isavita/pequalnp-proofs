import RowSlice0214

namespace SixInput128114
open SynthesisBounds TableRestriction

namespace Rows50ff50ff40cc40cch8

def floors : List (Nat × Nat) := [(0xff000000cc00cc,6), (0x50f0000040c0,5), (0x505500004044,4), (0x40c040c0,3), (0xaa00880088,4), (0xff000000cc,5), (0x1030103040c040c0,5), (0x40cc40cc40cc40cc,6), (0x4088408840884088,5)]
set_option maxRecDepth 65536 in
lemma ready : RootEleven.priceList target floors := ⟨f_ff000000cc00cc_6,⟨f_50f0000040c0_5,⟨f_505500004044_4,⟨f_40c040c0_3,⟨f_aa00880088_4,⟨f_ff000000cc_5,⟨f_1030103040c040c0_5,⟨f_40cc40cc40cc40cc_6,⟨f_4088408840884088_5,True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩
lemma floorAvailable : ∀ r ∈ floors, LowU true r.1 target r.2 := RootEleven.priceAt target floors ready
abbrev points := RootEleven.points
abbrev readCodes := RootEleven.readCodes
lemma validPoints : ptsMaskOK true false 0x50ff50ff40cc40cc target 0x50135013400c008c (points 0xec00ec00c04040) = true := by decide +kernel
def nodeState0 : Position := ([0x40cc40cc, 0x50ff000040cc, 0xf000f000c000c, 0xaa00aa00880088, 0xff00ff00cc00cc, 0x1033103300000000], 0, 0, 0, 0)

def group0_0States : List Position := (readCodes 25 0xa21d21921c21d50950550f40e40d40c40f30e30d30c30f20e20d20c20f10e10610d10c10410).map (stepNumber 0x50ff50ff40cc40cc nodeState0)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group0_0 : verifiedNodes 0x50ff50ff40cc40cc target 6 group0_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 0 [], .cut 1 [], .cut 1 [], .cut 1 [], .cut 1 [], .cut 1 [], .cut 1 [], .cut 1 [], .cut 1 [], .cut 1 [], .cut 2 [], .cut 3 [], .cut 4 [], .cut 3 [], .cut 5 [], .cut 5 [], .cut 5 [], .cut 5 [], .cut 6 [], .cut 7 [], .cut 7 [], .cut 1 [], .cut 1 [], .cut 1 [], .cut 1 []] (by decide +kernel)

def group0_1States : List Position := (readCodes 25 0xf42b42742f32732e32d32532c32f51e51a51d51951c51f41e41d41c41f31e31d31c31f21e21).map (stepNumber 0x50ff50ff40cc40cc nodeState0)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group0_1 : verifiedNodes 0x50ff50ff40cc40cc target 6 group0_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 1 [], .cut 1 [], .cut 1 [], .cut 1 [], .cut 1 [], .cut 1 [], .cut 1 [], .cut 1 [], .cut 1 [], .cut 1 [], .cut 1 [], .cut 1 [], .cut 1 [], .cut 7 [], .cut 1 [], .cut 1 [], .cut 1 [], .cut 1 [], .cut 1 [], .cut 1 [], .cut 1 [], .cut 1 [], .cut 1 [], .cut 5 [], .cut 1 []] (by decide +kernel)

def group0_2States : List Position := (readCodes 15 0xd54954c54454f53e53d53c53f43b43743f52e52d52c52).map (stepNumber 0x50ff50ff40cc40cc nodeState0)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group0_2 : verifiedNodes 0x50ff50ff40cc40cc target 6 group0_2States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 1 [], .cut 1 [], .cut 1 [], .cut 1 [], .cut 8 [], .cut 5 [], .cut 5 [], .cut 7 [], .cut 7 [], .cut 7 [], .cut 7 [], .cut 5 [], .cut 5 [], .cut 5 [], .cut 5 []] (by decide +kernel)

def nodeState1 : Position := ([0x40cc40cc, 0x50ff000040cc, 0xf000f000c000c, 0xaa00aa00880088, 0xcc00cc00cc00cc], 57421771435671756, 71777214291247308, 1167294539648466944, 2)

def group1_0States : List Position := (readCodes 16 0xf43e43d43c43f42e42d42c42f41e41d41c41f40e40d40c40).map (stepNumber 0x50ff50ff40cc40cc nodeState1)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group1_0 : verifiedNodes 0x50ff50ff40cc40cc target 5 group1_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 5 [], .cut 5 [], .cut 5 [], .cut 3 [], .cut 1 [2082], .cut 1 [2082], .cut 1 [2082], .cut 1 [2082], .cut 1 [2082], .cut 1 [2082], .cut 1 [2082], .cut 1 [2082], .cut 7 [], .cut 7 [], .cut 7 [], .cut 4 []] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound1 : excluded 0x50ff50ff40cc40cc target 6 nodeState1 :=
  joinSelected (ps := (group1_0States ++ [])) (codes := (readCodes 64 0x9268641cf0001c77971c70001c78641c700092679779700086682308f00008779708700008782308700086679779700078f8237870001d87977870001d88231d800078f79778f00090f7979070000a38239070000a379779700090f82390f)) (by decide) (by decide) (by decide +kernel) (verified_append group1_0 (show verifiedNodes 0x50ff50ff40cc40cc target 5 [] from True.intro))

def group0_3States : List Position := (readCodes 4 0xf54e54a54654).map (stepNumber 0x50ff50ff40cc40cc nodeState0)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group0_3 : verifiedNodes 0x50ff50ff40cc40cc target 6 group0_3States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 5 [], .cut 7 [], .cut 5 [], .cut 5 []] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound0 : excluded 0x50ff50ff40cc40cc target 7 nodeState0 :=
  joinSelected (ps := (group0_0States ++ (group0_1States ++ (group0_2States ++ ([nodeState1] ++ (group0_3States ++ [])))))) (codes := (readCodes 204 0x7978237970000000000000000008238230007970007970001c78641c70009268238230009268648240001c78231c70000000001cf00008782308700086692786600086682382300008792708700000000008f0000870000870004d81c70c70004d80004980000871c708700078f82378f000000c3383300000082382300078fc3378f00078fba77870001d87977870001d8ba71d800078f79778f00078f1c71c70001d8d361d70001d81c71c700078fd3678f00078f08708700000049709700000008708700078f497487000000000907000b8f797b870000a3ba7b870000a3797797000b8fba7b8f000b8f1c71c70000e49260e30000e41c71c7000b8f926b8f000b8f0870870000a38660a30000a3087087000b8f866b8f0004b378f78f000b8f000b8f000b8f78f78f0004b30004a3)) (by decide) (by decide) (by decide +kernel) (verified_append group0_0 (verified_append group0_1 (verified_append group0_2 (verified_append (show verifiedNodes 0x50ff50ff40cc40cc target 6 [nodeState1] from ⟨nodeBound1, True.intro⟩) (verified_append group0_3 (show verifiedNodes 0x50ff50ff40cc40cc target 6 [] from True.intro))))))

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
lemma result : LowU true 0x50ff50ff40cc40cc target 8 :=
  certifiedStarts (mask := 0x50135013400c008c) (flip := false) (pts := points 0xec00ec00c04040) (states := [[0x40cc40cc, 0x50ff000040cc, 0xf000f000c000c, 0xaa00aa00880088, 0xff00ff00cc00cc, 0x1033103300000000]])
    (by decide +kernel) (by decide +kernel) ⟨nodeBound0, True.intro⟩

end Rows50ff50ff40cc40cch8

lemma f_50ff50ff40cc40cc_8 : LowU true 0x50ff50ff40cc40cc target 8 := Rows50ff50ff40cc40cch8.result

end SixInput128114
