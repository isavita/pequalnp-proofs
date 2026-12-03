import RowSlice0187

namespace SixInput128114
open SynthesisBounds TableRestriction

namespace Rowsff00ffc0ccc0cch8

def floors : List (Nat × Nat) := [(0xc000c000,3), (0xff000000cc,5)]
set_option maxRecDepth 65536 in
lemma ready : RootEleven.priceList target floors := ⟨f_c000c000_3,⟨f_ff000000cc_5,True.intro⟩⟩
lemma floorAvailable : ∀ r ∈ floors, LowU true r.1 target r.2 := RootEleven.priceAt target floors ready
abbrev points := RootEleven.points
abbrev readCodes := RootEleven.readCodes
lemma validPoints : ptsMaskOK true true 0xff00ffc0ccc0cc target 0xec00ec80c04040 (points 0x130013400c808c) = true := by decide +kernel
def nodeState0 : Position := ([0xc000c000, 0xc0ccc0cc, 0xff0000c0cc, 0xf000f000c000c, 0x33003300000000, 0x55005540444044], 0, 0, 0, 0)

def group0_0States : List Position := (readCodes 12 0xd30930530f20e20a20d20920c20f10b10710).map (stepNumber 0xff00ffc0ccc0cc nodeState0)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group0_0 : verifiedNodes 0xff00ffc0ccc0cc target 6 group0_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 0 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 1 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 0 []] (by decide +kernel)

def nodeState1 : Position := ([0xc0ccc0cc, 0xff0000c0cc, 0xf000f000c000c, 0x330033c000c000, 0x55005540444044], 14355446076850176, 3221274624, 14355442855575552, 1)

def group1_0States : List Position := (readCodes 25 0xc31f21e21a21d21921c21f40e40d40c40f30e30d30c30f20e20d20c20f10e10610d10c10410).map (stepNumber 0xff00ffc0ccc0cc nodeState1)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group1_0 : verifiedNodes 0xff00ffc0ccc0cc target 5 group1_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 0 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 0 []] (by decide +kernel)

def group1_1States : List Position := (readCodes 21 0xf43e43d43c43f42742e42d42542c42f32e32d32c32f41e41d41c41f31e31d31).map (stepNumber 0xff00ffc0ccc0cc nodeState1)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group1_1 : verifiedNodes 0xff00ffc0ccc0cc target 5 group1_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 0 [], .cut 0 [], .cut 0 [], .cut 1 [], .cut 1 [], .cut 1 [], .cut 1 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 0 []] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound1 : excluded 0xff00ffc0ccc0cc target 6 nodeState1 :=
  joinSelected (ps := (group1_0States ++ (group1_1States ++ []))) (codes := (readCodes 160 0x8643cf1cf0007971c71c70007973cf3c70008641c71c70004d80004980000871c70870000870000870004d81c70c700008782308700086679779700086682308f0000877970870001d81c71c700078f7a078f00078f1c71c70001d87a01d70001d88231d800078f79778f00078f8237870001d879778700078f08708700000049709700000008708700078f4974870000e41c71c700090f92690f00090f1c71c70000e4926d200000a379779700090f82390f00090f7979070000a382390700090f0870870000a38660a30000a308708700090f86680f0004b378f78f00090f00090f00090f78f78f0004b30004a3)) (by decide) (by decide) (by decide +kernel) (verified_append group1_0 (verified_append group1_1 (show verifiedNodes 0xff00ffc0ccc0cc target 5 [] from True.intro)))

def group0_1States : List Position := (readCodes 25 0xe51d51c51d41941541f31e31d31c31f21e21621d21c21421f50b50e50d50c50850d40940540).map (stepNumber 0xff00ffc0ccc0cc nodeState0)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group0_1 : verifiedNodes 0xff00ffc0ccc0cc target 6 group0_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 0 [], .cut 0 [], .cut 0 [], .cut 1 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 0 []] (by decide +kernel)

def group0_2States : List Position := (readCodes 25 0xe53d53553c53f43e43d43c43f52e52d52c52f42e42a42d42942c42f32e32a32d32932c32f51).map (stepNumber 0xff00ffc0ccc0cc nodeState0)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group0_2 : verifiedNodes 0xff00ffc0ccc0cc target 6 group0_2States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 0 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 1 [], .cut 1 [], .cut 1 [], .cut 1 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 0 []] (by decide +kernel)

def group0_3States : List Position := (readCodes 6 0xf54e54d54c54f53753).map (stepNumber 0xff00ffc0ccc0cc nodeState0)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group0_3 : verifiedNodes 0xff00ffc0ccc0cc target 6 group0_3States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 0 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 0 []] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound0 : excluded 0xff00ffc0ccc0cc target 7 nodeState0 :=
  joinSelected (ps := (group0_0States ++ ([nodeState1] ++ (group0_1States ++ (group0_2States ++ (group0_3States ++ [])))))) (codes := (readCodes 192 0x8649268240008231c71c70008239268230008641c71c70004d80004980000871c70870000870000870004d81c70c70000878230870008669278660008668238230000879270870001d81c71c700078f7a078f00078f1c71c70001d87a01d700078f82378f000000c3383300000082382300078fc3378f00078f08708700000049709700000008708700078f4974870000e41c71c70000a39260a30000a31c71c70000e49260e30000000009070001e80870870000a38660a30000a30870870001e88661e40004b378f78f0000a30000a30000a378f78f0004b30004a30000003cf1cf0007971c71c70007973cf3c70000001c71c700000000000000000000008f00079778f78f0000001d81d800000078f7870007971d87870000000003e8)) (by decide) (by decide) (by decide +kernel) (verified_append group0_0 (verified_append (show verifiedNodes 0xff00ffc0ccc0cc target 6 [nodeState1] from ⟨nodeBound1, True.intro⟩) (verified_append group0_1 (verified_append group0_2 (verified_append group0_3 (show verifiedNodes 0xff00ffc0ccc0cc target 6 [] from True.intro))))))

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
lemma result : LowU true 0xff00ffc0ccc0cc target 8 :=
  certifiedStarts (mask := 0xec00ec80c04040) (flip := true) (pts := points 0x130013400c808c) (states := [[0xc000c000, 0xc0ccc0cc, 0xff0000c0cc, 0xf000f000c000c, 0x33003300000000, 0x55005540444044]])
    (by decide +kernel) (by decide +kernel) ⟨nodeBound0, True.intro⟩

end Rowsff00ffc0ccc0cch8

lemma f_ff00ffc0ccc0cc_8 : LowU true 0xff00ffc0ccc0cc target 8 := Rowsff00ffc0ccc0cch8.result

end SixInput128114
