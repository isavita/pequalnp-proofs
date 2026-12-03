import RowSlice0088

namespace SixInput128114
open SynthesisBounds TableRestriction

namespace Rowsff00ffcccccccch9
def nodeState12 : Position := ([0xcc00cc00, 0xcccccccc, 0xff0000cccc, 0xf000f0c0c0c0c, 0x330033cc00cc00, 0x55005544444444], 14355446278179840, 3422604288, 14355442855575552, 1)

def group12_0States : List Position := (readCodes 25 0xa41d41941541f31e31d31c31f21e21621d21c21421f50b50e50a50d50950c50850f40b40740).map (stepNumber 0xff00ffcccccccc nodeState12)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group12_0 : verifiedNodes 0xff00ffcccccccc target 6 group12_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 1 [], .cut 1 [], .cut 1 [], .cut 18 [], .cut 18 [], .cut 18 [], .cut 18 [], .cut 3 [], .cut 20 [], .cut 18 [], .cut 18 [], .cut 1 [], .cut 1 [], .cut 1 [], .cut 1 [], .cut 1 [], .cut 1 [], .cut 1 [], .cut 1 [], .cut 1 [], .cut 1 [], .cut 1 [], .cut 1 [], .cut 1 [], .cut 20 []] (by decide +kernel)

def group12_1States : List Position := (readCodes 25 0xd53c53f43e43d43c43f52e52d52c52f42e42d42c42f32e32d32c32f51e51d51c51f41741e41).map (stepNumber 0xff00ffcccccccc nodeState12)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group12_1 : verifiedNodes 0xff00ffcccccccc target 6 group12_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 1 [], .cut 1 [], .cut 1 [], .cut 1 [], .cut 1 [], .cut 1 [], .cut 1 [], .cut 6 [], .cut 9 [], .cut 6 [], .cut 6 [], .cut 2 [], .cut 2 [], .cut 2 [], .cut 20 [], .cut 3 [], .cut 3 [], .cut 3 [], .cut 3 [], .cut 5 [1058], .cut 15 [1059], .cut 4 [1059], .cut 20 [], .cut 10 [], .cut 17 []] (by decide +kernel)

def group12_2States : List Position := (readCodes 6 0xf54e54d54c54f53e53).map (stepNumber 0xff00ffcccccccc nodeState12)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group12_2 : verifiedNodes 0xff00ffcccccccc target 6 group12_2States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 10 [], .cut 10 [], .cut 18 [], .cut 18 [], .cut 20 [], .cut 18 []] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound12 : excluded 0xff00ffcccccccc target 7 nodeState12 :=
  joinSelected (ps := (group12_0States ++ (group12_1States ++ (group12_2States ++ [])))) (codes := (readCodes 176 0x8643cf3cf0008231c71c70008233cf3cf0008641c71c70004d869c4980000871c708700008769c0870004d81c70c700008782308700028f92728f00028f82328f0000879270870001d81c71c700078f69c78f00078f1c71c70001d869c1d70001d88231d800078fc3378f00078f82378f0001d8c331d800078f0870870002dc4970970002dc08708700078f4974870000e41c71c70000a39260a30000a31c71c70000e49260e30000a30000a30000008238230000000009070001e80870870000a38660a30000a30870870001e88661e40004b378f78f0000a30000a30000a378f78f0004b30004a30000003cf3cf0000001c71c70000003cf3cf0000001c71c7000000000797)) (by decide) (by decide) (by decide +kernel) (verified_append group12_0 (verified_append group12_1 (verified_append group12_2 (show verifiedNodes 0xff00ffcccccccc target 6 [] from True.intro))))

def group0_2States : List Position := (readCodes 25 0xd32c32f51e51d51c51d41941541f31e31d31c31f21e21621d21c21421f50e50d50c50d40940).map (stepNumber 0xff00ffcccccccc nodeState0)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group0_2 : verifiedNodes 0xff00ffcccccccc target 7 group0_2States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 1 [], .cut 1 [], .cut 18 [], .cut 18 [], .cut 3 [], .cut 18 [], .cut 1 [], .cut 1 [], .cut 1 [], .cut 1 [], .cut 1 [], .cut 1 [], .cut 1 [], .cut 1 [], .cut 1 [], .cut 1 [], .cut 1 [], .cut 1 [], .cut 1 [], .cut 1 [], .cut 1 [], .cut 1 [], .cut 1 [], .cut 6 [], .cut 3 []] (by decide +kernel)

def group0_3States : List Position := (readCodes 17 0xc53f43e43d43c43f52e52d52c52f42e42a42d42942c42f32e32).map (stepNumber 0xff00ffcccccccc nodeState0)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group0_3 : verifiedNodes 0xff00ffcccccccc target 7 group0_3States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 6 [], .cut 6 [], .cut 1 [], .cut 1 [], .cut 1 [], .cut 1 [], .cut 1 [], .cut 1 [], .cut 7 [], .cut 3 [], .cut 7 [], .cut 3 [], .cut 1 [], .cut 1 [], .cut 1 [], .cut 1 [], .cut 10 []] (by decide +kernel)

def nodeState13 : Position := ([0xcc00cc00, 0xcccccccc, 0xff0000cccc, 0xf000f0c0c0c0c, 0x33003300000000, 0x55005544444444, 0x5f005f4c4c4c4c], 26740532089474124, 4222189277285388, 23925739237950532, 1)

def group13_0States : List Position := (readCodes 25 0x864464064754554b63763b53653762662562462761661561461b60760360660560860460060).map (stepNumber 0xff00ffcccccccc nodeState13)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group13_0 : verifiedNodes 0xff00ffcccccccc target 6 group13_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 3 [], .cut 17 [], .cut 19 [], .cut 18 [2082], .cut 17 [], .cut 18 [34], .cut 18 [34], .cut 17 [], .cut 1 [1025], .cut 1 [], .cut 1 [1025], .cut 1 [], .cut 6 [3], .cut 3 [], .cut 6 [2051], .cut 3 [], .cut 10 [1025], .cut 10 [1025], .cut 1 [3073], .cut 10 [1025], .cut 1 [1025], .cut 1 [1025], .cut 1 [], .cut 1 [], .cut 1 [1025]] (by decide +kernel)

def group13_1States : List Position := (readCodes 2 0x664564).map (stepNumber 0xff00ffcccccccc nodeState13)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group13_1 : verifiedNodes 0xff00ffcccccccc target 6 group13_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 1 [1025], .cut 1 []] (by decide +kernel)

def nodeState14 : Position := ([0xcc00cc00, 0xcccccccc, 0xff0000cccc, 0xf000f0c0c0c0c, 0x4c004c4c4c4c4c, 0x55005544444444], 21392425927593036, 14355442855575552, 26740532089474124, 3)

def group14_0States : List Position := (readCodes 7 0x741541b40740340540840).map (stepNumber 0xff00ffcccccccc nodeState14)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group14_0 : verifiedNodes 0xff00ffcccccccc target 5 group14_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 19 [], .cut 18 [2082], .cut 18 [34], .cut 18 [34], .cut 17 [], .cut 1 [], .cut 1 []] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound14 : excluded 0xff00ffcccccccc target 6 nodeState14 :=
  joinSelected (ps := (group14_0States ++ [])) (codes := (readCodes 60 0x86469c1c78239261c782369c69c8649268248668234d80879270870878230878669278661d88231d878fc3378f78f82378f1d8c331d81e60009070a38239070a30000a31e6823823000000000797823797797000797000823823)) (by decide) (by decide) (by decide +kernel) (verified_append group14_0 (show verifiedNodes 0xff00ffcccccccc target 5 [] from True.intro))

def group13_2States : List Position := (readCodes 4 0xb65765b64764).map (stepNumber 0xff00ffcccccccc nodeState13)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group13_2 : verifiedNodes 0xff00ffcccccccc target 6 group13_2States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 1 [1025], .cut 19 [], .cut 1 [2049], .cut 10 [1025]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound13 : excluded 0xff00ffcccccccc target 7 nodeState13 :=
  joinSelected (ps := (group13_0States ++ (group13_1States ++ ([nodeState14] ++ (group13_2States ++ []))))) (codes := (readCodes 72 0x1c700000000082300082382300082300000000086400082482369c69c82300082386469c69c0000004d800069c69c0870000871d80001d878f00078f78f00078f1d80001d81e80001e80a30000a30a30000a31e80001e8000000000797000797797000797000000000)) (by decide) (by decide) (by decide +kernel) (verified_append group13_0 (verified_append group13_1 (verified_append (show verifiedNodes 0xff00ffcccccccc target 6 [nodeState14] from ⟨nodeBound14, True.intro⟩) (verified_append group13_2 (show verifiedNodes 0xff00ffcccccccc target 6 [] from True.intro)))))

def group0_4States : List Position := (readCodes 6 0xf54e54d54c54f53e53).map (stepNumber 0xff00ffcccccccc nodeState0)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group0_4 : verifiedNodes 0xff00ffcccccccc target 7 group0_4States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 10 [], .cut 10 [], .cut 1 [], .cut 1 [], .cut 1 [], .cut 1 []] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound0 : excluded 0xff00ffcccccccc target 8 nodeState0 :=
  joinSelected (ps := (group0_0States ++ ([nodeState1] ++ (group0_1States ++ ([nodeState6] ++ ([nodeState12] ++ (group0_2States ++ (group0_3States ++ ([nodeState13] ++ (group0_4States ++ [])))))))))) (codes := (readCodes 204 0x8649268240008231c71c70008239268230008641c71c70004d869c4980000871c708700008769c0870004d81c70c70000878230870008669278660008668238230000879270870001d81c71c700078f69c78f00078f1c71c70001d869c1d700078f82378f000000c3383300000082382300078fc3378f00078f0870870002dc4970970002dc08708700078f4974870000e41c71c70000a39260a30000a31c71c70000e49260e30000000009070001e80870870000a38660a30000a30870870001e88661e40004b378f78f0000a30000a30000a378f78f0004b30004a30004dc3cf1cf0007971c71c70007973cf3c70004dc1c71c700000000000000079728f2870004dc0870870004dc28f08f00079708708700079778f78f0000001d81d800000078f7870007971d87870000000002a3)) (by decide) (by decide) (by decide +kernel) (verified_append group0_0 (verified_append (show verifiedNodes 0xff00ffcccccccc target 7 [nodeState1] from ⟨nodeBound1, True.intro⟩) (verified_append group0_1 (verified_append (show verifiedNodes 0xff00ffcccccccc target 7 [nodeState6] from ⟨nodeBound6, True.intro⟩) (verified_append (show verifiedNodes 0xff00ffcccccccc target 7 [nodeState12] from ⟨nodeBound12, True.intro⟩) (verified_append group0_2 (verified_append group0_3 (verified_append (show verifiedNodes 0xff00ffcccccccc target 7 [nodeState13] from ⟨nodeBound13, True.intro⟩) (verified_append group0_4 (show verifiedNodes 0xff00ffcccccccc target 7 [] from True.intro))))))))))

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
lemma result : LowU true 0xff00ffcccccccc target 9 :=
  certifiedStarts (mask := 0x130013440c8c8c) (flip := false) (pts := points 0xec00ec88c04040) (states := [[0xcc00cc00, 0xcccccccc, 0xff0000cccc, 0xf000f0c0c0c0c, 0x33003300000000, 0x55005544444444]])
    (by decide +kernel) (by decide +kernel) ⟨nodeBound0, True.intro⟩

end Rowsff00ffcccccccch9

lemma f_ff00ffcccccccc_9 : LowU true 0xff00ffcccccccc target 9 := Rowsff00ffcccccccch9.result

end SixInput128114
