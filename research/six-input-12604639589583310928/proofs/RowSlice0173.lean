import RowSlice0172

namespace SixInput128114
open SynthesisBounds TableRestriction

namespace Rowsffffffff0000cccch9
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group15_0 : verifiedNodes 0xffffffff0000cccc target 5 group15_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 7 [], .cut 1 [], .cut 4 [], .cut 22 [], .cut 11 [3074], .cut 21 [2112]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound15 : excluded 0xffffffff0000cccc target 6 nodeState15 :=
  joinSelected (ps := (group15_0States ++ [])) (codes := (readCodes 25 0x1c71c7926000823926927926bae000866087087000ba7ba7000000a7aa7a0000a3b8fb8f0a3)) (by decide) (by decide) (by decide +kernel) (verified_append group15_0 (show verifiedNodes 0xffffffff0000cccc target 5 [] from True.intro))

def group13_2States : List Position := (readCodes 6 0xb65765664464754654).map (stepNumber 0xffffffff0000cccc nodeState13)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group13_2 : verifiedNodes 0xffffffff0000cccc target 6 group13_2States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 21 [], .cut 21 [2112], .cut 21 [2112], .cut 21 [2112], .cut 1 [3074], .cut 5 [2]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound13 : excluded 0xffffffff0000cccc target 7 nodeState13 :=
  joinSelected (ps := (group13_0States ++ ([nodeState14] ++ (group13_1States ++ ([nodeState15] ++ (group13_2States ++ [])))))) (codes := (readCodes 66 0x1c7864e3a824823000823823e3a823864000863823000823927000927927000927823000823000000087c7a000c7aba7000ba7ba7000ba7c7a000c7aa7a000a7a000000000000000000a7a000a7a0a30000a3b8f000b8fb8f000b8f0a30000a3)) (by decide) (by decide) (by decide +kernel) (verified_append group13_0 (verified_append (show verifiedNodes 0xffffffff0000cccc target 6 [nodeState14] from ⟨nodeBound14, True.intro⟩) (verified_append group13_1 (verified_append (show verifiedNodes 0xffffffff0000cccc target 6 [nodeState15] from ⟨nodeBound15, True.intro⟩) (verified_append group13_2 (show verifiedNodes 0xffffffff0000cccc target 6 [] from True.intro))))))

def group0_5States : List Position := (readCodes 4 0xf54e54d54c54).map (stepNumber 0xffffffff0000cccc nodeState0)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group0_5 : verifiedNodes 0xffffffff0000cccc target 7 group0_5States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 21 [], .cut 15 [], .cut 21 [], .cut 21 []] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound0 : excluded 0xffffffff0000cccc target 8 nodeState0 :=
  joinSelected (ps := (group0_0States ++ ([nodeState1] ++ (group0_1States ++ ([nodeState4] ++ ([nodeState5] ++ ([nodeState9] ++ (group0_2States ++ ([nodeState11] ++ (group0_3States ++ (group0_4States ++ ([nodeState13] ++ (group0_5States ++ []))))))))))))) (codes := (readCodes 216 0x8649268240008231c71c70008239268230008641c71c7000866e3a8260000871c7087000087e3a0870008661c70c7000087823087000866927866000866823823000087927087000c7a1c71c7000ba73cf3c7000ba71c71c7000c7a3cf1cf000ba7823823000c7aa2b82b000c7a823823000ba7a2ba23000ba7087087000c7a28f08f000c7a087087000ba728f287000a7a1c71c7000000d369360000001c71c7000a7ad36d26000000823823000a7ac33833000a7a823823000000c33c23000000087087000a7ac76fab000a7a087087000000c76c66000a7aba7ba7000000fb7fa7000000ba7ba7000a7afb7bb70000e41c71c7000b8f926b8f000b8f1c71c70000e49260e3000000000907000b8f0870870000a38660a30000a3087087000b8f866b8f000b8f000b870000a3ba7b870000a30000a3000b8fba7b8f000000000f8f)) (by decide) (by decide) (by decide +kernel) (verified_append group0_0 (verified_append (show verifiedNodes 0xffffffff0000cccc target 7 [nodeState1] from ⟨nodeBound1, True.intro⟩) (verified_append group0_1 (verified_append (show verifiedNodes 0xffffffff0000cccc target 7 [nodeState4] from ⟨nodeBound4, True.intro⟩) (verified_append (show verifiedNodes 0xffffffff0000cccc target 7 [nodeState5] from ⟨nodeBound5, True.intro⟩) (verified_append (show verifiedNodes 0xffffffff0000cccc target 7 [nodeState9] from ⟨nodeBound9, True.intro⟩) (verified_append group0_2 (verified_append (show verifiedNodes 0xffffffff0000cccc target 7 [nodeState11] from ⟨nodeBound11, True.intro⟩) (verified_append group0_3 (verified_append group0_4 (verified_append (show verifiedNodes 0xffffffff0000cccc target 7 [nodeState13] from ⟨nodeBound13, True.intro⟩) (verified_append group0_5 (show verifiedNodes 0xffffffff0000cccc target 7 [] from True.intro)))))))))))))

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
lemma result : LowU true 0xffffffff0000cccc target 9 :=
  certifiedStarts (mask := 0xaeecacec00004040) (flip := true) (pts := points 0x5113531300008c8c) (states := [[0xcccc, 0xffff0000cccc, 0xff00ff000000cc, 0xf0f0f0f00000c0c, 0x3333333300000000, 0x5555555500004444]])
    (by decide +kernel) (by decide +kernel) ⟨nodeBound0, True.intro⟩

end Rowsffffffff0000cccch9

lemma f_ffffffff0000cccc_9 : LowU true 0xffffffff0000cccc target 9 := Rowsffffffff0000cccch9.result

end SixInput128114
