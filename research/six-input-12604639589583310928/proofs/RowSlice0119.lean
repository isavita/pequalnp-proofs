import RowSlice0118

namespace SixInput128114
open SynthesisBounds TableRestriction

namespace Rowsf0fffff0c0ccccch9
def group3_2States : List Position := (readCodes 23 0xf54e54d54c54f53e53d53c53f43e43d43c43f52e52a52d52952c52f42b42e42d42c42).map (stepNumber 0xf0fffff0c0ccccc nodeState3)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group3_2 : verifiedNodes 0xf0fffff0c0ccccc target 6 group3_2States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 2 [1060], .cut 2 [1060], .cut 2 [1060], .cut 2 [1060], .cut 2 [1060], .cut 2 [1060], .cut 2 [1060], .cut 2 [1060], .cut 8 [], .cut 2 [1060], .cut 2 [1060], .cut 7 [1059], .cut 7 [1059], .cut 7 [1059], .cut 7 [1059], .cut 7 [1059], .cut 7 [1059], .cut 7 [1059], .cut 7 [1059], .cut 14 [], .cut 12 [1060], .cut 11 [1027], .cut 10 [1060]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound3 : excluded 0xf0fffff0c0ccccc target 7 nodeState3 :=
  joinSelected (ps := (group3_0States ++ (group3_1States ++ ([nodeState4] ++ (group3_2States ++ []))))) (codes := (readCodes 168 0x8641c71c7000823bb08230008231c71c7000864bb08630004dc1c71c7000ba73cf3c7000ba71c71c70004dc3cf1cf000ba78238230004dca2b4dc0004dc8234dc000ba7a2ba230002dc1c71c700000069c29c0000001c71c70002dc69c2dc0000008238230002dcc332dc0002dc8232dc000000c33c230002dcba70dc0000004dc0dc000000ba7ba70002dc4dc2dc0008661c70c700008769c0870000871c708700086669c69c000bab927923000087823087000087927087000bab82382300028fba72870000874dc087000087ba708700028f4dc08f0000000004870001e61c71c70009079269070009071c71c70001e6926e1c000000000b8f)) (by decide) (by decide) (by decide +kernel) (verified_append group3_0 (verified_append group3_1 (verified_append (show verifiedNodes 0xf0fffff0c0ccccc target 6 [nodeState4] from ⟨nodeBound4, True.intro⟩) (verified_append group3_2 (show verifiedNodes 0xf0fffff0c0ccccc target 6 [] from True.intro)))))

def group0_2States : List Position := (readCodes 17 0xf41e41d41c41f31e31d31c31f21b21721f50e50d50c50d40940).map (stepNumber 0xf0fffff0c0ccccc nodeState0)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group0_2 : verifiedNodes 0xf0fffff0c0ccccc target 7 group0_2States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 5 [], .cut 5 [], .cut 9 [], .cut 11 [], .cut 12 [], .cut 10 [], .cut 3 [], .cut 2 [], .cut 2 [], .cut 7 [], .cut 7 [], .cut 7 [], .cut 7 [], .cut 5 [], .cut 5 [], .cut 5 [], .cut 5 []] (by decide +kernel)

def nodeState7 : Position := ([0xc0ccccc, 0x505000004040, 0xf0f00000c0c0, 0xffff0000cccc, 0xf00ff000c00cc, 0x303333300000000, 0x505555504044444], 88304527622208, 264913582866624, 361789168701162564, 0)

def group7_0States : List Position := (readCodes 7 0x331b21721710610510410).map (stepNumber 0xf0fffff0c0ccccc nodeState7)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group7_0 : verifiedNodes 0xf0fffff0c0ccccc target 6 group7_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 0 [], .cut 10 [], .cut 0 [], .cut 10 [], .cut 2 [3074], .cut 2 [], .cut 3 [2049]] (by decide +kernel)

def nodeState8 : Position := ([0xc0ccccc, 0x505000004040, 0xafaf00008c8c, 0xf0f00000c0c0, 0xf00ff000c00cc, 0x303333300000000, 0x505555504044444], 193166154173580, 88304527622208, 281470681795788, 3)

def group8_0States : List Position := (readCodes 4 0x162142361121).map (stepNumber 0xf0fffff0c0ccccc nodeState8)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group8_0 : verifiedNodes 0xf0fffff0c0ccccc target 5 group8_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 2 [], .cut 2 [3074], .cut 15 [], .cut 2 [3074]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound8 : excluded 0xf0fffff0c0ccccc target 6 nodeState8 :=
  joinSelected (ps := (group8_0States ++ [])) (codes := (readCodes 52 0x82469c82369c49c49cba74dc4dc82b8234dc86669c826927823866823a664dc8664dc29c29c0002dc2dc9278232dc0dc0dc0002dc3dc8662dc000927823927823ba74dcba74dc000b8f0a32dcb8f)) (by decide) (by decide) (by decide +kernel) (verified_append group8_0 (show verifiedNodes 0xf0fffff0c0ccccc target 5 [] from True.intro))

def group7_1States : List Position := (readCodes 24 0x764564763a63963563163a43943762a62962562b61761b51a51951851b41a41941841b31).map (stepNumber 0xf0fffff0c0ccccc nodeState7)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group7_1 : verifiedNodes 0xf0fffff0c0ccccc target 6 group7_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 2 [3074], .cut 7 [], .cut 7 [3074], .cut 7 [3074], .cut 7 [], .cut 16 [], .cut 5 [1], .cut 16 [3074], .cut 16 [], .cut 2 [3074], .cut 2 [], .cut 2 [3074], .cut 2 [3074], .cut 2 [3074], .cut 2 [3074], .cut 2 [3074], .cut 7 [3074], .cut 2 [3074], .cut 2 [3074], .cut 2 [3074], .cut 11 [], .cut 2 [3074], .cut 7 [3074], .cut 7 [3074]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound7 : excluded 0xf0fffff0c0ccccc target 7 nodeState7 :=
  joinSelected (ps := (group7_0States ++ ([nodeState8] ++ (group7_1States ++ [])))) (codes := (readCodes 126 0x864e3a82482369c69c823e3a82386469c69c4dc00049cba769c49cba7000ba74dc69c4dc4dc8234dcc7aa2b82bc7a8238234dca2b4dc2dc00029c00069c29c0000000002dc69c2dc2dc8232dca7ac33833a7a8238232dcc332dc2dcba70dc0004dc0dc000ba7ba72dc4dc2dc86600086600069c69c0000008260000001c7000927927000823823000927927000823823000ba7ba70004dc4dc000ba7ba70004dc4dc0000000000000000870a30000a3b8f000b8fb8f000b8f0a30000a3)) (by decide) (by decide) (by decide +kernel) (verified_append group7_0 (verified_append (show verifiedNodes 0xf0fffff0c0ccccc target 6 [nodeState8] from ⟨nodeBound8, True.intro⟩) (verified_append group7_1 (show verifiedNodes 0xf0fffff0c0ccccc target 6 [] from True.intro))))

def group0_3States : List Position := (readCodes 25 0xd53c53f43e43d43c43f52e52a52d52952c52f42e42d42c42f32e32a32d32932c32f51e51d51).map (stepNumber 0xf0fffff0c0ccccc nodeState0)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group0_3 : verifiedNodes 0xf0fffff0c0ccccc target 7 group0_3States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 2 [], .cut 2 [], .cut 2 [], .cut 2 [], .cut 2 [], .cut 2 [], .cut 7 [], .cut 2 [], .cut 2 [], .cut 2 [], .cut 2 [], .cut 2 [], .cut 2 [], .cut 2 [], .cut 2 [], .cut 2 [], .cut 8 [], .cut 2 [], .cut 2 [], .cut 7 [], .cut 7 [], .cut 7 [], .cut 7 [], .cut 7 [], .cut 7 []] (by decide +kernel)

def group0_4States : List Position := (readCodes 6 0xf54e54d54c54f53e53).map (stepNumber 0xf0fffff0c0ccccc nodeState0)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group0_4 : verifiedNodes 0xf0fffff0c0ccccc target 7 group0_4States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 7 [], .cut 7 [], .cut 16 [], .cut 5 [], .cut 16 [], .cut 16 []] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound0 : excluded 0xf0fffff0c0ccccc target 8 nodeState0 :=
  joinSelected (ps := (group0_0States ++ ([nodeState1] ++ (group0_1States ++ ([nodeState3] ++ (group0_2States ++ ([nodeState7] ++ (group0_3States ++ (group0_4States ++ []))))))))) (codes := (readCodes 216 0x8649268240008231c71c70008239268230008641c71c70004dc1c71c7000ba73cf3c7000ba71c71c70004dc3cf1cf0004dc8234dc000c7aa2b82b000c7a8238230004dca2b4dc0002dc1c71c700000069c29c0000001c71c70002dc69c2dc0002dc8232dc000a7ac33833000a7a8238230002dcc332dc0002dcba70dc0000004dc0dc000000ba7ba70002dc4dc2dc0008661c70c700008769c0870000871c708700086669c69c00008792708700086682382300086692786600008782308700028fba72870000874dc087000087ba708700028f4dc08f0000000004870000e41c71c7000b8f926b8f000b8f1c71c70000e49260e3000000000907000b8f4dcb870000a3ba7b870000a34dc4dc000b8fba7b8f0004b32dc2dc000b8fa7ab8f000b8f2dcb8f0004b3a7a4a30000a3087087000b8f866b8f000b8f0870870000a38660a3)) (by decide) (by decide) (by decide +kernel) (verified_append group0_0 (verified_append (show verifiedNodes 0xf0fffff0c0ccccc target 7 [nodeState1] from ⟨nodeBound1, True.intro⟩) (verified_append group0_1 (verified_append (show verifiedNodes 0xf0fffff0c0ccccc target 7 [nodeState3] from ⟨nodeBound3, True.intro⟩) (verified_append group0_2 (verified_append (show verifiedNodes 0xf0fffff0c0ccccc target 7 [nodeState7] from ⟨nodeBound7, True.intro⟩) (verified_append group0_3 (verified_append group0_4 (show verifiedNodes 0xf0fffff0c0ccccc target 7 [] from True.intro)))))))))

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
lemma result : LowU true 0xf0fffff0c0ccccc target 9 :=
  certifiedStarts (mask := 0x1035313040c8c8c) (flip := false) (pts := points 0xe0cacec08004040) (states := [[0xc0ccccc, 0xf0f00000c0c0, 0xffff0000cccc, 0xf00ff000c00cc, 0x303333300000000, 0x505555504044444]])
    (by decide +kernel) (by decide +kernel) ⟨nodeBound0, True.intro⟩

end Rowsf0fffff0c0ccccch9

lemma f_f0fffff0c0ccccc_9 : LowU true 0xf0fffff0c0ccccc target 9 := Rowsf0fffff0c0ccccch9.result

end SixInput128114
