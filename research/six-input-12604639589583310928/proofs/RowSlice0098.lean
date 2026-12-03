import RowSlice0097

namespace SixInput128114
open SynthesisBounds TableRestriction

namespace Rows5f5f5f5f4c4c4c4ch9
def group0_2States : List Position := (readCodes 25 0xd32532c32f51e51d51c51f41e41d41c41f31731e31d31531c31f21e21a21d21921c21d50950).map (stepNumber 0x5f5f5f5f4c4c4c4c nodeState0)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group0_2 : verifiedNodes 0x5f5f5f5f4c4c4c4c target 7 group0_2States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 1 [], .cut 1 [], .cut 2 [], .cut 2 [], .cut 2 [], .cut 2 [], .cut 2 [], .cut 2 [], .cut 4 [], .cut 11 [], .cut 6 [], .cut 4 [], .cut 4 [], .cut 4 [], .cut 9 [], .cut 6 [], .cut 0 [], .cut 6 [], .cut 1 [], .cut 1 [], .cut 1 [], .cut 1 [], .cut 2 [], .cut 2 [], .cut 2 []] (by decide +kernel)

def group0_3States : List Position := (readCodes 24 0xf54e54a54d54954c54f53e53d53c53f43b43743f52e52d52c52f42e42d42c42f32732e32).map (stepNumber 0x5f5f5f5f4c4c4c4c nodeState0)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group0_3 : verifiedNodes 0x5f5f5f5f4c4c4c4c target 7 group0_3States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 2 [], .cut 2 [], .cut 2 [], .cut 2 [], .cut 2 [], .cut 2 [], .cut 2 [], .cut 1 [], .cut 1 [], .cut 1 [], .cut 1 [], .cut 5 [], .cut 5 [], .cut 5 [], .cut 1 [], .cut 1 [], .cut 1 [], .cut 1 [], .cut 1 [], .cut 1 [], .cut 1 [], .cut 1 [], .cut 1 [], .cut 1 []] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound0 : excluded 0x5f5f5f5f4c4c4c4c target 8 nodeState0 :=
  joinSelected (ps := (group0_0States ++ ([nodeState1] ++ (group0_1States ++ ([nodeState5] ++ ([nodeState12] ++ ([nodeState18] ++ ([nodeState24] ++ ([nodeState25] ++ (group0_2States ++ (group0_3States ++ []))))))))))) (codes := (readCodes 216 0x8782308700000092782700000082382300008792708700069c86469c000e3a823823000e3a86482400069c82369c0000000000c7000797823797000c7aa2b82b000c7a823823000797a2b7970007970870870004dc28f08f0004dc08708700079728f2870007970007970004dc69c4dc0004dc00049c00079769c79700078f82378f000a7ac33833000a7a82382300078fc3378f00078f0870870002dc4970970002dc08708700078f49748700078f00078f0002dc69c2dc0002dc00029c00078f69c78f00078fba7787000000797787000000ba7ba700078f79778f000000000907000b8f0870870000a3bab0a30000a3087087000b8fbabb8f000b8f69cb8f0000e4e3a0e30000e469c69c000b8fe3ab8f000b8f797b870000a3ba7b870000a3797797000b8fba7b8f0004b378f78f000b8fa7ab8f000b8f78f78f0004b3a7a4a3)) (by decide) (by decide) (by decide +kernel) (verified_append group0_0 (verified_append (show verifiedNodes 0x5f5f5f5f4c4c4c4c target 7 [nodeState1] from ⟨nodeBound1, True.intro⟩) (verified_append group0_1 (verified_append (show verifiedNodes 0x5f5f5f5f4c4c4c4c target 7 [nodeState5] from ⟨nodeBound5, True.intro⟩) (verified_append (show verifiedNodes 0x5f5f5f5f4c4c4c4c target 7 [nodeState12] from ⟨nodeBound12, True.intro⟩) (verified_append (show verifiedNodes 0x5f5f5f5f4c4c4c4c target 7 [nodeState18] from ⟨nodeBound18, True.intro⟩) (verified_append (show verifiedNodes 0x5f5f5f5f4c4c4c4c target 7 [nodeState24] from ⟨nodeBound24, True.intro⟩) (verified_append (show verifiedNodes 0x5f5f5f5f4c4c4c4c target 7 [nodeState25] from ⟨nodeBound25, True.intro⟩) (verified_append group0_2 (verified_append group0_3 (show verifiedNodes 0x5f5f5f5f4c4c4c4c target 7 [] from True.intro)))))))))))

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
lemma result : LowU true 0x5f5f5f5f4c4c4c4c target 9 :=
  certifiedStarts (mask := 0x51135313440c0c0c) (flip := false) (pts := points 0xe4c0c4c08404040) (states := [[0x4c4c4c4c, 0x5f5f00004c4c, 0x5f005f004c004c, 0xa0a0a0a08080808, 0xf0f0f0f0c0c0c0c, 0x1313131300000000]])
    (by decide +kernel) (by decide +kernel) ⟨nodeBound0, True.intro⟩

end Rows5f5f5f5f4c4c4c4ch9

lemma f_5f5f5f5f4c4c4c4c_9 : LowU true 0x5f5f5f5f4c4c4c4c target 9 := Rows5f5f5f5f4c4c4c4ch9.result

end SixInput128114
