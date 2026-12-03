import RowSlice0128

namespace SixInput128114
open SynthesisBounds TableRestriction

namespace Rowsffff5555cccc4444h9
def group0_4States : List Position := (readCodes 22 0xf54e54d54c54f53e53d53c53f43e43d43c43f52e52d52c52f42e42d42c42f32e32).map (stepNumber 0xffff5555cccc4444 nodeState0)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group0_4 : verifiedNodes 0xffff5555cccc4444 target 7 group0_4States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 15 [], .cut 17 [], .cut 8 [], .cut 8 [], .cut 8 [], .cut 8 [], .cut 16 [], .cut 18 [], .cut 18 [], .cut 19 [], .cut 8 [], .cut 8 [], .cut 8 [], .cut 8 [], .cut 13 [], .cut 10 [], .cut 10 [], .cut 10 [], .cut 8 [], .cut 8 [], .cut 8 [], .cut 8 []] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound0 : excluded 0xffff5555cccc4444 target 8 nodeState0 :=
  joinSelected (ps := (group0_0States ++ ([nodeState1] ++ (group0_1States ++ ([nodeState7] ++ ([nodeState9] ++ (group0_2States ++ ([nodeState19] ++ (group0_3States ++ ([nodeState22] ++ (group0_4States ++ []))))))))))) (codes := (readCodes 216 0xc74d36c3400082369c69c000823d36823000c7469c69c0004d869c4980000877a008700008769c0870004d87a04d7000087823087000c76927827000c768238230000879270870004dcd3649c00079769c797000797d367970004dc69c798000797823797000c7aa2b82b000c7a823823000797a2b7970007970870870004dc28f08f0004dc08708700079728f28700000000029c00078f82378f000000c3383300000082382300078fc3378f00078f08708700000049709700000008708700078f49748700078fba7787000000797787000000ba7ba700078f79778f0004f469c69c000b8fd36b8f000b8f69cb8f0004f4d36fa0000000000907000b8f0870870000a3bab0a30000a3087087000b8fbabb8f000b8f797b870000a3ba7b870000a3797797000b8fba7b8f0004b378f78f000b8f000b8f000b8f78f78f0004b30004a3)) (by decide) (by decide) (by decide +kernel) (verified_append group0_0 (verified_append (show verifiedNodes 0xffff5555cccc4444 target 7 [nodeState1] from ⟨nodeBound1, True.intro⟩) (verified_append group0_1 (verified_append (show verifiedNodes 0xffff5555cccc4444 target 7 [nodeState7] from ⟨nodeBound7, True.intro⟩) (verified_append (show verifiedNodes 0xffff5555cccc4444 target 7 [nodeState9] from ⟨nodeBound9, True.intro⟩) (verified_append group0_2 (verified_append (show verifiedNodes 0xffff5555cccc4444 target 7 [nodeState19] from ⟨nodeBound19, True.intro⟩) (verified_append group0_3 (verified_append (show verifiedNodes 0xffff5555cccc4444 target 7 [nodeState22] from ⟨nodeBound22, True.intro⟩) (verified_append group0_4 (show verifiedNodes 0xffff5555cccc4444 target 7 [] from True.intro)))))))))))

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
lemma result : LowU true 0xffff5555cccc4444 target 9 :=
  certifiedStarts (mask := 0xaeec044488c04040) (flip := true) (pts := points 0x51135111440c0404) (states := [[0xcccc4444, 0x555500004444, 0xff005500cc0044, 0xf0f05050c0c0404, 0x3333111100000000, 0x5555555544444444]])
    (by decide +kernel) (by decide +kernel) ⟨nodeBound0, True.intro⟩

end Rowsffff5555cccc4444h9

lemma f_ffff5555cccc4444_9 : LowU true 0xffff5555cccc4444 target 9 := Rowsffff5555cccc4444h9.result

end SixInput128114
