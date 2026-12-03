import RowSlice0138

namespace SixInput128114
open SynthesisBounds TableRestriction

namespace Rowsffff00ffcccc00cch9
def group0_4States : List Position := (readCodes 1 0xd52).map (stepNumber 0xffff00ffcccc00cc nodeState0)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group0_4 : verifiedNodes 0xffff00ffcccc00cc target 7 group0_4States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 7 []] (by decide +kernel)

def nodeState11 : Position := ([0xcccc00cc, 0xff000000cc, 0xaa00aa00880088, 0xff00ff00cc00cc, 0xf0f000f0c0c000c, 0x3333003300000000, 0x5555005544440044], 47851476194164872, 71777214291247308, 6148821232461807684, 2)

def group11_0States : List Position := (readCodes 25 0x763962562b52a52952852b42a42942842b32732b21721321621521821421021720620520420).map (stepNumber 0xffff00ffcccc00cc nodeState11)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group11_0 : verifiedNodes 0xffff00ffcccc00cc target 6 group11_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 2 [], .cut 3 [], .cut 2 [], .cut 3 [], .cut 0 [], .cut 0 [], .cut 0 [2051], .cut 0 [2051], .cut 0 [], .cut 7 [], .cut 0 [2051], .cut 7 [], .cut 11 [], .cut 0 [3], .cut 13 [], .cut 9 [], .cut 9 [], .cut 13 [], .cut 5 [], .cut 5 [2050], .cut 5 [2050], .cut 5 [], .cut 7 [], .cut 0 [1027], .cut 7 []] (by decide +kernel)

def group11_1States : List Position := (readCodes 1 0xb63).map (stepNumber 0xffff00ffcccc00cc nodeState11)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group11_1 : verifiedNodes 0xffff00ffcccc00cc target 6 group11_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 7 []] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound11 : excluded 0xffff00ffcccc00cc target 7 nodeState11 :=
  joinSelected (ps := (group11_0States ++ (group11_1States ++ []))) (codes := (readCodes 93 0x864e3a86482369c69c823e3a82386469c69c4d869c4d80877a008708769c0874d87a04d808782308786692786686682382308792708700000049c0000001c70008648640008238230008648640008238230004d84d80000870870004d84d80000870870000004dc0000000001d80001d81d80001d80000000000a30000a30e40000e40e40000e40a30000a3)) (by decide) (by decide) (by decide +kernel) (verified_append group11_0 (verified_append group11_1 (show verifiedNodes 0xffff00ffcccc00cc target 6 [] from True.intro)))

def group0_5States : List Position := (readCodes 8 0xe53d53c53f43e43d43c43f52).map (stepNumber 0xffff00ffcccc00cc nodeState0)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group0_5 : verifiedNodes 0xffff00ffcccc00cc target 7 group0_5States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 7 [], .cut 5 [], .cut 5 [], .cut 5 [], .cut 5 [], .cut 8 [], .cut 9 [], .cut 10 []] (by decide +kernel)

def nodeState12 : Position := ([0xcccc00cc, 0xff000000cc, 0xff00ff00cc00cc, 0xf0f000f0c0c000c, 0x3333003300000000, 0x5050005040400040, 0x5555005544440044], 5787125865846407232, 1085086099846201356, 6148821232461807684, 3)

def group12_0States : List Position := (readCodes 25 0x654554454953553752652552452751a51651251951551151451750a50650250950550150450).map (stepNumber 0xffff00ffcccc00cc nodeState12)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group12_0 : verifiedNodes 0xffff00ffcccc00cc target 6 group12_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 2 [], .cut 3 [], .cut 3 [], .cut 8 [], .cut 2 [], .cut 2 [], .cut 11 [], .cut 3 [], .cut 0 [], .cut 7 [], .cut 0 [3074], .cut 11 [], .cut 0 [], .cut 0 [], .cut 0 [3074], .cut 0 [3074], .cut 13 [], .cut 7 [], .cut 13 [], .cut 7 [], .cut 0 [1026], .cut 9 [], .cut 5 [], .cut 5 [3073], .cut 5 []] (by decide +kernel)

def group12_1States : List Position := (readCodes 3 0xb65765754).map (stepNumber 0xffff00ffcccc00cc nodeState12)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group12_1 : verifiedNodes 0xffff00ffcccc00cc target 6 group12_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 5 [3073], .cut 8 [], .cut 0 [2]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound12 : excluded 0xffff00ffcccc00cc target 7 nodeState12 :=
  joinSelected (ps := (group12_0States ++ (group12_1States ++ []))) (codes := (readCodes 66 0x1c7864e3a82482369c69c823e3a82386469c69c8230008239270009279270009278230008230000000874dc0004dc7970007977970007974dc0004dc1d80001d80000000000000000001d80001d80a30000a30000000000000000000a30000a3)) (by decide) (by decide) (by decide +kernel) (verified_append group12_0 (verified_append group12_1 (show verifiedNodes 0xffff00ffcccc00cc target 6 [] from True.intro)))

def group0_6States : List Position := (readCodes 4 0xf54e54d54c54).map (stepNumber 0xffff00ffcccc00cc nodeState0)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group0_6 : verifiedNodes 0xffff00ffcccc00cc target 7 group0_6States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 5 [], .cut 5 [], .cut 5 [], .cut 5 []] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound0 : excluded 0xffff00ffcccc00cc target 8 nodeState0 :=
  joinSelected (ps := (group0_0States ++ ([nodeState1] ++ (group0_1States ++ ([nodeState4] ++ (group0_2States ++ ([nodeState7] ++ (group0_3States ++ ([nodeState9] ++ (group0_4States ++ ([nodeState11] ++ (group0_5States ++ ([nodeState12] ++ (group0_6States ++ [])))))))))))))) (codes := (readCodes 216 0x8649268240008231c71c70008239268230008641c71c70004d869c4980000871c708700008769c0870004d81c70c70000878230870008669278660008668238230000879270870004dc1c71c700079769c7970007971c71c70004dc69c798000797823797000c7ae3bc7a000c7a823823000797e3b7970007970870870004dcfbb4dc0004dc087087000797fbb6970001d81c71c700000069c69c0000001c71c70001d869c1d70001d88231d8000000c338330000008238230001d8c331d80001d80870870000004970970000000870870001d84974870000000007870000e41c71c70000a39260a30000a31c71c70000e4926fa00000000009070001e80870870000a38660a30000a30870870001e88661e40006bb7977970000a3fb7f970000a37977970006bbfb76b30004b31d81d80000a30000a30000a31d81d80004b30004a3)) (by decide) (by decide) (by decide +kernel) (verified_append group0_0 (verified_append (show verifiedNodes 0xffff00ffcccc00cc target 7 [nodeState1] from ⟨nodeBound1, True.intro⟩) (verified_append group0_1 (verified_append (show verifiedNodes 0xffff00ffcccc00cc target 7 [nodeState4] from ⟨nodeBound4, True.intro⟩) (verified_append group0_2 (verified_append (show verifiedNodes 0xffff00ffcccc00cc target 7 [nodeState7] from ⟨nodeBound7, True.intro⟩) (verified_append group0_3 (verified_append (show verifiedNodes 0xffff00ffcccc00cc target 7 [nodeState9] from ⟨nodeBound9, True.intro⟩) (verified_append group0_4 (verified_append (show verifiedNodes 0xffff00ffcccc00cc target 7 [nodeState11] from ⟨nodeBound11, True.intro⟩) (verified_append group0_5 (verified_append (show verifiedNodes 0xffff00ffcccc00cc target 7 [nodeState12] from ⟨nodeBound12, True.intro⟩) (verified_append group0_6 (show verifiedNodes 0xffff00ffcccc00cc target 7 [] from True.intro))))))))))))))

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
lemma result : LowU true 0xffff00ffcccc00cc target 9 :=
  certifiedStarts (mask := 0xaeec00ec88c00040) (flip := true) (pts := points 0x51130013440c008c) (states := [[0xcccc00cc, 0xff000000cc, 0xff00ff00cc00cc, 0xf0f000f0c0c000c, 0x3333003300000000, 0x5555005544440044]])
    (by decide +kernel) (by decide +kernel) ⟨nodeBound0, True.intro⟩

end Rowsffff00ffcccc00cch9

lemma f_ffff00ffcccc00cc_9 : LowU true 0xffff00ffcccc00cc target 9 := Rowsffff00ffcccc00cch9.result

end SixInput128114
