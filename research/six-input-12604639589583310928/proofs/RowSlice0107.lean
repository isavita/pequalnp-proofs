import RowSlice0106

namespace SixInput128114
open SynthesisBounds TableRestriction

namespace Rowsaaaaffff8888cccch9
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group11_0 : verifiedNodes 0xaaaaffff8888cccc target 6 group11_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 0 [], .cut 1 [3108], .cut 0 [], .cut 1 [1060], .cut 2 [3074], .cut 2 []] (by decide +kernel)

def nodeState12 : Position := ([0x8888cccc, 0x555500004444, 0xafaf00008c8c, 0xaa00ff008800cc, 0xa0a0f0f08080c0c, 0x2222333300000000], 193166154173580, 88304527622208, 281470681795788, 3)

def group12_0States : List Position := (readCodes 10 0x732532741a41941541721a21921521).map (stepNumber 0xaaaaffff8888cccc nodeState12)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group12_0 : verifiedNodes 0xaaaaffff8888cccc target 5 group12_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 2 [], .cut 2 [3074], .cut 2 [3074], .cut 2 [], .cut 2 [3074], .cut 2 [3074], .cut 2 [3074], .cut 2 [3074], .cut 12 [3168], .cut 3 [3074]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound12 : excluded 0xaaaaffff8888cccc target 6 nodeState12 :=
  joinSelected (ps := (group12_0States ++ [])) (codes := (readCodes 132 0x4d88234d88669278668668238234d89274d84dc8234dcc7aa2b82bc7a8238234dca2b4dcba74d84d84dca6e4dc4dc4d84d8ba7a6ea661d88231d8a7a927927a7a8238231d89271d81d88660872dc4d80872dc8662dc1d84d81d82dc0000dc1d84dc1d81d80001d82dc4dc3d8bc0823823936864824936823823bc08648639360008260004d84d80000004c79364d84c7b3eba7ba79364dc4dc936ba7ba7b3e4dc4dc93600029c0001d81d80000001c79361d81c7b8f1d8b8f0a3a7a0a30a31d81d8b8fa7ab8f)) (by decide) (by decide) (by decide +kernel) (verified_append group12_0 (show verifiedNodes 0xaaaaffff8888cccc target 5 [] from True.intro))

def group11_1States : List Position := (readCodes 18 0xb62a62962862b52752b61a61961861951551b41a41941841b31731).map (stepNumber 0xaaaaffff8888cccc nodeState11)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group11_1 : verifiedNodes 0xaaaaffff8888cccc target 6 group11_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 14 [], .cut 2 [3074], .cut 3 [], .cut 3 [3074], .cut 3 [3074], .cut 3 [], .cut 2 [3074], .cut 2 [], .cut 13 [], .cut 8 [2080], .cut 13 [3074], .cut 13 [], .cut 2 [3074], .cut 2 [3074], .cut 13 [3074], .cut 8 [2080], .cut 13 [3074], .cut 13 [3074]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound11 : excluded 0xaaaaffff8888cccc target 7 nodeState11 :=
  joinSelected (ps := (group11_0States ++ ([nodeState12] ++ (group11_1States ++ [])))) (codes := (readCodes 132 0x4d88234d88669278668668238234d89274d84dc8234dcc7aa2b82bc7a8238234dca2b4dcba74d84d84dca6e4dc4dc4d84d8ba7a6ea661d88231d8a7ac74874a7a8238231d8c741d81d88660d82dc4d80d82dc8662dc1d84d81d82dcba70dc1d84dc1d81d8ba71d82dc4dc3d8000823823000864824000823823000864863000000826000927927000823823000927927000823823000000087000ba7ba70004dc4dc000ba7ba70004dc4dc0000000000000001c70a30000a3b8f000b8fb8f000b8f0a30000a3)) (by decide) (by decide) (by decide +kernel) (verified_append group11_0 (verified_append (show verifiedNodes 0xaaaaffff8888cccc target 6 [nodeState12] from ⟨nodeBound12, True.intro⟩) (verified_append group11_1 (show verifiedNodes 0xaaaaffff8888cccc target 6 [] from True.intro))))

def group0_3States : List Position := (readCodes 25 0xf53e53d53c53f43e43d43c43f52e52d52c52f42e42d42c42f32e32d32c32f51e51d51c51f41).map (stepNumber 0xaaaaffff8888cccc nodeState0)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group0_3 : verifiedNodes 0xaaaaffff8888cccc target 7 group0_3States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 2 [], .cut 13 [], .cut 8 [], .cut 13 [], .cut 13 [], .cut 2 [], .cut 2 [], .cut 2 [], .cut 2 [], .cut 2 [], .cut 2 [], .cut 2 [], .cut 2 [], .cut 2 [], .cut 2 [], .cut 2 [], .cut 2 [], .cut 3 [], .cut 3 [], .cut 3 [], .cut 3 [], .cut 3 [], .cut 3 [], .cut 3 [], .cut 3 []] (by decide +kernel)

def group0_4States : List Position := (readCodes 4 0xf54e54d54c54).map (stepNumber 0xaaaaffff8888cccc nodeState0)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group0_4 : verifiedNodes 0xaaaaffff8888cccc target 7 group0_4States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 8 [], .cut 8 [], .cut 8 [], .cut 8 []] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound0 : excluded 0xaaaaffff8888cccc target 8 nodeState0 :=
  joinSelected (ps := (group0_0States ++ ([nodeState1] ++ (group0_1States ++ ([nodeState5] ++ (group0_2States ++ ([nodeState9] ++ ([nodeState11] ++ (group0_3States ++ (group0_4States ++ [])))))))))) (codes := (readCodes 216 0x878230870008669278660008668238230000879270870004dc8234dc000c7aa2b82b000c7a8238230004dca2b4dc000ba70870870004dc28f08f0004dc087087000ba728f2870001d88231d8000a7ac74874000a7a8238230001d8c741d80001d80870870002dc4d80d80002dc0870870001d84d81d80002dcba70dc0001d84dc1d80001d8ba71d80002dc4dc3d80001c78231c70009268648240009268238230001c78641c70001c70870870000004d84d80000000870870001c74d80c70003cfba73c70001c74dc1c70001c7ba71c70003cf4dc1cf00000000029c000000000907000b8f0870870000a38660a30000a3087087000b8f866b8f000b8f4dcb870000a3ba7b870000a34dc4dc000b8fba7b8f0004f41d81d8000b8fa7ab8f000b8f1d8b8f0004f4a7a4e40000e41c71c7000b8f926b8f000b8f1c71c70000e49260e3)) (by decide) (by decide) (by decide +kernel) (verified_append group0_0 (verified_append (show verifiedNodes 0xaaaaffff8888cccc target 7 [nodeState1] from ⟨nodeBound1, True.intro⟩) (verified_append group0_1 (verified_append (show verifiedNodes 0xaaaaffff8888cccc target 7 [nodeState5] from ⟨nodeBound5, True.intro⟩) (verified_append group0_2 (verified_append (show verifiedNodes 0xaaaaffff8888cccc target 7 [nodeState9] from ⟨nodeBound9, True.intro⟩) (verified_append (show verifiedNodes 0xaaaaffff8888cccc target 7 [nodeState11] from ⟨nodeBound11, True.intro⟩) (verified_append group0_3 (verified_append group0_4 (show verifiedNodes 0xaaaaffff8888cccc target 7 [] from True.intro))))))))))

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
lemma result : LowU true 0xaaaaffff8888cccc target 9 :=
  certifiedStarts (mask := 0xaaa8acec88804040) (flip := true) (pts := points 0x2531300088c8c) (states := [[0x8888cccc, 0x555500004444, 0xffff0000cccc, 0xaa00ff008800cc, 0xa0a0f0f08080c0c, 0x2222333300000000]])
    (by decide +kernel) (by decide +kernel) ⟨nodeBound0, True.intro⟩

end Rowsaaaaffff8888cccch9

lemma f_aaaaffff8888cccc_9 : LowU true 0xaaaaffff8888cccc target 9 := Rowsaaaaffff8888cccch9.result

end SixInput128114
