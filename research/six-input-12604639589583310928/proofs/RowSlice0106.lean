import RowSlice0105

namespace SixInput128114
open SynthesisBounds TableRestriction

namespace Rowsaaaaffff8888cccch9
def group6_0States : List Position := (readCodes 4 0xa21921b10810).map (stepNumber 0xaaaaffff8888cccc nodeState6)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group6_0 : verifiedNodes 0xaaaaffff8888cccc target 5 group6_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 2 [1060], .cut 2 [1060], .cut 1 [], .cut 1 [3075]] (by decide +kernel)

def nodeState7 : Position := ([0x8888cccc, 0x33330000cccc, 0x555500004444, 0xaa33ff0088cccc, 0xa0a0f0f08080c0c, 0x222233338888cccc], 47907916359453900, 56294136401100, 47851841266385100, 1)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound7 : excluded 0xaaaaffff8888cccc target 5 nodeState7 :=
  joinSelected (ps := []) (codes := (readCodes 34 0xc64087087babc644dc4dcba70874dc087ba7bb01c71c7c630874d80870c7ba71c71c74dc8230870d80871d80dc4dc907907c5c)) (by decide) (by decide) (by decide +kernel) (show verifiedNodes 0xaaaaffff8888cccc target 4 [] from True.intro)

def group6_1States : List Position := (readCodes 7 0x654454653453b51751731).map (stepNumber 0xaaaaffff8888cccc nodeState6)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group6_1 : verifiedNodes 0xaaaaffff8888cccc target 5 group6_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 3 [1059], .cut 2 [1060], .cut 2 [1060], .cut 3 [1059], .cut 3 [1059], .cut 5 [67], .cut 4 [1060]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound6 : excluded 0xaaaaffff8888cccc target 6 nodeState6 :=
  joinSelected (ps := (group6_0States ++ ([nodeState7] ++ (group6_1States ++ [])))) (codes := (readCodes 87 0xbabc64c64087000087087c64087bab000babba7c64c644dc0004dc4dcc644dcba7000ba7ba70870874dc28f08f4dc087087ba728f2870000008231d80870872dc4d80d82dc0870871d84d81d82dc0000dc1d84dc1d81d80001d82dc4dc3d81d81c71c7000bb029c0001c71c71d8bb01d80001d81d8907a7a9079071d8907000a7aa5c)) (by decide) (by decide) (by decide +kernel) (verified_append group6_0 (verified_append (show verifiedNodes 0xaaaaffff8888cccc target 5 [nodeState7] from ⟨nodeBound7, True.intro⟩) (verified_append group6_1 (show verifiedNodes 0xaaaaffff8888cccc target 5 [] from True.intro))))

def group5_2States : List Position := (readCodes 16 0xe54d54c54f53e53d53c53f43e43d43c43f52b52e52d52c52).map (stepNumber 0xaaaaffff8888cccc nodeState5)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group5_2 : verifiedNodes 0xaaaaffff8888cccc target 6 group5_2States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 2 [1060], .cut 2 [1060], .cut 2 [1060], .cut 2 [1060], .cut 2 [1060], .cut 3 [1059], .cut 3 [1059], .cut 3 [1059], .cut 3 [1059], .cut 3 [1059], .cut 3 [1059], .cut 3 [1059], .cut 3 [1059], .cut 5 [], .cut 9 [], .cut 4 [1060]] (by decide +kernel)

def nodeState8 : Position := ([0x8888cccc, 0x555500004444, 0xffff0000cccc, 0xaa00ff008800cc, 0xa0a0f0f08080c0c, 0x202030308080c0c0, 0x222233338888cccc], 2314903193340920000, 723407247380057100, 2459584642924727500, 3)

def group8_0States : List Position := (readCodes 4 0x253153350050).map (stepNumber 0xaaaaffff8888cccc nodeState8)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group8_0 : verifiedNodes 0xaaaaffff8888cccc target 5 group8_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 2 [2116, 1093], .cut 2 [3106, 1093], .cut 11 [1059], .cut 3 [1059]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound8 : excluded 0xaaaaffff8888cccc target 6 nodeState8 :=
  joinSelected (ps := (group8_0States ++ [])) (codes := (readCodes 18 0x9270874dc0000004dc2dc1d81d82dcbb01c71c7bb0000907907000)) (by decide) (by decide) (by decide +kernel) (verified_append group8_0 (show verifiedNodes 0xaaaaffff8888cccc target 5 [] from True.intro))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound5 : excluded 0xaaaaffff8888cccc target 7 nodeState5 :=
  joinSelected (ps := (group5_0States ++ (group5_1States ++ ([nodeState6] ++ (group5_2States ++ ([nodeState8] ++ [])))))) (codes := (readCodes 152 0xbab823823000087927087000087823087000bab927923000ba78238230004dca2b4dc0004dc8234dc000ba7a2ba23000ba70870870004dc28f08f0004dc087087000ba728f2870000008238230001d8c741d80001d88231d8000000c74c640001d80870870002dc4d80d80002dc0870870001d84d81d80002dcba70dc0001d84dc1d80001d8ba71d80002dc4dc3d8000bb08238230001c78641c70001c78231c7000bb08648630001c70870870000004d84d80000000870870001c74d80c70003cfba73c70001c74dc1c70001c7ba71c70003cf4dc1cf00000000029c000000000b8f)) (by decide) (by decide) (by decide +kernel) (verified_append group5_0 (verified_append group5_1 (verified_append (show verifiedNodes 0xaaaaffff8888cccc target 6 [nodeState6] from ⟨nodeBound6, True.intro⟩) (verified_append group5_2 (verified_append (show verifiedNodes 0xaaaaffff8888cccc target 6 [nodeState8] from ⟨nodeBound8, True.intro⟩) (show verifiedNodes 0xaaaaffff8888cccc target 6 [] from True.intro))))))

def group0_2States : List Position := (readCodes 12 0xd41941c41f31e31d31c31f21b21721d50950).map (stepNumber 0xaaaaffff8888cccc nodeState0)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group0_2 : verifiedNodes 0xaaaaffff8888cccc target 7 group0_2States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 8 [], .cut 8 [], .cut 6 [], .cut 2 [], .cut 2 [], .cut 3 [], .cut 3 [], .cut 3 [], .cut 3 [], .cut 2 [], .cut 2 [], .cut 2 []] (by decide +kernel)

def nodeState9 : Position := ([0x8888cccc, 0x505000004040, 0xffff0000cccc, 0xaa00ff008800cc, 0xa0a0f0f08080c0c, 0x2222333300000000], 88304527622208, 93823560598596, 723407247380057100, 2)

def group9_0States : List Position := (readCodes 4 0xf10e10d10c10).map (stepNumber 0xaaaaffff8888cccc nodeState9)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group9_0 : verifiedNodes 0xaaaaffff8888cccc target 6 group9_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 0 [], .cut 0 [], .cut 0 [], .cut 0 []] (by decide +kernel)

def nodeState10 : Position := ([0x8888cccc, 0x505000004040, 0xafaf00008c8c, 0xaa00ff008800cc, 0xa0a0f0f08080c0c, 0x2222333300000000], 193166154173580, 88304527622208, 281470681795788, 3)

def group10_0States : List Position := (readCodes 6 0x732532941541921521).map (stepNumber 0xaaaaffff8888cccc nodeState10)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group10_0 : verifiedNodes 0xaaaaffff8888cccc target 5 group10_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 2 [3074], .cut 2 [3074], .cut 2 [3074], .cut 2 [3074], .cut 12 [3168], .cut 3 [3074]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound10 : excluded 0xaaaaffff8888cccc target 6 nodeState10 :=
  joinSelected (ps := (group10_0States ++ [])) (codes := (readCodes 114 0x4d88234d88269278268268238234d89274d84dc8234dcc7aa2b82bc7a8238234dca2b4dcba74d84d84dca2e4dc4dc4d84d8ba7a2ea261d88231d8a3a927927a3a8238231d89271d81d882609829c4d809829c82629c1d84d81d829c00009c1d84dc1d81d80001d829c4dc3d8bc0927927936823823936927927bc08238230000004c7b3eba7ba79364dc4dc936ba7ba7b3e4dc4dc0000001c7b8f1d8b8f0a3a3a0a30a31d81d8b8fa3ab8f)) (by decide) (by decide) (by decide +kernel) (verified_append group10_0 (show verifiedNodes 0xaaaaffff8888cccc target 5 [] from True.intro))

def group9_1States : List Position := (readCodes 25 0xf52e52d52c52f42e42d42c42f32e32d32c32f51e51d51c51d41941541f31e31d31c31f21b21).map (stepNumber 0xaaaaffff8888cccc nodeState9)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group9_1 : verifiedNodes 0xaaaaffff8888cccc target 6 group9_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 2 [3074], .cut 2 [3074], .cut 3 [3074], .cut 3 [3074], .cut 3 [3074], .cut 3 [3074], .cut 2 [3074], .cut 2 [], .cut 2 [3074], .cut 13 [3074], .cut 8 [2080], .cut 13 [3074], .cut 13 [3074], .cut 2 [3074], .cut 2 [3074], .cut 2 [3074], .cut 2 [3074], .cut 2 [3074], .cut 2 [3074], .cut 2 [3074], .cut 2 [3074], .cut 2 [3074], .cut 2 [3074], .cut 2 [3074], .cut 2 [3074]] (by decide +kernel)

def group9_2States : List Position := (readCodes 12 0xf54e54d54c54f53e53d53c53f43e43d43c43).map (stepNumber 0xaaaaffff8888cccc nodeState9)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group9_2 : verifiedNodes 0xaaaaffff8888cccc target 6 group9_2States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 3 [3074], .cut 3 [3074], .cut 3 [3074], .cut 3 [3074], .cut 3 [3074], .cut 3 [3074], .cut 3 [3074], .cut 3 [3074], .cut 8 [2080], .cut 8 [2080], .cut 8 [2080], .cut 8 [2080]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound9 : excluded 0xaaaaffff8888cccc target 7 nodeState9 :=
  joinSelected (ps := (group9_0States ++ ([nodeState10] ++ (group9_1States ++ (group9_2States ++ []))))) (codes := (readCodes 152 0x4d88234d80008269278260008268238230004d89274d80004dc8234dc000c7aa2b82b000c7a8238230004dca2b4dc000ba74d84d80004dca2e4dc0004dc4d84d8000ba7a2ea260001d88231d8000a3ac74834000a3a8238230001d8c741d80001d882609800029c4d809800029c82629c0001d84d81d800029cba709c0001d84dc1d80001d8ba71d800029c4dc3d80001c79271c70009268238230009269279260001c78231c70000000000870003cfba73c70001c74dc1c70001c7ba71c70003cf4dc1cf0000000009360000a31c71c7000b8f926b8f000b8f1c71c70000a39260a3)) (by decide) (by decide) (by decide +kernel) (verified_append group9_0 (verified_append (show verifiedNodes 0xaaaaffff8888cccc target 6 [nodeState10] from ⟨nodeBound10, True.intro⟩) (verified_append group9_1 (verified_append group9_2 (show verifiedNodes 0xaaaaffff8888cccc target 6 [] from True.intro)))))

def nodeState11 : Position := ([0x8888cccc, 0x505000004040, 0x555500004444, 0xffff0000cccc, 0xaa00ff008800cc, 0xa0a0f0f08080c0c, 0x2222333300000000], 88304527622208, 93823560598596, 723407247380057100, 2)

def group11_0States : List Position := (readCodes 6 0xb21721710610510410).map (stepNumber 0xaaaaffff8888cccc nodeState11)

end Rowsaaaaffff8888cccch9

end SixInput128114
