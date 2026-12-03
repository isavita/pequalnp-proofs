import RowSlice0104

namespace SixInput128114
open SynthesisBounds TableRestriction

namespace Rowsaaaaffff8888cccch9

def floors : List (Nat × Nat) := [(0xaaaafafa00000000,6), (0x44448888cccc,7), (0xf5f50000c4c4,7), (0xff000000cc00,6), (0xf3f30000c0c0,6), (0x8080c0c08080c0c0,5), (0x8888444488884444,6), (0xaa00f0008800c0,6), (0x8888cc008888cc00,7), (0x8888cc00,4), (0xaaaaeeee00000000,6), (0xff000000cc,5), (0xa050f0008040c0,6), (0xeeee0000cccc,7), (0xaaaa88888888,5)]
set_option maxRecDepth 65536 in
lemma ready : RootEleven.priceList target floors := ⟨f_aaaafafa00000000_6,⟨f_44448888cccc_7,⟨f_f5f50000c4c4_7,⟨f_ff000000cc00_6,⟨f_f3f30000c0c0_6,⟨f_8080c0c08080c0c0_5,⟨f_8888444488884444_6,⟨f_aa00f0008800c0_6,⟨f_8888cc008888cc00_7,⟨f_8888cc00_4,⟨f_aaaaeeee00000000_6,⟨f_ff000000cc_5,⟨f_a050f0008040c0_6,⟨f_eeee0000cccc_7,⟨f_aaaa88888888_5,True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
lemma floorAvailable : ∀ r ∈ floors, LowU true r.1 target r.2 := RootEleven.priceAt target floors ready
abbrev points := RootEleven.points
abbrev readCodes := RootEleven.readCodes
lemma validPoints : ptsMaskOK true true 0xaaaaffff8888cccc target 0xaaa8acec88804040 (points 0x2531300088c8c) = true := by decide +kernel
def nodeState0 : Position := ([0x8888cccc, 0x555500004444, 0xffff0000cccc, 0xaa00ff008800cc, 0xa0a0f0f08080c0c, 0x2222333300000000], 0, 0, 0, 0)

def group0_0States : List Position := (readCodes 13 0xc40f30e30d30c30f20e20d20c20f10e10d10c10).map (stepNumber 0xaaaaffff8888cccc nodeState0)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group0_0 : verifiedNodes 0xaaaaffff8888cccc target 7 group0_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 0 [], .cut 1 [], .cut 1 [], .cut 1 [], .cut 2 [], .cut 2 [], .cut 2 [], .cut 2 [], .cut 3 [], .cut 3 [], .cut 3 [], .cut 3 [], .cut 4 []] (by decide +kernel)

def nodeState1 : Position := ([0x8888cccc, 0x555500004444, 0xffff0000cccc, 0xaa00ff008800cc, 0xa0a0f0f08080c0c, 0xa0a0f0f8888cccc, 0x2222333300000000], 723407249535978700, 2290666700, 723407247380057100, 1)

def group1_0States : List Position := (readCodes 4 0xb50750b40640).map (stepNumber 0xaaaaffff8888cccc nodeState1)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group1_0 : verifiedNodes 0xaaaaffff8888cccc target 6 group1_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 0 [], .cut 5 [], .cut 2 [3140], .cut 5 []] (by decide +kernel)

def nodeState2 : Position := ([0x555500004444, 0xffff0000cccc, 0xaa00ff008800cc, 0xa0a0f0f08080c0c, 0xa0a0f0f8888cccc, 0x222233338888cccc], 2459584642924727500, 2290666700, 2459584640634060800, 1)

def group2_0States : List Position := (readCodes 4 0xa30930b10710).map (stepNumber 0xaaaaffff8888cccc nodeState2)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group2_0 : verifiedNodes 0xaaaaffff8888cccc target 5 group2_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 6 [1060], .cut 2 [1092, 1093], .cut 2 [1092, 1093], .cut 5 []] (by decide +kernel)

def nodeState3 : Position := ([0xf0f0000cccc, 0x555500004444, 0xaa00ff008800cc, 0xa0a0f0f08080c0c, 0x222233338888cccc], 16557098978508, 281470681795788, 723407249535978700, 0)

def group3_0States : List Position := (readCodes 6 0xb43843b40840720520).map (stepNumber 0xaaaaffff8888cccc nodeState3)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group3_0 : verifiedNodes 0xaaaaffff8888cccc target 4 group3_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 7 [100, 1093], .cut 3 [1091, 1092], .cut 8 [100], .cut 2 [3106, 1093], .cut 5 [67], .cut 9 []] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound3 : excluded 0xaaaaffff8888cccc target 5 nodeState3 :=
  joinSelected (ps := (group3_0States ++ [])) (codes := (readCodes 84 0xa30a30879270870870a30870009271e4ba70a30a34dc2ab4dc4dc0a34dcba72ab2a3ba70870874dc28f08f4dc087087ba728f2870000a3b8f9079279079070a39070009274e49070870872dc4d80d82dc0870879074d8907b0f000b079074dc907907000907b0f4dc90f1d81c71c79079189079071c71c71d89181d8)) (by decide) (by decide) (by decide +kernel) (verified_append group3_0 (show verifiedNodes 0xaaaaffff8888cccc target 4 [] from True.intro))

def group2_1States : List Position := (readCodes 12 0xb54854b53853b43743b51851b41641841441).map (stepNumber 0xaaaaffff8888cccc nodeState2)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group2_1 : verifiedNodes 0xaaaaffff8888cccc target 5 group2_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 2 [1092, 1093], .cut 9 [], .cut 2 [1092, 1093], .cut 2 [1092, 1093], .cut 9 [], .cut 2 [1092, 1093], .cut 2 [2116, 1093], .cut 0 [], .cut 5 [], .cut 9 [], .cut 8 [], .cut 2 [3106, 1093]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound2 : excluded 0xaaaaffff8888cccc target 6 nodeState2 :=
  joinSelected (ps := (group2_0States ++ ([nodeState3] ++ (group2_1States ++ [])))) (codes := (readCodes 162 0xa3b8f9079279079070a39070009279270000a30a30879270870870a30870009271e40000000e6ba70a30a34dc2ab4dc4dc0a34dcba72ab2a3ba79079074dcb0fb074dc907907ba7b0f90fba70870874dc28f08f4dc087087ba728f2870000a30a31d84f41d81d80a31d80004f44e40009079071d80001d81d89079070000000001d80870872dc4d80d82dc0870871d84d81d82dcba70dc1d84dc1d81d8ba71d82dc4dc3d8bb00a30a31c70e41c71c70a31c7bb00e40e39269079071c71e61c71c79071c79261e61e61c70870870004d84d80000870871c74d80c73cfba73c71c74dc1c71c7ba71c73cf4dc1cf00000029c)) (by decide) (by decide) (by decide +kernel) (verified_append group2_0 (verified_append (show verifiedNodes 0xaaaaffff8888cccc target 5 [nodeState3] from ⟨nodeBound3, True.intro⟩) (verified_append group2_1 (show verifiedNodes 0xaaaaffff8888cccc target 5 [] from True.intro))))

def group1_1States : List Position := (readCodes 10 0x751651551451a41941b21721960560).map (stepNumber 0xaaaaffff8888cccc nodeState1)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group1_1 : verifiedNodes 0xaaaaffff8888cccc target 6 group1_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 0 [], .cut 8 [1060], .cut 6 [1060], .cut 2 [1092], .cut 2 [1092], .cut 5 [], .cut 0 [], .cut 2 [1028], .cut 1 [1060], .cut 2 [2052]] (by decide +kernel)

def nodeState4 : Position := ([0x8888cccc, 0xf0f0000cccc, 0x555500004444, 0xaa00ff008800cc, 0xa0a0f0f08080c0c, 0x2222333300000000], 16557098978508, 281470681795788, 723407249535978700, 0)

def group4_0States : List Position := (readCodes 4 0x731531a21921).map (stepNumber 0xaaaaffff8888cccc nodeState4)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group4_0 : verifiedNodes 0xaaaaffff8888cccc target 5 group4_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 2 [1028], .cut 2 [2052], .cut 7 [100], .cut 3 [1091]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound4 : excluded 0xaaaaffff8888cccc target 6 nodeState4 :=
  joinSelected (ps := (group4_0States ++ [])) (codes := (readCodes 96 0x87823087c66927c66c668238230879270874dc8234dcc7aa2b82bc7a8238234dca2b4dcba70870874dc28f08f4dc087087ba728f2871d88231d8a7a927927a7a8238231d89271d81d80870872dc4d80d82dc0870871d84d81d82dc0000dc1d84dc1d81d80001d82dc4dc3d81d81c71c700092629c0001c71c71d89261d84f41d8b8f0a3a7ab8f0a31d81d84f4a7a4e4)) (by decide) (by decide) (by decide +kernel) (verified_append group4_0 (show verifiedNodes 0xaaaaffff8888cccc target 5 [] from True.intro))

def group1_2States : List Position := (readCodes 19 0xb65a65965865a64964b54754753653553453b52752352652552852452).map (stepNumber 0xaaaaffff8888cccc nodeState1)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group1_2 : verifiedNodes 0xaaaaffff8888cccc target 6 group1_2States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 2 [1092], .cut 9 [], .cut 2 [], .cut 2 [1092], .cut 2 [], .cut 2 [], .cut 2 [1092], .cut 3 [], .cut 3 [1091], .cut 3 [], .cut 3 [1091], .cut 2 [2116], .cut 0 [], .cut 8 [1060], .cut 8 [1060], .cut 2 [34], .cut 8 [1060], .cut 8 [1060], .cut 2 [3106]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound1 : excluded 0xaaaaffff8888cccc target 7 nodeState1 :=
  joinSelected (ps := (group1_0States ++ ([nodeState2] ++ (group1_1States ++ ([nodeState4] ++ (group1_2States ++ [])))))) (codes := (readCodes 174 0x8238230009279270008238230009279270878230870009279270008238230879270870000008664dc8234dcc7aa2b82bc7a8238234dca2b4dcba7000ba74dc0004dc4dc0004dcba7000ba7ba70870874dc28f08f4dc087087ba728f2871d88231d8a7ac74874a7a8238231d8c741d80000000001d80001d81d80001d80000000001d80870872dc4d80d82dc0870871d84d81d82dcba70dc1d84dc1d81d8ba71d82dc4dc3d81c78231c79268648249268238231c78641c79260009261c70001c71c70001c79260009261c70870870004d84d80000870871c74d80c73cfba73c71c74dc1c71c7ba71c73cf4dc1cf00000029c000000000000000b8f0000870870a30000a3)) (by decide) (by decide) (by decide +kernel) (verified_append group1_0 (verified_append (show verifiedNodes 0xaaaaffff8888cccc target 6 [nodeState2] from ⟨nodeBound2, True.intro⟩) (verified_append group1_1 (verified_append (show verifiedNodes 0xaaaaffff8888cccc target 6 [nodeState4] from ⟨nodeBound4, True.intro⟩) (verified_append group1_2 (show verifiedNodes 0xaaaaffff8888cccc target 6 [] from True.intro))))))

def group0_1States : List Position := (readCodes 2 0xf40e40).map (stepNumber 0xaaaaffff8888cccc nodeState0)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group0_1 : verifiedNodes 0xaaaaffff8888cccc target 7 group0_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 0 [], .cut 5 []] (by decide +kernel)

def nodeState5 : Position := ([0x8888cccc, 0x555500004444, 0xffff0000cccc, 0xaa00ff008800cc, 0xa0a0f0f08080c0c, 0x222233338888cccc], 2459584642924727500, 2290666700, 2459584640634060800, 1)

def group5_0States : List Position := (readCodes 25 0xc42f32e32d32c32f51e51d51c51f41e41a41d41941c41f31e31d31c31f21b21721f50b50750).map (stepNumber 0xaaaaffff8888cccc nodeState5)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group5_0 : verifiedNodes 0xaaaaffff8888cccc target 6 group5_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 2 [], .cut 2 [1060], .cut 2 [1060], .cut 6 [], .cut 2 [1060], .cut 2 [1060], .cut 3 [1059], .cut 3 [1059], .cut 3 [1059], .cut 3 [1059], .cut 2 [1060], .cut 2 [1060], .cut 2 [1060], .cut 0 [], .cut 0 [], .cut 2 [1060], .cut 10 [], .cut 1 [], .cut 1 [], .cut 1 [], .cut 2 [1060], .cut 2 [1060], .cut 2 [1060], .cut 2 [1060], .cut 2 [1060]] (by decide +kernel)

def group5_1States : List Position := (readCodes 3 0xf42e42d42).map (stepNumber 0xaaaaffff8888cccc nodeState5)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group5_1 : verifiedNodes 0xaaaaffff8888cccc target 6 group5_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 2 [1060], .cut 2 [1060], .cut 2 [1060]] (by decide +kernel)

def nodeState6 : Position := ([0x8888cccc, 0x33330000cccc, 0x555500004444, 0xaa00ff008800cc, 0xa0a0f0f08080c0c, 0x222233338888cccc], 56294136401100, 281470681795788, 2459584642924727500, 0)

end Rowsaaaaffff8888cccch9

end SixInput128114
