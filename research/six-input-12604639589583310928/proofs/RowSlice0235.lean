import RowSlice0234

namespace SixInput128114
open SynthesisBounds TableRestriction

namespace Rowsaaaaffff88888888h8

def floors : List (Nat × Nat) := [(0xaaaafafa00000000,6), (0x444488888888,5), (0xcccc88888888,6), (0xaaaa555500000000,5), (0xaaaaff0000000000,5), (0xff00880088,5), (0xaaaa88888888,5), (0xff0088008800,5), (0xaaaaa0a088888080,5), (0xa0affff00000000,6), (0x202474700000000,4), (0x2222777700000000,6), (0xaaaaeeee00000000,6), (0xff0000008800,4)]
set_option maxRecDepth 65536 in
lemma ready : RootEleven.priceList target floors := ⟨f_aaaafafa00000000_6,⟨f_444488888888_5,⟨f_cccc88888888_6,⟨f_aaaa555500000000_5,⟨f_aaaaff0000000000_5,⟨f_ff00880088_5,⟨f_aaaa88888888_5,⟨f_ff0088008800_5,⟨f_aaaaa0a088888080_5,⟨f_a0affff00000000_6,⟨f_202474700000000_4,⟨f_2222777700000000_6,⟨f_aaaaeeee00000000_6,⟨f_ff0000008800_4,True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
lemma floorAvailable : ∀ r ∈ floors, LowU true r.1 target r.2 := RootEleven.priceAt target floors ready
abbrev points := RootEleven.points
abbrev readCodes := RootEleven.readCodes
lemma validPoints : ptsMaskOK true true 0xaaaaffff88888888 target 0xaaa8acec88800000 (points 0x2531300088888) = true := by decide +kernel
def nodeState0 : Position := ([0x88888888, 0x555500000000, 0xffff00008888, 0xaa00ff00880088, 0xa0a0f0f08080808, 0x2222333300000000], 0, 0, 0, 0)

def group0_0States : List Position := (readCodes 25 0xf31e31d31c31f21b21721d50950550f40e40d40c40f30e30d30c30f20e20d20c20d10910510).map (stepNumber 0xaaaaffff88888888 nodeState0)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group0_0 : verifiedNodes 0xaaaaffff88888888 target 6 group0_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 0 [], .cut 1 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 2 [], .cut 0 [], .cut 3 [], .cut 3 [], .cut 3 [], .cut 4 [], .cut 5 [], .cut 6 [], .cut 7 []] (by decide +kernel)

def group0_1States : List Position := (readCodes 1 0xc41).map (stepNumber 0xaaaaffff88888888 nodeState0)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group0_1 : verifiedNodes 0xaaaaffff88888888 target 6 group0_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 0 []] (by decide +kernel)

def nodeState1 : Position := ([0x88888888, 0xffff00008888, 0xaa00ff00880088, 0xa0a0f0f08080808, 0xa0a5f5f08080808, 0x2222333300000000], 723495551907661832, 93823560581120, 723407247380056072, 1)

def group1_0States : List Position := (readCodes 16 0x654454a53953b43743b42842732532641441631431740540).map (stepNumber 0xaaaaffff88888888 nodeState1)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group1_0 : verifiedNodes 0xaaaaffff88888888 target 5 group1_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 0 [1088], .cut 0 [1088], .cut 8 [], .cut 9 [3136], .cut 8 [], .cut 9 [3136], .cut 5 [1026], .cut 5 [1026], .cut 10 [], .cut 10 [], .cut 0 [], .cut 0 [1088], .cut 2 [1025], .cut 2 [1025], .cut 2 [1025], .cut 11 [1088]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound1 : excluded 0xaaaaffff88888888 target 6 nodeState1 :=
  joinSelected (ps := (group1_0States ++ [])) (codes := (readCodes 123 0xbb0823823926000926926823823bb0000baebab823823000927827000823823bab9279230000004d84dc8234dcc7aa2b82bc7a8238234dca2b4dc0009269264dcb2e4dc4dc9264dc000b2eb26ba7000ba34dcbab4dc4dc0004dcba7babba71d88231d8a3ac74834a3a8238231d8c741d81d89261d82dc0002dc2dc9262dc1d80001d81d8bab1d82dc0002dc2dcbab2dc1d80001d82dcba70dc1d84dc1d81d8ba71d82dc4dc3d81e80001e80e39260e30e30000e31e8926926)) (by decide) (by decide) (by decide +kernel) (verified_append group1_0 (show verifiedNodes 0xaaaaffff88888888 target 5 [] from True.intro))

def nodeState2 : Position := ([0x88888888, 0x555500000000, 0xffff00008888, 0xaa00ff00880088, 0xa0a0f0f08080808, 0xa0a5f5f08080808, 0x2222333300000000], 723495551907661832, 93823560581120, 723407247380056072, 1)

def group2_0States : List Position := (readCodes 5 0x265065353053241).map (stepNumber 0xaaaaffff88888888 nodeState2)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group2_0 : verifiedNodes 0xaaaaffff88888888 target 5 group2_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 0 [1088], .cut 7 [], .cut 5 [], .cut 12 [34], .cut 11 []] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound2 : excluded 0xaaaaffff88888888 target 6 nodeState2 :=
  joinSelected (ps := (group2_0States ++ [])) (codes := (readCodes 48 0x8230008230008238278239234d84dc82b8234dc0004dc4dc000ba34dc4dcba71d88748231d81d82dc2dc1d81d82dc2dc1d80dc1d81d83d8823824823863926bab0001e80e40e41e8)) (by decide) (by decide) (by decide +kernel) (verified_append group2_0 (show verifiedNodes 0xaaaaffff88888888 target 5 [] from True.intro))

def group0_2States : List Position := (readCodes 25 0xd53c53f43e43d43c43f52e52d52c52f42e42d42c42f32e32d32c32f51e51d51c51f41e41a41).map (stepNumber 0xaaaaffff88888888 nodeState0)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group0_2 : verifiedNodes 0xaaaaffff88888888 target 6 group0_2States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 0 [], .cut 0 [], .cut 0 [], .cut 12 [], .cut 11 [], .cut 11 [], .cut 11 [], .cut 4 [], .cut 13 [], .cut 13 [], .cut 7 [], .cut 8 [], .cut 9 [], .cut 9 [], .cut 9 [], .cut 2 [], .cut 11 [], .cut 11 [], .cut 11 [], .cut 7 [], .cut 5 [], .cut 7 [], .cut 5 [], .cut 2 [], .cut 2 []] (by decide +kernel)

def group0_3States : List Position := (readCodes 6 0xf54e54d54c54f53e53).map (stepNumber 0xaaaaffff88888888 nodeState0)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group0_3 : verifiedNodes 0xaaaaffff88888888 target 6 group0_3States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 2 [], .cut 2 [], .cut 2 [], .cut 2 [], .cut 2 [], .cut 2 []] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound0 : excluded 0xaaaaffff88888888 target 7 nodeState0 :=
  joinSelected (ps := (group0_0States ++ (group0_1States ++ ([nodeState1] ++ ([nodeState2] ++ (group0_2States ++ (group0_3States ++ []))))))) (codes := (readCodes 204 0x4d88234d80008669278660008668238230004d89274d80004dc8234dc000c7aa2b82b000c7a8238230004dca2b4dc000ba74d84d80004dcbab4dc0004dc4d84d8000ba7baba660001d88231d8000a7ac74874000a7a8238230001d8c741d80001d88660d80002dc4d80d80002dc8662dc0001d84d81d80002dcba70dc0001d84dc1d80001d8ba71d80002dc4dc3d8000bb0823823000926864824000926823823000bb0864863000926bab8260000004d84d8000000babbab0009264d84d8000b2eba7ba70009264dc4dc000926ba7926000b2e4dc4dc0000000009360000000001e60001e84d84d80000e48660e40000e44d84d80001e88661e40002ec4dc4dc0000e4ba70e40000e44dc4dc0002ecba72e40004f41d81d80000e4a7a0e40000e41d81d80004f4a7a4e40000000000e3)) (by decide) (by decide) (by decide +kernel) (verified_append group0_0 (verified_append group0_1 (verified_append (show verifiedNodes 0xaaaaffff88888888 target 6 [nodeState1] from ⟨nodeBound1, True.intro⟩) (verified_append (show verifiedNodes 0xaaaaffff88888888 target 6 [nodeState2] from ⟨nodeBound2, True.intro⟩) (verified_append group0_2 (verified_append group0_3 (show verifiedNodes 0xaaaaffff88888888 target 6 [] from True.intro)))))))

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
lemma result : LowU true 0xaaaaffff88888888 target 8 :=
  certifiedStarts (mask := 0xaaa8acec88800000) (flip := true) (pts := points 0x2531300088888) (states := [[0x88888888, 0x555500000000, 0xffff00008888, 0xaa00ff00880088, 0xa0a0f0f08080808, 0x2222333300000000]])
    (by decide +kernel) (by decide +kernel) ⟨nodeBound0, True.intro⟩

end Rowsaaaaffff88888888h8

lemma f_aaaaffff88888888_8 : LowU true 0xaaaaffff88888888 target 8 := Rowsaaaaffff88888888h8.result

end SixInput128114
