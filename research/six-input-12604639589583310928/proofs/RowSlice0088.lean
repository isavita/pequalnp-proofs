import RowSlice0087

namespace SixInput128114
open SynthesisBounds TableRestriction

namespace Rowsff00ffcccccccch9
def group0_1States : List Position := (readCodes 6 0xf30e30d30c30f20e20).map (stepNumber 0xff00ffcccccccc nodeState0)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group0_1 : verifiedNodes 0xff00ffcccccccc target 7 group0_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 3 [], .cut 2 [], .cut 4 [], .cut 15 [], .cut 3 [], .cut 5 []] (by decide +kernel)

def nodeState6 : Position := ([0xcccccccc, 0xff0000cccc, 0xf000f0c0c0c0c, 0x330033cc00cc00, 0x55005544444444], 14355446278179840, 3422604288, 14355442855575552, 1)

def group6_0States : List Position := (readCodes 25 0xe31d31c31f21e21d21c21f40e40d40c40f30e30d30c30f20e20d20c20f10e10610d10c10410).map (stepNumber 0xff00ffcccccccc nodeState6)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group6_0 : verifiedNodes 0xff00ffcccccccc target 6 group6_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 1 [], .cut 1 [], .cut 1 [], .cut 1 [], .cut 1 [], .cut 1 [], .cut 1 [], .cut 1 [], .cut 1 [], .cut 1 [], .cut 1 [], .cut 1 [], .cut 1 [], .cut 1 [], .cut 1 [], .cut 1 [], .cut 1 [], .cut 1 [], .cut 6 [], .cut 3 [], .cut 6 [], .cut 6 [], .cut 2 [], .cut 2 [], .cut 2 []] (by decide +kernel)

def group6_1States : List Position := (readCodes 8 0xe32d32c32f41e41d41c41f31).map (stepNumber 0xff00ffcccccccc nodeState6)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group6_1 : verifiedNodes 0xff00ffcccccccc target 6 group6_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 3 [], .cut 7 [1059], .cut 3 [], .cut 7 [1059], .cut 3 [], .cut 5 [1058], .cut 15 [1059], .cut 4 [1059]] (by decide +kernel)

def nodeState7 : Position := ([0xcccccccc, 0xff0000cccc, 0xf000f0c0c0c0c, 0x300030c000c000, 0x330033cc00cc00, 0x55005544444444], 13511008261816320, 4222189277285388, 14355446278179840, 3)

def group7_0States : List Position := (readCodes 16 0xb53a53953853b43743932532731631531431730630530430).map (stepNumber 0xff00ffcccccccc nodeState7)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group7_0 : verifiedNodes 0xff00ffcccccccc target 5 group7_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 1 [1058], .cut 1 [], .cut 1 [1058], .cut 1 [], .cut 2 [2083], .cut 9 [], .cut 2 [35], .cut 9 [], .cut 1 [2082], .cut 15 [1059], .cut 16 [], .cut 1 [3106], .cut 10 [3074], .cut 17 [], .cut 17 [], .cut 10 [2]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound7 : excluded 0xff00ffcccccccc target 6 nodeState7 :=
  joinSelected (ps := (group7_0States ++ [])) (codes := (readCodes 66 0x4dc3cf3cf8231c71c78233cf3cf4dc1c71c70003cf3cf0001c71c70003cf3cf0001c71c70000007974d869c4980871c708708769c0874d81c70c700000028f1d80001d878f00078f78f00078f1d80001d8c5c000c5c90f00090f90f00090fc5c000c5c)) (by decide) (by decide) (by decide +kernel) (verified_append group7_0 (show verifiedNodes 0xff00ffcccccccc target 5 [] from True.intro))

def group6_2States : List Position := (readCodes 1 0xc42).map (stepNumber 0xff00ffcccccccc nodeState6)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group6_2 : verifiedNodes 0xff00ffcccccccc target 6 group6_2States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 10 []] (by decide +kernel)

def nodeState8 : Position := ([0xcccccccc, 0xff0000cccc, 0xf000f0c0c0c0c, 0x330033cc00cc00, 0x55005544444444, 0x5f005f4c4c4c4c], 26740532089474124, 4222189277285388, 23925739237950532, 1)

def group8_0States : List Position := (readCodes 14 0x643443b52752b42642751651551451750650550450).map (stepNumber 0xff00ffcccccccc nodeState8)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group8_0 : verifiedNodes 0xff00ffcccccccc target 5 group8_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 1 [1025], .cut 1 [], .cut 1 [1025], .cut 1 [], .cut 6 [3], .cut 3 [], .cut 6 [2051], .cut 3 [], .cut 10 [1025], .cut 10 [1025], .cut 1 [3073], .cut 10 [1025], .cut 18 [1025], .cut 17 []] (by decide +kernel)

def nodeState9 : Position := ([0xcccccccc, 0xff0000cccc, 0xf000f0c0c0c0c, 0x1300134c004c00, 0x55005544444444], 5348107436968960, 14355446278179840, 26740532089474124, 0)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound9 : excluded 0xff00ffcccccccc target 5 nodeState9 :=
  joinSelected (ps := []) (codes := (readCodes 48 0x4dc69c1cf7971c71c779769c7974dc1c71c70874dc08728f79728728f4dc08f0877970871d88231d878f79778f78f8237871d87977870a379779790f82390f90f7979070a3823907)) (by decide) (by decide) (by decide +kernel) (show verifiedNodes 0xff00ffcccccccc target 4 [] from True.intro)

def group8_1States : List Position := (readCodes 9 0xb54754b53753353653553853453).map (stepNumber 0xff00ffcccccccc nodeState8)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group8_1 : verifiedNodes 0xff00ffcccccccc target 5 group8_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 17 [], .cut 19 [], .cut 18 [2082], .cut 17 [], .cut 18 [34], .cut 18 [34], .cut 17 [], .cut 1 [2049], .cut 10 [1025]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound8 : excluded 0xff00ffcccccccc target 6 nodeState8 :=
  joinSelected (ps := (group8_0States ++ ([nodeState9] ++ (group8_1States ++ [])))) (codes := (readCodes 60 0x1c70000000007970007977970007970000000004dc69c4dc79700079779769c7974dc00049c0000004d800069c69c0870000871d80001d878f00078f78f00078f1d80001d83e60003e690f00090f90f00090f3e60003e6)) (by decide) (by decide) (by decide +kernel) (verified_append group8_0 (verified_append (show verifiedNodes 0xff00ffcccccccc target 5 [nodeState9] from ⟨nodeBound9, True.intro⟩) (verified_append group8_1 (show verifiedNodes 0xff00ffcccccccc target 5 [] from True.intro))))

def group6_3States : List Position := (readCodes 4 0xd43c43f42e42).map (stepNumber 0xff00ffcccccccc nodeState6)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group6_3 : verifiedNodes 0xff00ffcccccccc target 6 group6_3States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 10 [], .cut 10 [], .cut 18 [], .cut 18 []] (by decide +kernel)

def nodeState10 : Position := ([0xcccccccc, 0xff0000cccc, 0xf000f0c0c0c0c, 0x22002288008800, 0x330033cc00cc00, 0x55005544444444], 9570297518786560, 14355446278179840, 23925739237950532, 2)

def group10_0States : List Position := (readCodes 9 0x432731631531431730630530430).map (stepNumber 0xff00ffcccccccc nodeState10)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group10_0 : verifiedNodes 0xff00ffcccccccc target 5 group10_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 1 [1026], .cut 1 [], .cut 1 [1026], .cut 1 [], .cut 2 [2051], .cut 3 [], .cut 2 [3], .cut 3 [], .cut 10 [3106]] (by decide +kernel)

def nodeState11 : Position := ([0xcccccccc, 0xff0000cccc, 0xf000f0c0c0c0c, 0x2f002f8c0c8c0c, 0x330033cc00cc00, 0x55005544444444], 13229528118496268, 4222189277285388, 9570297518786560, 1)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound11 : excluded 0xff00ffcccccccc target 5 nodeState11 :=
  joinSelected (ps := []) (codes := (readCodes 29 0x1cf1c77971c769c1c73cf1c74dc7974dc79769c1c769c1c74dc7974dc79708778f2dc2dc78f90fc5cc5c90f)) (by decide) (by decide) (by decide +kernel) (show verifiedNodes 0xff00ffcccccccc target 4 [] from True.intro)

def group10_1States : List Position := (readCodes 8 0xb54754953553b43743732632).map (stepNumber 0xff00ffcccccccc nodeState10)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group10_1 : verifiedNodes 0xff00ffcccccccc target 5 group10_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 10 [34], .cut 17 [], .cut 18 [1026], .cut 1 [3074], .cut 18 [1026], .cut 1 [2050], .cut 18 [1026], .cut 18 [1026]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound10 : excluded 0xff00ffcccccccc target 6 nodeState10 :=
  joinSelected (ps := (group10_0States ++ ([nodeState11] ++ (group10_1States ++ [])))) (codes := (readCodes 45 0x1cf0000003cf0000004dc08700008786600086686600086608700008778f00078f2dc0002dc2dc0002dc78f00078f90f00090fc5c000c5cc5c000c5c90f00090f)) (by decide) (by decide) (by decide +kernel) (verified_append group10_0 (verified_append (show verifiedNodes 0xff00ffcccccccc target 5 [nodeState11] from ⟨nodeBound11, True.intro⟩) (verified_append group10_1 (show verifiedNodes 0xff00ffcccccccc target 5 [] from True.intro))))

def group6_4States : List Position := (readCodes 1 0xf43).map (stepNumber 0xff00ffcccccccc nodeState6)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group6_4 : verifiedNodes 0xff00ffcccccccc target 6 group6_4States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 18 []] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound6 : excluded 0xff00ffcccccccc target 7 nodeState6 :=
  joinSelected (ps := (group6_0States ++ (group6_1States ++ ([nodeState7] ++ (group6_2States ++ ([nodeState8] ++ (group6_3States ++ ([nodeState10] ++ (group6_4States ++ []))))))))) (codes := (readCodes 160 0x4dc3cf1cf0007971c71c70007973cf3c70004dc1c71c70004d869c4980000871c708700008769c0870004d81c70c70000874dc08700028f79728700028f4dc08f0000877970870001d81c71c700078f69c78f00078f1c71c70001d869c1d70001d88231d800078f79778f00078f8237870001d879778700078f0870870002dc4970970002dc08708700078f497487000c5c1c71c700090f92690f00090f1c71c7000c5c926c1c0000a379779700090f82390f00090f7979070000a382390700090f087087000c5c866c5c000c5c08708700090f86680f000c5c78f78f00090f00090f00090f78f78f000c5c00085c)) (by decide) (by decide) (by decide +kernel) (verified_append group6_0 (verified_append group6_1 (verified_append (show verifiedNodes 0xff00ffcccccccc target 6 [nodeState7] from ⟨nodeBound7, True.intro⟩) (verified_append group6_2 (verified_append (show verifiedNodes 0xff00ffcccccccc target 6 [nodeState8] from ⟨nodeBound8, True.intro⟩) (verified_append group6_3 (verified_append (show verifiedNodes 0xff00ffcccccccc target 6 [nodeState10] from ⟨nodeBound10, True.intro⟩) (verified_append group6_4 (show verifiedNodes 0xff00ffcccccccc target 6 [] from True.intro)))))))))

end Rowsff00ffcccccccch9

end SixInput128114
