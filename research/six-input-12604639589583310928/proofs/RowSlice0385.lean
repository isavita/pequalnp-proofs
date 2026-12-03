import RowSlice0384

namespace SixInput128114
open SynthesisBounds TableRestriction

namespace Rowsffffffffcccccccch11
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound881 : excluded 0xffffffffcccccccc target 6 nodeState881 :=
  joinSelected (ps := (group881_0States ++ [])) (codes := (readCodes 27 0x4d8bab9264d869c69c8238638278660870878260009234d8797797ba70d878f78f1d84d89079071e4)) (by decide) (by decide) (by decide +kernel) (verified_append group881_0 (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro))

def group878_3States : List Position := (readCodes 6 0xb64a64964864b54754).map (stepNumber 0xffffffffcccccccc nodeState878)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group878_3 : verifiedNodes 0xffffffffcccccccc target 6 group878_3States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 205 [5], .cut 204 [5, 1088], .cut 24 [5, 1088, 3076], .cut 24 [5, 1088], .cut 64 [3106, 38, 1120], .cut 18 [1056]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound878 : excluded 0xffffffffcccccccc target 7 nodeState878 :=
  joinSelected (ps := (group878_0States ++ ([nodeState879] ++ (group878_1States ++ ([nodeState880] ++ (group878_2States ++ ([nodeState881] ++ (group878_3States ++ [])))))))) (codes := (readCodes 78 0x86492669c823bb069c823926823864bb0863000926926000bb0bb0000926926000bb0bb00000009274d8e3a4d8bab926926babe3abab4d89264d80000000874dc0004dc7970007977970007974dc0004dc1d80001d878f00078f78f00078f1d80001d80e40000e49070009079070009070e40000e4)) (by decide) (by decide) (by decide +kernel) (verified_append group878_0 (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState879] from ⟨nodeBound879, True.intro⟩) (verified_append group878_1 (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState880] from ⟨nodeBound880, True.intro⟩) (verified_append group878_2 (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState881] from ⟨nodeBound881, True.intro⟩) (verified_append group878_3 (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro))))))))

def group819_9States : List Position := (readCodes 2 0xd53c53).map (stepNumber 0xffffffffcccccccc nodeState819)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group819_9 : verifiedNodes 0xffffffffcccccccc target 7 group819_9States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 26 [5, 1088], .cut 27 [2053, 1088]] (by decide +kernel)

def nodeState882 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xa0a0a0a08080808, 0xf0f0f0f0c0c0c0c, 0x3333333344444444, 0x5555555544444444], 723401728347080712, 1085102592520621068, 6148914690950186052, 2)

def group882_0States : List Position := (readCodes 22 0xb64764963563b53a53953853b43743732632532432731631531431730630530430).map (stepNumber 0xffffffffcccccccc nodeState882)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group882_0 : verifiedNodes 0xffffffffcccccccc target 6 group882_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 12 [5, 1088], .cut 36 [3232, 1088], .cut 12 [5, 1088], .cut 36 [3232, 1088], .cut 6 [5, 1088], .cut 170 [5, 1088], .cut 6 [5, 1088], .cut 6 [2050, 38, 1120], .cut 56 [5, 1088], .cut 171 [4, 1088], .cut 56 [5, 1088], .cut 46 [3232, 1088], .cut 26 [5, 1088], .cut 1 [2, 38, 1120], .cut 64 [34, 38, 1120], .cut 121 [1061], .cut 66 [2050, 38, 1120], .cut 66 [5, 1088], .cut 27 [2053, 1088], .cut 1 [5, 1088, 1092], .cut 26 [5, 1088], .cut 26 [5, 1088]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound882 : excluded 0xffffffffcccccccc target 7 nodeState882 :=
  joinSelected (ps := (group882_0States ++ [])) (codes := (readCodes 69 0x8649261c7823bb01c7823926823864bb0864000000826000000e3a0008648640008238230008648640008238230000004d87970007974dc0004dc4dc0004dc79700079778f00078f2dc0002dc2dc0002dc78f00078f9070009070e40000e40e40000e4907000907)) (by decide) (by decide) (by decide +kernel) (verified_append group882_0 (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro))

def nodeState883 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x3333333344444444, 0x5050505040404040, 0x5555555544444444], 5787213826776645696, 1085102592520621068, 6148914690950186052, 3)

def group883_0States : List Position := (readCodes 22 0xb65765664464754654554454953553752652552452751651551451750650550450).map (stepNumber 0xffffffffcccccccc nodeState883)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group883_0 : verifiedNodes 0xffffffffcccccccc target 6 group883_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 26 [5, 1088], .cut 72 [1056], .cut 62 [], .cut 72 [1056], .cut 6 [4, 38, 1120], .cut 34 [5, 1088], .cut 6 [2052, 38, 1120], .cut 34 [5, 1088], .cut 8 [5, 1088], .cut 77 [2053, 1088], .cut 8 [5, 1088], .cut 55 [5, 1088], .cut 1 [5, 1088, 1092], .cut 27 [2053, 1088], .cut 18 [1056], .cut 72 [1056], .cut 204 [5, 1088], .cut 72 [1056], .cut 64 [5, 1088, 3140], .cut 64 [5, 1088, 3140], .cut 26 [5, 1088], .cut 1 [2, 38, 1120]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound883 : excluded 0xffffffffcccccccc target 7 nodeState883 :=
  joinSelected (ps := (group883_0States ++ [])) (codes := (readCodes 66 0x926864e3a69c82300069c823e3a8238640008638230008239270009279270009278230008230000000874dc0004dc7970007977970007974dc0004dc1d80001d878f00078f78f00078f1d80001d80e40000e49070009079070009070e40000e4)) (by decide) (by decide) (by decide +kernel) (verified_append group883_0 (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro))

def group819_10States : List Position := (readCodes 4 0xf54e54d54c54).map (stepNumber 0xffffffffcccccccc nodeState819)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group819_10 : verifiedNodes 0xffffffffcccccccc target 7 group819_10States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 64 [5, 1088], .cut 66 [5, 1088], .cut 64 [5, 1088], .cut 72 [1056]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound819 : excluded 0xffffffffcccccccc target 8 nodeState819 :=
  joinSelected (ps := ([nodeState820] ++ (group819_0States ++ ([nodeState824] ++ ([nodeState825] ++ (group819_1States ++ ([nodeState826] ++ (group819_2States ++ ([nodeState833] ++ ([nodeState837] ++ ([nodeState840] ++ ([nodeState844] ++ (group819_3States ++ ([nodeState846] ++ (group819_4States ++ ([nodeState849] ++ (group819_5States ++ ([nodeState852] ++ (group819_6States ++ ([nodeState857] ++ (group819_7States ++ ([nodeState861] ++ (group819_8States ++ ([nodeState863] ++ ([nodeState865] ++ ([nodeState869] ++ ([nodeState874] ++ ([nodeState878] ++ (group819_9States ++ ([nodeState882] ++ ([nodeState883] ++ (group819_10States ++ [])))))))))))))))))))))))))))))))) (codes := (readCodes 240 0x8649261c7000823bb01c7000823926823000864bb08630004d8e3a4d8000087926087000087e3a0870004d89264d80004d88234d80000879270870000878230870004d89274d80004dc9264dc000797b2e7970007979267970004dcb2e4dc0004dc8234dc000797a2b7970007978237970004dca2b4dc0007970870870004dc28f08f0004dc08708700079728f2870001d89261d800078fd3678f00078f92678f0001d8d361d80001d88231d800078fc3378f00078f82378f0001d8c331d800078f0870870002dc4970970002dc08708700078f49748700078fba77870001d87977870001d8ba71d800078f79778f0000e40000e40009079269070009070009070000e4926fa00000e4000b8f0009078239070009070009070000e48238230009070870870000e48660e40000e4087087000907866807000b0f797b07000907ba7907000907797907000b0fba790f000d1778fd07000907a7a90700090778f907000d17a7a917)) (by decide) (by decide) (by decide +kernel) (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState820] from ⟨nodeBound820, True.intro⟩) (verified_append group819_0 (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState824] from ⟨nodeBound824, True.intro⟩) (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState825] from ⟨nodeBound825, True.intro⟩) (verified_append group819_1 (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState826] from ⟨nodeBound826, True.intro⟩) (verified_append group819_2 (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState833] from ⟨nodeBound833, True.intro⟩) (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState837] from ⟨nodeBound837, True.intro⟩) (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState840] from ⟨nodeBound840, True.intro⟩) (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState844] from ⟨nodeBound844, True.intro⟩) (verified_append group819_3 (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState846] from ⟨nodeBound846, True.intro⟩) (verified_append group819_4 (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState849] from ⟨nodeBound849, True.intro⟩) (verified_append group819_5 (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState852] from ⟨nodeBound852, True.intro⟩) (verified_append group819_6 (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState857] from ⟨nodeBound857, True.intro⟩) (verified_append group819_7 (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState861] from ⟨nodeBound861, True.intro⟩) (verified_append group819_8 (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState863] from ⟨nodeBound863, True.intro⟩) (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState865] from ⟨nodeBound865, True.intro⟩) (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState869] from ⟨nodeBound869, True.intro⟩) (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState874] from ⟨nodeBound874, True.intro⟩) (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState878] from ⟨nodeBound878, True.intro⟩) (verified_append group819_9 (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState882] from ⟨nodeBound882, True.intro⟩) (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState883] from ⟨nodeBound883, True.intro⟩) (verified_append group819_10 (show verifiedNodes 0xffffffffcccccccc target 7 [] from True.intro))))))))))))))))))))))))))))))))

end Rowsffffffffcccccccch11

end SixInput128114
