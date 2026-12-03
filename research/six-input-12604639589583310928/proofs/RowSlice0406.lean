import RowSlice0405

namespace SixInput128114
open SynthesisBounds TableRestriction

namespace Rowsffffffffcccccccch11
def nodeState996 : Position := ([0xcccccccc, 0xffff0000cccc, 0xffffff00cccccc, 0x444044404440444, 0xccc0ccc0ccc0ccc, 0xf0f0f0f0c0c0c0c, 0x5555555544444444], 307375364743889988, 922126094231669964, 6148914690950186052, 0)

def group996_0States : List Position := (readCodes 4 0x232132231131).map (stepNumber 0xffffffffcccccccc nodeState996)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group996_0 : verifiedNodes 0xffffffffcccccccc target 5 group996_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 34 [1124, 1124, 2144], .cut 33 [1124, 1124, 2144], .cut 26 [1124, 1124, 2144], .cut 220 [1124, 2115]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound996 : excluded 0xffffffffcccccccc target 6 nodeState996 :=
  joinSelected (ps := (group996_0States ++ [])) (codes := (readCodes 25 0x4d80870873cf8643cf1cf1c70874d80874d88234dc0000004dc1d80000001d890f0a30a390f)) (by decide) (by decide) (by decide +kernel) (verified_append group996_0 (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro))

def nodeState997 : Position := ([0xcccccccc, 0xffff0000cccc, 0xffffff00cccccc, 0xccc0ccc0ccc0ccc, 0xf0f0f0f0c0c0c0c, 0x5555555544444444, 0x5ddd5ddd4ccc4ccc], 6763665420437966028, 922126094231669964, 6148914690950186052, 1)

def group997_0States : List Position := (readCodes 2 0x361061).map (stepNumber 0xffffffffcccccccc nodeState997)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group997_0 : verifiedNodes 0xffffffffcccccccc target 5 group997_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 15 [1124, 1124, 2144], .cut 45 [1091, 2112]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound997 : excluded 0xffffffffcccccccc target 6 nodeState997 :=
  joinSelected (ps := (group997_0States ++ [])) (codes := (readCodes 24 0x3cf8660870878664980870870c78641c7823c7a4dc4dcc7a0001d81d80003e690f90f3e6)) (by decide) (by decide) (by decide +kernel) (verified_append group997_0 (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro))

def group993_2States : List Position := (readCodes 1 0xe53).map (stepNumber 0xffffffffcccccccc nodeState993)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group993_2 : verifiedNodes 0xffffffffcccccccc target 6 group993_2States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 38 [1124, 2116]] (by decide +kernel)

def nodeState998 : Position := ([0xcccccccc, 0xffff0000cccc, 0xffffff00cccccc, 0xccc0ccc0ccc0ccc, 0xf0f0f0f0c0c0c0c, 0x5111511140004000, 0x5555555544444444], 5841539326206296064, 922126094231669964, 6148914690950186052, 3)

def group998_0States : List Position := (readCodes 6 0x254154252152251151).map (stepNumber 0xffffffffcccccccc nodeState998)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group998_0 : verifiedNodes 0xffffffffcccccccc target 5 group998_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 34 [1124, 1124, 2144], .cut 33 [1124, 1124, 2144], .cut 34 [1091, 2112, 1190], .cut 77 [2083, 1056], .cut 8 [1124, 3170, 1092], .cut 64 [1124, 1124, 2144]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound998 : excluded 0xffffffffcccccccc target 6 nodeState998 :=
  joinSelected (ps := (group998_0States ++ [])) (codes := (readCodes 22 0x3cf4980870870c70870000000878234dc0000004dc1d80000001d80a390f90f0a3)) (by decide) (by decide) (by decide +kernel) (verified_append group998_0 (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound993 : excluded 0xffffffffcccccccc target 7 nodeState993 :=
  joinSelected (ps := (group993_0States ++ ([nodeState994] ++ (group993_1States ++ ([nodeState996] ++ ([nodeState997] ++ (group993_2States ++ ([nodeState998] ++ [])))))))) (codes := (readCodes 80 0x8641c71c70008233cf3c70008231c71c70008643cf1cf00092708708700082386608f000823087087000927866866000c7a8237970004dce3b7970004dc8234dc000c7ae3bc7a0000008238230001d8c331d80001d88231d8000000c333d800090f0009070000a38239070000a30000a300090f82390f)) (by decide) (by decide) (by decide +kernel) (verified_append group993_0 (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState994] from ⟨nodeBound994, True.intro⟩) (verified_append group993_1 (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState996] from ⟨nodeBound996, True.intro⟩) (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState997] from ⟨nodeBound997, True.intro⟩) (verified_append group993_2 (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState998] from ⟨nodeBound998, True.intro⟩) (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro))))))))

def group990_4States : List Position := (readCodes 14 0xf65e65d65c65f64b64e64d64c64864f54e54a54654).map (stepNumber 0xffffffffcccccccc nodeState990)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group990_4 : verifiedNodes 0xffffffffcccccccc target 7 group990_4States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 55 [1124], .cut 16 [1091, 1091], .cut 16 [1091, 1091], .cut 1 [1124, 1124], .cut 79 [1124], .cut 55 [1124], .cut 27 [1124, 1124], .cut 38 [1124], .cut 42 [2115], .cut 42 [2115], .cut 64 [1124, 1124], .cut 66 [1124, 1124], .cut 64 [1124, 1124], .cut 64 [1124, 1124]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound990 : excluded 0xffffffffcccccccc target 8 nodeState990 :=
  joinSelected (ps := (group990_0States ++ (group990_1States ++ (group990_2States ++ ([nodeState991] ++ (group990_3States ++ ([nodeState993] ++ (group990_4States ++ [])))))))) (codes := (readCodes 180 0x8649268240008231c71c70008239268230008641c71c70000001c71c7000ba73cf3c7000ba71c71c70000003cf1cf000ba7823823000000000000000000823823000ba7000b270004d869c4980000871c708700008769c0870004d81c70c700008782308700086692786600086682382300008792708700000000008f0004dc1c71c700000069c49c0000001c71c70004dc69c4dc0004dc8234dc000c7ae3bc7a000c7a8238230004dce3b4dc000000ba77970004dc0007970004dcba74dc0000000000000000000870870004dc0004dc0004dc087087000000000697000000ba7ba70001d80001d80001d8ba71d80000000003d8000b8f000b870000a3ba7b870000a30000a3000b8fba7b8f)) (by decide) (by decide) (by decide +kernel) (verified_append group990_0 (verified_append group990_1 (verified_append group990_2 (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState991] from ⟨nodeBound991, True.intro⟩) (verified_append group990_3 (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState993] from ⟨nodeBound993, True.intro⟩) (verified_append group990_4 (show verifiedNodes 0xffffffffcccccccc target 7 [] from True.intro))))))))

def group989_2States : List Position := (readCodes 25 0x853f43b43e43a43d43943c43843f62b62e62d62c62862f52e52a52d52952c52f42e42a42d42).map (stepNumber 0xffffffffcccccccc nodeState989)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group989_2 : verifiedNodes 0xffffffffcccccccc target 8 group989_2States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 80 [], .cut 8 [1124], .cut 8 [1124], .cut 75 [], .cut 1 [1124], .cut 1 [1124], .cut 1 [1124], .cut 40 [1124], .cut 40 [1124], .cut 1 [1124], .cut 41 [1124], .cut 41 [1124], .cut 83 [], .cut 56 [1124], .cut 42 [], .cut 80 [], .cut 6 [67], .cut 43 [], .cut 13 [], .cut 13 [1124], .cut 13 [], .cut 43 [], .cut 6 [3139], .cut 43 [], .cut 1 []] (by decide +kernel)

def group989_3States : List Position := (readCodes 11 0xd63963c63863f53b53e53a53d53953c53).map (stepNumber 0xffffffffcccccccc nodeState989)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group989_3 : verifiedNodes 0xffffffffcccccccc target 8 group989_3States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 1 [1124], .cut 1 [1124], .cut 1 [1124], .cut 16 [1091], .cut 16 [1091], .cut 1 [], .cut 1 [1124], .cut 34 [], .cut 43 [], .cut 45 [], .cut 45 []] (by decide +kernel)

def nodeState999 : Position := ([0xcccccccc, 0xffff0000cccc, 0xaaaaaa00888888, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x3333333300000000, 0x5555555544444444], 48038393170921608, 72057589756382412, 6148914690950186052, 2)

def group999_0States : List Position := (readCodes 3 0x520c20420).map (stepNumber 0xffffffffcccccccc nodeState999)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group999_0 : verifiedNodes 0xffffffffcccccccc target 7 group999_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 0 [2053], .cut 221 [2051], .cut 36 []] (by decide +kernel)

def nodeState1000 : Position := ([0xcccccccc, 0xffff0000cccc, 0xaaaaaa00888888, 0xaaaaaacccccccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x3333333300000000, 0x5555555544444444], 48038396597947596, 3435973836, 48038393170921608, 1)

def group1000_0States : List Position := (readCodes 5 0x142332331031320).map (stepNumber 0xffffffffcccccccc nodeState1000)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group1000_0 : verifiedNodes 0xffffffffcccccccc target 6 group1000_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 36 [], .cut 2 [1124, 2080], .cut 56 [2181, 2085], .cut 0 [5], .cut 15 [2051, 1030]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound1000 : excluded 0xffffffffcccccccc target 7 nodeState1000 :=
  joinSelected (ps := (group1000_0States ++ [])) (codes := (readCodes 94 0x86469c82369c4d80870874d808786682308749c79779769c79782b82379708708f08728769ce3a69ce3a864823864823087bab087bab797ba7797ba71c78648238648234d80874d80874dc7970007970001d878f78f1d878f83382378f0870970874877877871d878f00078f78f00078f1d81d878f69ce3a69c0e41e60870e40871e47970e47972e4b8f0000e4)) (by decide) (by decide) (by decide +kernel) (verified_append group1000_0 (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro))

end Rowsffffffffcccccccch11

end SixInput128114
