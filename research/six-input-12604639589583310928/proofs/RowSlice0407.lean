import RowSlice0406

namespace SixInput128114
open SynthesisBounds TableRestriction

namespace Rowsffffffffcccccccch11
def group999_1States : List Position := (readCodes 1 0x620).map (stepNumber 0xffffffffcccccccc nodeState999)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group999_1 : verifiedNodes 0xffffffffcccccccc target 7 group999_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 0 [5]] (by decide +kernel)

def nodeState1001 : Position := ([0xcc444444, 0xcccccccc, 0xffff0000cccc, 0xaaaaaa00888888, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x3333333300000000, 0x5555555544444444], 3427025988, 3435973836, 48038393170921608, 2)

def group1001_0States : List Position := (readCodes 1 0x130).map (stepNumber 0xffffffffcccccccc nodeState1001)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group1001_0 : verifiedNodes 0xffffffffcccccccc target 6 group1001_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 36 []] (by decide +kernel)

def nodeState1002 : Position := ([0xcccccccc, 0xffff0000cccc, 0xaaaaaa00888888, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x33333333cc444444, 0x5555555544444444], 3689348817309942852, 3427025988, 3689348813882916864, 1)

def group1002_0States : List Position := (readCodes 1 0x132).map (stepNumber 0xffffffffcccccccc nodeState1002)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group1002_0 : verifiedNodes 0xffffffffcccccccc target 5 group1002_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 15 [2051, 2054, 1120]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound1002 : excluded 0xffffffffcccccccc target 6 nodeState1002 :=
  joinSelected (ps := (group1002_0States ++ [])) (codes := (readCodes 81 0x69c82369c8644d80870874d84d80870874d849c79779769c823797797a2308708f0872879268648238648234d80874d8087c7a7970007971d878f78f1d81d878f78f1d80870970874877877871d878f78f1d81d878f69c907907e1cb8f9079078230870e4087807b0790790790f9070e40e4907d07907907917)) (by decide) (by decide) (by decide +kernel) (verified_append group1002_0 (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro))

def group1001_1States : List Position := (readCodes 2 0x143331).map (stepNumber 0xffffffffcccccccc nodeState1001)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group1001_1 : verifiedNodes 0xffffffffcccccccc target 6 group1001_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 36 [1124, 32, 2055], .cut 15 [2051, 2054]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound1001 : excluded 0xffffffffcccccccc target 7 nodeState1001 :=
  joinSelected (ps := (group1001_0States ++ ([nodeState1002] ++ (group1001_1States ++ [])))) (codes := (readCodes 90 0x86469c82369c4d80870874d808786682308749c79779769c79782b82379708708f0872879268648238648234d80874d8087c7a7970007971d878f78f1d878f83382378f0870970874877877871d878f78f1d81d878f69ce3a69c0e41e60870e40871e47970e47972e400069ce3a69ce3a0000874d80874d8797ba7797ba700078f1d878f1d8b8f)) (by decide) (by decide) (by decide +kernel) (verified_append group1001_0 (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState1002] from ⟨nodeBound1002, True.intro⟩) (verified_append group1001_1 (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro))))

def group999_2States : List Position := (readCodes 24 0x942c42842f32b32732e32a32d32932532132c32832f21721e21621d21521c21421f20720).map (stepNumber 0xffffffffcccccccc nodeState999)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group999_2 : verifiedNodes 0xffffffffcccccccc target 7 group999_2States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 36 [], .cut 36 [1124, 32], .cut 1 [2052], .cut 56 [2052], .cut 41 [1124], .cut 56 [2052], .cut 1 [4], .cut 15 [2051], .cut 3 [2051], .cut 56 [2052], .cut 1 [2051], .cut 56 [2052], .cut 15 [], .cut 15 [2051], .cut 15 [], .cut 15 [2051], .cut 3 [2052], .cut 56 [2052], .cut 41 [1124, 2080], .cut 1 [3], .cut 41 [1124, 2080], .cut 46 [], .cut 195 [2052], .cut 27 []] (by decide +kernel)

def nodeState1003 : Position := ([0xcccccccc, 0xffff0000cccc, 0xaaaaaa00888888, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0xfafafaf0c8c8c8c, 0x3333333300000000, 0x5555555544444444], 1130315197857959052, 48038393170921608, 1085102592520621068, 1)

def group1003_0States : List Position := (readCodes 5 0x253153172352242).map (stepNumber 0xffffffffcccccccc nodeState1003)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group1003_0 : verifiedNodes 0xffffffffcccccccc target 6 group1003_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 27 [], .cut 46 [], .cut 45 [1088], .cut 15 [2051, 1124], .cut 8 [1124, 2080]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound1003 : excluded 0xffffffffcccccccc target 7 nodeState1003 :=
  joinSelected (ps := (group1003_0States ++ [])) (codes := (readCodes 53 0x86469c82369c69c7a069c7a08239278239274d87a069c4d84d88668234d808749c79779769c79782b82379779700000079779786e4d87970008648238648230004d800078f1d81d878fb8f0a30a3b8f)) (by decide) (by decide) (by decide +kernel) (verified_append group1003_0 (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro))

def group999_3States : List Position := (readCodes 22 0xe64d64c64f54e54d54c54d62962562f52b52e52a52d52952c52852f42b42e42a42).map (stepNumber 0xffffffffcccccccc nodeState999)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group999_3 : verifiedNodes 0xffffffffcccccccc target 7 group999_3States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 27 [], .cut 27 [1124, 32], .cut 46 [], .cut 222 [], .cut 1 [2049], .cut 66 [1124, 2080], .cut 16 [1091, 2080], .cut 16 [1091, 2080], .cut 66 [1124, 2080], .cut 66 [1124, 2080], .cut 1 [1], .cut 66 [1124, 2080], .cut 45 [], .cut 56 [1028], .cut 45 [], .cut 24 [1124, 2080], .cut 24 [1124, 2080], .cut 25 [1124, 2080], .cut 24 [1124, 2080], .cut 26 [1124, 2080], .cut 27 [1124, 32], .cut 195 [2052]] (by decide +kernel)

def nodeState1004 : Position := ([0xcccccccc, 0xffff0000cccc, 0xaaaaaa00888888, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x3333333300000000, 0x5050505040404040, 0x5555555544444444], 5787213826776645696, 1085102592520621068, 6148914690950186052, 3)

def group1004_0States : List Position := (readCodes 3 0x363063162).map (stepNumber 0xffffffffcccccccc nodeState1004)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group1004_0 : verifiedNodes 0xffffffffcccccccc target 6 group1004_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 45 [3136], .cut 8 [1124, 2080], .cut 106 [1091]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound1004 : excluded 0xffffffffcccccccc target 7 nodeState1004 :=
  joinSelected (ps := (group1004_0States ++ [])) (codes := (readCodes 23 0x7a086469c82369c8239279278230870007977970000001d878f78f1d80a3b8fb8f0a3)) (by decide) (by decide) (by decide +kernel) (verified_append group1004_0 (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro))

def group999_4States : List Position := (readCodes 4 0xf65e65d65c65).map (stepNumber 0xffffffffcccccccc nodeState999)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group999_4 : verifiedNodes 0xffffffffcccccccc target 7 group999_4States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 64 [1124, 2080], .cut 66 [1124, 2080], .cut 64 [1124, 2080], .cut 64 [1124, 2080]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound999 : excluded 0xffffffffcccccccc target 8 nodeState999 :=
  joinSelected (ps := (group999_0States ++ ([nodeState1000] ++ (group999_1States ++ ([nodeState1001] ++ (group999_2States ++ ([nodeState1003] ++ (group999_3States ++ ([nodeState1004] ++ (group999_4States ++ [])))))))))) (codes := (readCodes 132 0x864e3a86400082369c69c000823e3a82300086469c69c0004d869c4d80000877a008700008769c0870004d87a04d80000878230870008669278660008668238230000879270870000000001c70000008648640000008238230000008648640000008238230000004d84d80000000870870000004d84d80000000870870000000004dc00000079779700000000000000000079779700078f00078f0001d80001d80001d80001d800078f00078f000b8f000b8f0000e40000e40000e40000e4000b8f000b8f)) (by decide) (by decide) (by decide +kernel) (verified_append group999_0 (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState1000] from ⟨nodeBound1000, True.intro⟩) (verified_append group999_1 (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState1001] from ⟨nodeBound1001, True.intro⟩) (verified_append group999_2 (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState1003] from ⟨nodeBound1003, True.intro⟩) (verified_append group999_3 (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState1004] from ⟨nodeBound1004, True.intro⟩) (verified_append group999_4 (show verifiedNodes 0xffffffffcccccccc target 7 [] from True.intro))))))))))

def group989_4States : List Position := (readCodes 10 0xe64d64c64f54e54d54c54f63b63e63).map (stepNumber 0xffffffffcccccccc nodeState989)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group989_4 : verifiedNodes 0xffffffffcccccccc target 8 group989_4States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 43 [], .cut 34 [], .cut 34 [1124], .cut 24 [1124], .cut 24 [1124], .cut 25 [1124], .cut 24 [1124], .cut 26 [1124], .cut 27 [1124], .cut 89 []] (by decide +kernel)

def nodeState1005 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xffffff00cccccc, 0xf0f0f0f0c0c0c0c, 0x3333333300000000, 0x5050505040404040, 0x5555555544444444], 5787213826776645696, 1085102592520621068, 6148914690950186052, 3)

def group1005_0States : List Position := (readCodes 2 0x560460).map (stepNumber 0xffffffffcccccccc nodeState1005)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group1005_0 : verifiedNodes 0xffffffffcccccccc target 7 group1005_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 62 [1124], .cut 120 [1124]] (by decide +kernel)

end Rowsffffffffcccccccch11

end SixInput128114
