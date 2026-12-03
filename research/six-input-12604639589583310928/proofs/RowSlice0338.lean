import RowSlice0337

namespace SixInput128114
open SynthesisBounds TableRestriction

namespace Rowsffffffffcccccccch11
def group617_0States : List Position := (readCodes 3 0x250150050).map (stepNumber 0xffffffffcccccccc nodeState617)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group617_0 : verifiedNodes 0xffffffffcccccccc target 6 group617_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 26 [5], .cut 1 [1093], .cut 36 [2112]] (by decide +kernel)

def nodeState618 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0xf0f0f0f4c4c4c4c, 0x33333333c0c0c0c0, 0x5555555544444444], 3689348817116774592, 3233857728, 3689348813882916864, 1)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound618 : excluded 0xffffffffcccccccc target 6 nodeState618 :=
  joinSelected (ps := []) (codes := (readCodes 81 0x82469c82369c1c71c769c92682392782392769c92669c92682392708708786649c7977974dc4dc7977974dcba7797797ba77974dc4dc7971d878f78f1d82dc78f78f2dc1d878f78f1d878f2dc2dc78f7877871d878f69c0a3d18d180a38231e60a39079070a31e61e60a38078077970a37972a378f0a378f4a3)) (by decide) (by decide) (by decide +kernel) (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro)

def group617_1States : List Position := (readCodes 6 0x351051341041370170).map (stepNumber 0xffffffffcccccccc nodeState617)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group617_1 : verifiedNodes 0xffffffffcccccccc target 6 group617_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 27 [1093], .cut 18 [1088], .cut 12 [5, 1120], .cut 12 [5, 1120], .cut 12 [5], .cut 1 [2117, 3174]] (by decide +kernel)

def nodeState619 : Position := ([0xc0c0c0c0, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0xf0f0f0f4c4c4c4c, 0x33333333cccccccc, 0x5555555544444444], 3689348817318890700, 3435973836, 3689348813882916864, 1)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound619 : excluded 0xffffffffcccccccc target 6 nodeState619 :=
  joinSelected (ps := []) (codes := (readCodes 58 0x69c0a369c0e31c71c769c9260a39270a392769c92669c9260a39270a39270e649c7977974dc0a37977972a3ba7797797ba77974dc4dc7971d878f78f1d80a378f78f4a31d878f78f1d878f2dc2dc78f7877871d878f1e8)) (by decide) (by decide) (by decide +kernel) (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound617 : excluded 0xffffffffcccccccc target 7 nodeState617 :=
  joinSelected (ps := (group617_0States ++ ([nodeState618] ++ (group617_1States ++ ([nodeState619] ++ []))))) (codes := (readCodes 95 0x82469c82369c1c71c769c92682392782392769c92669c92682392782392786649c7977974dc79782b823797ba7797797ba77974dc4dc7971d878f78f1d878f83382378f1d878f78f1d878f2dc2dc78f7877871d878f69c0a369c0e30000000a30a30000000a30007970a37972a378f0a378f4a300069c00069c0000000000000877974dc7974dc78f2dc78f2dc1e8)) (by decide) (by decide) (by decide +kernel) (verified_append group617_0 (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState618] from ⟨nodeBound618, True.intro⟩) (verified_append group617_1 (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState619] from ⟨nodeBound619, True.intro⟩) (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro)))))

def group611_2States : List Position := (readCodes 4 0xb50750350a50).map (stepNumber 0xffffffffcccccccc nodeState611)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group611_2 : verifiedNodes 0xffffffffcccccccc target 7 group611_2States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 12 [5], .cut 26 [2117], .cut 12 [5], .cut 26 [2117]] (by decide +kernel)

def nodeState620 : Position := ([0xc0c0c0c0, 0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x3333333344444444, 0x5555555544444444], 3689348815028241476, 1145324612, 3689348813882916864, 1)

def group620_0States : List Position := (readCodes 25 0xa60960560160860b50750350a50950550150850940540b30a30930830b20a20920820b10710).map (stepNumber 0xffffffffcccccccc nodeState620)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group620_0 : verifiedNodes 0xffffffffcccccccc target 6 group620_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 12 [5, 1088], .cut 1 [69, 38, 1120], .cut 6 [133, 38, 1120], .cut 13 [5, 1088], .cut 13 [5, 1088], .cut 6 [3205, 38, 1120], .cut 8 [5, 1088], .cut 68 [5, 1088], .cut 69 [5, 1088], .cut 8 [5, 1088], .cut 65 [5, 1088], .cut 1 [1093, 38, 1120], .cut 26 [5, 1088], .cut 12 [1061], .cut 12 [1061], .cut 27 [2053, 1088], .cut 27 [2053, 1088], .cut 26 [], .cut 26 [2117], .cut 26 [5, 1088], .cut 26 [5, 1088], .cut 27 [2053, 1088], .cut 17 [1056], .cut 27 [2053, 1088], .cut 27 [2053, 1088]] (by decide +kernel)

def group620_1States : List Position := (readCodes 16 0x761a61961561751a51951551151b41741541841b60760360).map (stepNumber 0xffffffffcccccccc nodeState620)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group620_1 : verifiedNodes 0xffffffffcccccccc target 6 group620_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 18 [1056], .cut 18 [2117, 1089], .cut 18 [1056], .cut 12 [5, 1088], .cut 65 [5, 1088], .cut 12 [5, 1088], .cut 12 [5, 1088], .cut 1 [2117, 1094], .cut 1 [2117, 1094], .cut 16 [2084, 37], .cut 35 [2117, 1094], .cut 1 [2117], .cut 36 [2117, 3265, 1120], .cut 36 [2117, 3265, 1120], .cut 35 [2117, 1094], .cut 72 [2117, 1089]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound620 : excluded 0xffffffffcccccccc target 7 nodeState620 :=
  joinSelected (ps := (group620_0States ++ (group620_1States ++ []))) (codes := (readCodes 231 0x8649261c7823bb01c7823926823864bb0863866e3a826bab926826babe3abab866926866bab823823866927866866823823bab9279234dc9264dc797b2e7977979267974dcb2e4dc4dc8234dc797a2b7977978237974dca2b4dc7978667974dcbab4dc4dc8664dc797bab7971d89261d878fd3678f78f92678f1d8d361d81d88231d878fc3378f78f82378f1d8c331d878f86678f2dcc762dc2dc8662dc78fc7678f78fba77871d87977871d8ba71d878f79778f0e40000e40009269260000000e30e49260e30e40000a30008230a30000000000e48238230000000e80e40000e40008668662ec7977970e4ba70e40e47977972ecba72e44f478f78f0e4a7a0e40e478f78f4f4a7a4e40000000000009269260000000000009269260000000000008238230000000000008238230000000870007977970004dc4dc0007977970004dc4dc00078f78f0002dc2dc00078f78f0002dc2dc000000907)) (by decide) (by decide) (by decide +kernel) (verified_append group620_0 (verified_append group620_1 (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro)))

def group611_3States : List Position := (readCodes 8 0x772a72972572b70770960560).map (stepNumber 0xffffffffcccccccc nodeState611)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group611_3 : verifiedNodes 0xffffffffcccccccc target 7 group611_3States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 62 [2117], .cut 16 [2084, 37], .cut 72 [2117], .cut 1 [2117, 3110], .cut 36 [3232, 2150], .cut 36 [3232, 2150], .cut 35 [2117], .cut 72 [2117]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound611 : excluded 0xffffffffcccccccc target 8 nodeState611 :=
  joinSelected (ps := (group611_0States ++ ([nodeState612] ++ (group611_1States ++ ([nodeState617] ++ (group611_2States ++ ([nodeState620] ++ (group611_3States ++ [])))))))) (codes := (readCodes 186 0x864926824823bb0823823926823864bb0863866e3a826bab926826babe3abab866926866bab823823866927866866823823bab9279234dc9264dc797b2e7977979267974dcb2e4dc797823797c7aa2b82bc7a823823797a2b7977978667974dcbab4dc4dc8664dc797bab7971d89261d878fd3678f78f92678f1d8d361d878f82378fa7ac33833a7a82382378fc3378f78f86678f2dcc762dc2dc8662dc78fc7678f78fba77871d87977871d8ba71d878f79778f0e40000e40009269260000000e30000001c70000000000000000000008668660000000000008668660007977970004dc4dc0007977970004dc4dc00078f78f0001d81d800078f78f0001d81d80000000a3000000000000000000000000000000000000)) (by decide) (by decide) (by decide +kernel) (verified_append group611_0 (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState612] from ⟨nodeBound612, True.intro⟩) (verified_append group611_1 (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState617] from ⟨nodeBound617, True.intro⟩) (verified_append group611_2 (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState620] from ⟨nodeBound620, True.intro⟩) (verified_append group611_3 (show verifiedNodes 0xffffffffcccccccc target 7 [] from True.intro))))))))

def group401_8States : List Position := (readCodes 1 0xd61).map (stepNumber 0xffffffffcccccccc nodeState401)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group401_8 : verifiedNodes 0xffffffffcccccccc target 8 group401_8States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 36 [2117]] (by decide +kernel)

def nodeState621 : Position := ([0x88888888, 0xc0c0c0c0, 0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x3333333300000000, 0x5555555544444444], 2290649224, 3435973836, 6148914690950186052, 2)

def group621_0States : List Position := (readCodes 25 0x550150850b40a40940840b30a30930830b20720b10710310a10610210910510110810410010).map (stepNumber 0xffffffffcccccccc nodeState621)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group621_0 : verifiedNodes 0xffffffffcccccccc target 7 group621_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 36 [2112], .cut 36 [2112], .cut 12 [2053], .cut 26 [], .cut 26 [2053], .cut 26 [2117], .cut 36 [64], .cut 36 [64], .cut 12 [], .cut 26 [5], .cut 35 [2117], .cut 12 [5], .cut 35 [2117], .cut 1 [5, 2150], .cut 15 [2117], .cut 0 [2117], .cut 0 [2117], .cut 15 [2117], .cut 8 [2117], .cut 133 [], .cut 35 [2117], .cut 8 [2117], .cut 12 [], .cut 27 [2117], .cut 35 [2117]] (by decide +kernel)

def group621_1States : List Position := (readCodes 5 0xb50750350a50950).map (stepNumber 0xffffffffcccccccc nodeState621)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group621_1 : verifiedNodes 0xffffffffcccccccc target 7 group621_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 27 [2117], .cut 12 [2053], .cut 12 [], .cut 12 [2053], .cut 12 []] (by decide +kernel)

end Rowsffffffffcccccccch11

end SixInput128114
