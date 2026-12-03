import RowSlice0326

namespace SixInput128114
open SynthesisBounds TableRestriction

namespace Rowsffffffffcccccccch11
def group555_0States : List Position := (readCodes 3 0x250150050).map (stepNumber 0xffffffffcccccccc nodeState555)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group555_0 : verifiedNodes 0xffffffffcccccccc target 6 group555_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 1 [2117, 32], .cut 1 [1093], .cut 36 [2112]] (by decide +kernel)

def nodeState556 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0xf0f0f0f4c4c4c4c, 0x33333333c0c0c0c0, 0x5555555544444444], 3689348817116774592, 3233857728, 3689348813882916864, 1)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound556 : excluded 0xffffffffcccccccc target 6 nodeState556 :=
  joinSelected (ps := []) (codes := (readCodes 81 0x82469c82369c1c71c769c92682392782392769c92669c92682392708708786649c7977974dc4dc7977974dcba7797797ba77974dc4dc7971d878f78f1d82dc78f78f2dc1d878f78f1d878f2dc2dc78f7877871d878f69c0a3d18d180a38231e60a39079070a31e61e60a38078077970a37972a378f0a378f4a3)) (by decide) (by decide) (by decide +kernel) (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro)

def group555_1States : List Position := (readCodes 6 0x351051341041370170).map (stepNumber 0xffffffffcccccccc nodeState555)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group555_1 : verifiedNodes 0xffffffffcccccccc target 6 group555_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 27 [1093], .cut 18 [1088], .cut 12 [5, 1120], .cut 12 [5, 1120], .cut 12 [5], .cut 1 [2117, 3174]] (by decide +kernel)

def nodeState557 : Position := ([0xc0c0c0c0, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0xf0f0f0f4c4c4c4c, 0x33333333cccccccc, 0x5555555544444444], 3689348817318890700, 3435973836, 3689348813882916864, 1)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound557 : excluded 0xffffffffcccccccc target 6 nodeState557 :=
  joinSelected (ps := []) (codes := (readCodes 58 0x69c0a369c0e31c71c769c9260a39270a392769c92669c9260a39270a39270e649c7977974dc0a37977972a3ba7797797ba77974dc4dc7971d878f78f1d80a378f78f4a31d878f78f1d878f2dc2dc78f7877871d878f1e8)) (by decide) (by decide) (by decide +kernel) (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound555 : excluded 0xffffffffcccccccc target 7 nodeState555 :=
  joinSelected (ps := (group555_0States ++ ([nodeState556] ++ (group555_1States ++ ([nodeState557] ++ []))))) (codes := (readCodes 95 0x82469c82369c1c71c769c92682392782392769c92669c92682392782392786649c7977974dc79782b823797ba7797797ba77974dc4dc7971d878f78f1d878f83382378f1d878f78f1d878f2dc2dc78f7877871d878f69c0a369c0e30000000a30a30000000a30007970a37972a378f0a378f4a300069c00069c0000000000000877974dc7974dc78f2dc78f2dc1e8)) (by decide) (by decide) (by decide +kernel) (verified_append group555_0 (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState556] from ⟨nodeBound556, True.intro⟩) (verified_append group555_1 (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState557] from ⟨nodeBound557, True.intro⟩) (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro)))))

def nodeState558 : Position := ([0xc0c0c0c0, 0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x3333333340404040, 0x5555555544444444], 3689348814960869440, 1077952576, 3689348813882916864, 1)

def group558_0States : List Position := (readCodes 2 0xb10710).map (stepNumber 0xffffffffcccccccc nodeState558)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group558_0 : verifiedNodes 0xffffffffcccccccc target 6 group558_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 12 [5, 1088], .cut 12 [5, 1088]] (by decide +kernel)

def nodeState559 : Position := ([0xc0c0, 0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x3333333340404040, 0x5555555544444444], 49344, 3233857728, 281470681795788, 0)

def group559_0States : List Position := (readCodes 7 0x360160350150140330130).map (stepNumber 0xffffffffcccccccc nodeState559)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group559_0 : verifiedNodes 0xffffffffcccccccc target 5 group559_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 4 [2117, 32, 1120], .cut 3 [2117, 32, 1120], .cut 17 [2178, 1089], .cut 27 [2117, 1088], .cut 34 [], .cut 27 [2117, 1088], .cut 33 [2117, 32, 1120]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound559 : excluded 0xffffffffcccccccc target 6 nodeState559 :=
  joinSelected (ps := (group559_0States ++ [])) (codes := (readCodes 75 0x1c71c782369c49849869c4d84d886649749749c7977974dc4dc7977974dc7974dc4d879729c29c9262dc2dc8338232dc0d80d82dc4d80dc797ba779769cd17d17fa00a3d17d170a3d170a3c17c17797d177972a3d170a391791700069c00069c00082300082300000079700079778f907)) (by decide) (by decide) (by decide +kernel) (verified_append group559_0 (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro))

def nodeState560 : Position := ([0xcccccccc, 0xffff0000cccc, 0xffffc0c0cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x3333333340404040, 0x5555555544444444], 281473915604172, 3233857728, 281470681795788, 1)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound560 : excluded 0xffffffffcccccccc target 6 nodeState560 :=
  joinSelected (ps := []) (codes := (readCodes 81 0x1c71c782369c69c82669c86682386608708749c7977974dc4dc7977974dc7974dc4dc79792669c92669c823c33823c33866c764d84d87974dc7974dc1d878f78f1d81d878f78f1d878f0d886678f7877871d878f2dc69c9079070e3b8f9079070a39070a3807807b0790790790fd179079074b378f907907917)) (by decide) (by decide) (by decide +kernel) (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro)

def group558_1States : List Position := (readCodes 25 0x841b60760360a60960560160860b50750350a50950550150850940540b30a30930830b20a20).map (stepNumber 0xffffffffcccccccc nodeState558)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group558_1 : verifiedNodes 0xffffffffcccccccc target 6 group558_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 13 [69, 32, 1120], .cut 70 [2, 1088], .cut 8 [2117, 32, 1120], .cut 142 [], .cut 136 [2117], .cut 162 [2117, 32, 1120], .cut 65 [2, 1088], .cut 65 [2, 1088], .cut 1 [2117, 32, 1120], .cut 16 [2084], .cut 16 [2084], .cut 16 [2084, 32], .cut 27 [2117, 1088], .cut 1 [], .cut 1 [2117], .cut 1 [2117, 32, 1120], .cut 1 [2117, 32, 1120], .cut 27 [2117, 1088], .cut 27 [2117, 1088], .cut 27 [2117, 1088], .cut 27 [2117, 1088], .cut 18 [1056], .cut 18 [2117, 1089], .cut 18 [1056], .cut 12 [5, 1088]] (by decide +kernel)

def group558_2States : List Position := (readCodes 8 0x751a51951551151b41741541).map (stepNumber 0xffffffffcccccccc nodeState558)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group558_2 : verifiedNodes 0xffffffffcccccccc target 6 group558_2States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 65 [2, 1088], .cut 12 [5, 1088], .cut 12 [5, 1088], .cut 1 [2117, 1094], .cut 1 [2117, 1094], .cut 16 [2084, 32], .cut 62 [2117], .cut 1 [2117]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound558 : excluded 0xffffffffcccccccc target 7 nodeState558 :=
  joinSelected (ps := (group558_0States ++ ([nodeState559] ++ ([nodeState560] ++ (group558_1States ++ (group558_2States ++ [])))))) (codes := (readCodes 231 0x8649261c782369c1c782392682386469c69c86669c69cbab926826bab69c69c866926866bab823823866927866866823823bab9279234dc92649c79769c7977979267974dc69c4dc4dc8234dc797a2b7977978237974dca2b4dc7978667974dcbab4dc4dc8664dc797bab7971d89261d878f69c78f78f92678f1d869c1d81d88231d878fc3378f78f82378f1d8c331d878f86678f2dcc762dc2dc8662dc78fc7678f78fba77871d87977871d8ba71d878f79778f0e469c69c0a39260a30a369c69c0e49260e30a30000a30008238230000000000a38230a30000000a70a30000a30008668662ab7977970a3ba70a30a37977972abba72a34b378f78f0a3a7a0a30a378f78f4b3a7a4a300000000000069c69c00000000000069c69c0000000000008238230000000000008238230000004d80007977970004dc4dc0007977970004dc4dc00078f78f0002dc2dc00078f78f0002dc2dc000000907)) (by decide) (by decide) (by decide +kernel) (verified_append group558_0 (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState559] from ⟨nodeBound559, True.intro⟩) (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState560] from ⟨nodeBound560, True.intro⟩) (verified_append group558_1 (verified_append group558_2 (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro))))))

def group549_2States : List Position := (readCodes 15 0xb52752552852b71771371a71971571171b70770960560).map (stepNumber 0xffffffffcccccccc nodeState549)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group549_2 : verifiedNodes 0xffffffffcccccccc target 7 group549_2States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 62 [2117], .cut 16 [2084, 32], .cut 18 [2117], .cut 12 [3077], .cut 27 [2117], .cut 27 [2117], .cut 27 [2117], .cut 27 [2117], .cut 18 [], .cut 18 [2117], .cut 18 [], .cut 12 [5], .cut 65 [2], .cut 12 [5], .cut 12 [5]] (by decide +kernel)

def nodeState561 : Position := ([0x40404040, 0xc0c0c0c0, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x33333333cccccccc, 0x5555555544444444], 3689348817318890700, 3435973836, 3689348813882916864, 1)

def nodeState562 : Position := ([0xc0c0c0c0, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x333333338c8c8c8c, 0x5555555544444444], 3689348816240938124, 1077952576, 3689348817318890700, 3)

def nodeState563 : Position := ([0xc0c0, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x333333338c8c8c8c, 0x5555555544444444], 49344, 3233857728, 281470681795788, 0)

def group563_0States : List Position := (readCodes 1 0x130).map (stepNumber 0xffffffffcccccccc nodeState563)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group563_0 : verifiedNodes 0xffffffffcccccccc target 4 group563_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 17 [2178, 1094, 3074]] (by decide +kernel)

end Rowsffffffffcccccccch11

end SixInput128114
