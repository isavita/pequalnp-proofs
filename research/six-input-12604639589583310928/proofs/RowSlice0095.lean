import RowSlice0094

namespace SixInput128114
open SynthesisBounds TableRestriction

namespace Rows5f5f5f5f4c4c4c4ch9
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group13_1 : verifiedNodes 0x5f5f5f5f4c4c4c4c target 5 group13_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 10 [], .cut 3 [1060], .cut 10 [], .cut 1 [2084], .cut 10 [], .cut 10 [], .cut 10 [], .cut 1 [], .cut 1 []] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound13 : excluded 0x5f5f5f5f4c4c4c4c target 6 nodeState13 :=
  joinSelected (ps := (group13_0States ++ ([nodeState14] ++ ([nodeState15] ++ (group13_1States ++ []))))) (codes := (readCodes 153 0xa3b8f9079279079070a39070009279270000a30a30879270870870a3087000927927000000bab0000e40e369c0a369c69c0e469c0000a30a30000000000000000c7ba70a30a37972ab7977970a3797ba72ab2a3ba7907907797b0fb07797907907ba7b0f90f7970870874dc28f08f4dc08708779728f2877970007974dc69c4dc4dc00049c79769c7970000a30a378f4b378f78f0a378f0004b34a300090790778fd17d0778f907907000d1791778f0870872dc4970972dc08708778f49748778f00078f2dc69c2dc2dc00029c78f69c78f78fba7787000797787000ba7ba778f79778f)) (by decide) (by decide) (by decide +kernel) (verified_append group13_0 (verified_append (show verifiedNodes 0x5f5f5f5f4c4c4c4c target 5 [nodeState14] from ⟨nodeBound14, True.intro⟩) (verified_append (show verifiedNodes 0x5f5f5f5f4c4c4c4c target 5 [nodeState15] from ⟨nodeBound15, True.intro⟩) (verified_append group13_1 (show verifiedNodes 0x5f5f5f5f4c4c4c4c target 5 [] from True.intro)))))

def group12_1States : List Position := (readCodes 22 0xb43743752652552452732532b51751351651551851451051731531a21921960560).map (stepNumber 0x5f5f5f5f4c4c4c4c nodeState12)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group12_1 : verifiedNodes 0x5f5f5f5f4c4c4c4c target 6 group12_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 10 [], .cut 1 [1060], .cut 2 [1059], .cut 2 [1059], .cut 11 [3108], .cut 4 [1060], .cut 0 [], .cut 0 [], .cut 10 [], .cut 1 [], .cut 1 [1060], .cut 1 [], .cut 1 [], .cut 1 [1060], .cut 2 [1059], .cut 2 [1059], .cut 2 [], .cut 2 [1059], .cut 2 [], .cut 2 [1059], .cut 5 [1028], .cut 5 [1028]] (by decide +kernel)

def nodeState16 : Position := ([0x4c4c4c4c, 0x5f5f00004c4c, 0x5f005f004c004c, 0x505050544444444, 0xf0f0f0f0c0c0c0c, 0x1313131300000000], 361700865251492932, 723401728347080712, 1085102593598573644, 3)

def group16_0States : List Position := (readCodes 6 0xb43843732532731531).map (stepNumber 0x5f5f5f5f4c4c4c4c nodeState16)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group16_0 : verifiedNodes 0x5f5f5f5f4c4c4c4c target 5 group16_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 1 [3], .cut 1 [2051], .cut 2 [1059, 3073], .cut 2 [1059, 3073], .cut 1 [3104], .cut 1 []] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound16 : excluded 0x5f5f5f5f4c4c4c4c target 6 nodeState16 :=
  joinSelected (ps := (group16_0States ++ [])) (codes := (readCodes 72 0x87823087f3a927867f3a82382308792708769c82369ce3a864824e3a82382369c86469c00008708769cbac69c69c087087000bac0c74dc00049c79769c7977970007974dc69c4dc2dc00029c78f69c78f78f00078f2dc69c2dc0e469cb8f0a3e3ab8f0a369c69c0e4e3a0e3)) (by decide) (by decide) (by decide +kernel) (verified_append group16_0 (show verifiedNodes 0x5f5f5f5f4c4c4c4c target 5 [] from True.intro))

def nodeState17 : Position := ([0x4c4c4c4c, 0x5f5f00004c4c, 0x5f005f004c004c, 0x505050544444444, 0xa0a0a0a08080808, 0xf0f0f0f0c0c0c0c, 0x1313131300000000], 361700865251492932, 723401728347080712, 1085102593598573644, 3)

def group17_0States : List Position := (readCodes 1 0x53).map (stepNumber 0x5f5f5f5f4c4c4c4c nodeState17)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group17_0 : verifiedNodes 0x5f5f5f5f4c4c4c4c target 5 group17_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 1 [3104]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound17 : excluded 0x5f5f5f5f4c4c4c4c target 6 nodeState17 :=
  joinSelected (ps := (group17_0States ++ [])) (codes := (readCodes 28 0x87927823087864823864823823864823864bab08700069c4dc7977974dc2dc78f78f2dcb8fb8f0a30e4)) (by decide) (by decide) (by decide +kernel) (verified_append group17_0 (show verifiedNodes 0x5f5f5f5f4c4c4c4c target 5 [] from True.intro))

def group12_2States : List Position := (readCodes 9 0xb65a65965865a64964b54754b53).map (stepNumber 0x5f5f5f5f4c4c4c4c nodeState12)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group12_2 : verifiedNodes 0x5f5f5f5f4c4c4c4c target 6 group12_2States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 10 [], .cut 1 [2084], .cut 10 [], .cut 1 [1060], .cut 1 [1060], .cut 1 [], .cut 1 [1060], .cut 1 [1060], .cut 1 []] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound12 : excluded 0x5f5f5f5f4c4c4c4c target 7 nodeState12 :=
  joinSelected (ps := (group12_0States ++ ([nodeState13] ++ (group12_1States ++ ([nodeState16] ++ ([nodeState17] ++ (group12_2States ++ []))))))) (codes := (readCodes 165 0x823823000927927000823823000927927087823087000927927000823823087927087000000bab69c86469ce3a823823e3a86482469c82369c0000000000000000c7797823797c7aa2b82bc7a823823797a2b797ba7000ba7797000797797000797ba7000ba77970870874dc28f08f4dc08708779728f2877970007974dc69c4dc4dc00049c79769c79778f82378fa7ac33833a7a82382378fc3378f00000000078f00078f78f00078f00000000078f0870872dc4970972dc08708778f49748778f00078f2dc69c2dc2dc00029c78f69c78f78fba7787000797787000ba7ba778f79778f000000000000000b8f0000870870a30000a3)) (by decide) (by decide) (by decide +kernel) (verified_append group12_0 (verified_append (show verifiedNodes 0x5f5f5f5f4c4c4c4c target 6 [nodeState13] from ⟨nodeBound13, True.intro⟩) (verified_append group12_1 (verified_append (show verifiedNodes 0x5f5f5f5f4c4c4c4c target 6 [nodeState16] from ⟨nodeBound16, True.intro⟩) (verified_append (show verifiedNodes 0x5f5f5f5f4c4c4c4c target 6 [nodeState17] from ⟨nodeBound17, True.intro⟩) (verified_append group12_2 (show verifiedNodes 0x5f5f5f5f4c4c4c4c target 6 [] from True.intro)))))))

def nodeState18 : Position := ([0x40404040, 0x4c4c4c4c, 0x5f5f00004c4c, 0x5f005f004c004c, 0xa0a0a0a08080808, 0xf0f0f0f0c0c0c0c, 0x1313131300000000], 1077952576, 1280068684, 1085102592520621068, 2)

def group18_0States : List Position := (readCodes 15 0x950550940540140b30a30930830b20a20920820b10710).map (stepNumber 0x5f5f5f5f4c4c4c4c nodeState18)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group18_0 : verifiedNodes 0x5f5f5f5f4c4c4c4c target 6 group18_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 8 [], .cut 1 [36], .cut 0 [], .cut 1 [35], .cut 1 [2083], .cut 0 [], .cut 2 [], .cut 2 [2083], .cut 2 [2083], .cut 2 [], .cut 12 [], .cut 8 [], .cut 12 [], .cut 10 [], .cut 1 [1060]] (by decide +kernel)

def nodeState19 : Position := ([0x4c4c4c4c, 0x5f5f00004c4c, 0x5f005f004c004c, 0xa0a0a0a08080808, 0xf0f0f0f0c0c0c0c, 0x1313131340404040], 1374463284681392192, 1077952576, 1374463283603439616, 1)

def group19_0States : List Position := (readCodes 16 0xa54954b43743742542732532731531a21921750550740540).map (stepNumber 0x5f5f5f5f4c4c4c4c nodeState19)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group19_0 : verifiedNodes 0x5f5f5f5f4c4c4c4c target 5 group19_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 10 [], .cut 10 [], .cut 1 [], .cut 1 [], .cut 2 [2083], .cut 2 [2083], .cut 11 [36], .cut 4 [2084], .cut 2 [2083], .cut 2 [2083], .cut 2 [2083], .cut 2 [2083], .cut 5 [2052], .cut 5 [2052], .cut 10 [], .cut 1 [2084]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound19 : excluded 0x5f5f5f5f4c4c4c4c target 6 nodeState19 :=
  joinSelected (ps := (group19_0States ++ [])) (codes := (readCodes 171 0xbab823823000927827000823087bab92708769c86469ce3a823823e3a86482469c82369c000000bac4dc8234dc797a2b7977978237974dca2b4dc7970007974dcbab4dc4dc0004dc797bab7977970007974dc69c4dc4dc00049c79769c7972dc8232dc78fc3378f78f82378f2dcc332dc78fbab78f2dcfbb2dc2dcbab2dc78ffbb78f78f00078f2dc69c2dc2dc00029c78f69c78f78fba7787000797787000ba7ba778f79778f0a3000b8f9078239079070009070a38230a39070009070a3bab0a30a3000807907bab80790769c9070e4e3a0e30e469c69c907e3a907b0f797b07907ba7907907797907b0fba790fd1778fd07907a7a90790778f907d17a7a917)) (by decide) (by decide) (by decide +kernel) (verified_append group19_0 (show verifiedNodes 0x5f5f5f5f4c4c4c4c target 5 [] from True.intro))

def group18_1States : List Position := (readCodes 3 0x751960560).map (stepNumber 0x5f5f5f5f4c4c4c4c nodeState18)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group18_1 : verifiedNodes 0x5f5f5f5f4c4c4c4c target 6 group18_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 8 [], .cut 1 [2084], .cut 10 []] (by decide +kernel)

def nodeState20 : Position := ([0x40404040, 0x5f5f00004c4c, 0x5f005f004c004c, 0xa0a0a0a08080808, 0xf0f0f0f00000000, 0xf0f0f0f0c0c0c0c, 0x1313131300000000], 1085102592318504960, 1280068684, 1085102592520621068, 3)

def nodeState21 : Position := ([0x5f5f00004c4c, 0x5f005f004c004c, 0xa0a0a0a08080808, 0xf0f0f0f0c0c0c0c, 0xf0f0f0f40404040, 0x1313131300000000], 1085102593396457536, 1077952576, 1085102592318504960, 1)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound21 : excluded 0x5f5f5f5f4c4c4c4c target 5 nodeState21 :=
  joinSelected (ps := []) (codes := (readCodes 57 0xb8f9279079078078078230a70a3b8f08708769c82382469c69cb8f0e3b8ff9c79782b823797b87b87797b8f7974dc4dc7977974dc49c79778f83382378fb8f78f78f2dc78f2dc2dc78f78f2dc29c78f787787ba778f)) (by decide) (by decide) (by decide +kernel) (show verifiedNodes 0x5f5f5f5f4c4c4c4c target 4 [] from True.intro)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound20 : excluded 0x5f5f5f5f4c4c4c4c target 6 nodeState20 :=
  joinSelected (ps := ([nodeState21] ++ [])) (codes := (readCodes 55 0x8239278230a70a39278230a3bab69c82382469cf9c69c0a30e369c79782b8237977974dc4dc7977972a30a37977974dc49c79778f83382378f78f2dc2dc78f78f4a30a378f78f2dc29c78f787787ba778f000)) (by decide) (by decide) (by decide +kernel) (verified_append (show verifiedNodes 0x5f5f5f5f4c4c4c4c target 5 [nodeState21] from ⟨nodeBound21, True.intro⟩) (show verifiedNodes 0x5f5f5f5f4c4c4c4c target 5 [] from True.intro))

end Rows5f5f5f5f4c4c4c4ch9

end SixInput128114
