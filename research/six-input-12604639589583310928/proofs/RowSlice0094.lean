import RowSlice0093

namespace SixInput128114
open SynthesisBounds TableRestriction

namespace Rows5f5f5f5f4c4c4c4ch9
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound7 : excluded 0x5f5f5f5f4c4c4c4c target 5 nodeState7 :=
  joinSelected (ps := (group7_0States ++ ([nodeState8] ++ []))) (codes := (readCodes 51 0xb8f9279079070870870a3927bab0e369c69c0a30007bc7974dc4dc797b87b87797b8f7974dc4dc7977974dc49c79778f2dc2dc78fb8f78f78f00078f2dc2dc78f78f2dc29c78f787787ba778f)) (by decide) (by decide) (by decide +kernel) (verified_append group7_0 (verified_append (show verifiedNodes 0x5f5f5f5f4c4c4c4c target 4 [nodeState8] from ⟨nodeBound8, True.intro⟩) (show verifiedNodes 0x5f5f5f5f4c4c4c4c target 4 [] from True.intro)))

def group6_1States : List Position := (readCodes 20 0xa54954b53853b43743742542732532731531a21921750a50950550740a40).map (stepNumber 0x5f5f5f5f4c4c4c4c nodeState6)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group6_1 : verifiedNodes 0x5f5f5f5f4c4c4c4c target 5 group6_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 8 [], .cut 10 [], .cut 1 [], .cut 1 [36], .cut 8 [], .cut 1 [], .cut 2 [35], .cut 2 [35], .cut 11 [2084], .cut 4 [36], .cut 2 [35], .cut 2 [35], .cut 2 [35], .cut 2 [35], .cut 5 [4], .cut 5 [4], .cut 3 [36], .cut 5 [4], .cut 1 [36], .cut 10 []] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound6 : excluded 0x5f5f5f5f4c4c4c4c target 6 nodeState6 :=
  joinSelected (ps := (group6_0States ++ ([nodeState7] ++ (group6_1States ++ [])))) (codes := (readCodes 171 0xbab823087000927087000823823bab92792300086486369c82369c69c86469c000823823000000bac7978237974dca2b4dc4dc8234dc797a2b7977970007974dcbab4dc4dc0004dc797bab7977970007974dc69c4dc4dc00049c79769c79778f82378f2dcc332dc2dc8232dc78fc3378f78fbab78f2dcfbb2dc2dcbab2dc78ffbb78f78f00078f2dc69c2dc2dc00029c78f69c78f78fba7787000797787000ba7ba778f79778fb8f000b8f0008230a3000000907b8f823907b8f000b8f000babbab0000007bbb8fbabb8fb8f69cb8f000e3ae1c00069c69cb8fe3ab8fb8f797b87000ba7b87000797797b8fba7b8f00078f78fb8fa7ab8fb8f78f78f000a7aa5c)) (by decide) (by decide) (by decide +kernel) (verified_append group6_0 (verified_append (show verifiedNodes 0x5f5f5f5f4c4c4c4c target 5 [nodeState7] from ⟨nodeBound7, True.intro⟩) (verified_append group6_1 (show verifiedNodes 0x5f5f5f5f4c4c4c4c target 5 [] from True.intro))))

def group5_1States : List Position := (readCodes 3 0x551960560).map (stepNumber 0x5f5f5f5f4c4c4c4c nodeState5)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group5_1 : verifiedNodes 0x5f5f5f5f4c4c4c4c target 6 group5_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 8 [], .cut 1 [36], .cut 10 []] (by decide +kernel)

def nodeState9 : Position := ([0xc0c0c0c, 0x5f5f00004c4c, 0x5f005f004c004c, 0xa0a0a0a08080808, 0xf0f0f0f0c0c0c0c, 0xf0f0f0f4c4c4c4c, 0x1313131300000000], 1085102593598573644, 1280068684, 1085102592520621068, 1)

def nodeState10 : Position := ([0x5f5f00004c4c, 0x5f005f004c004c, 0xa0a0a0a08080808, 0xf0f0f0f0c0c0c0c, 0xf0f0f0f40404040, 0x1313131300000000], 1085102593396457536, 202116108, 1085102593598573644, 3)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound10 : excluded 0x5f5f5f5f4c4c4c4c target 5 nodeState10 :=
  joinSelected (ps := []) (codes := (readCodes 57 0xb8f9279079078078078230a70a3b8f08708769c82382469c69cb8f0e3b8ff9c79782b823797b87b87797b8f7974dc4dc7977974dc49c79778f83382378fb8f78f78f2dc78f2dc2dc78f78f2dc29c78f787787ba778f)) (by decide) (by decide) (by decide +kernel) (show verifiedNodes 0x5f5f5f5f4c4c4c4c target 4 [] from True.intro)

def group9_0States : List Position := (readCodes 1 0x51).map (stepNumber 0x5f5f5f5f4c4c4c4c nodeState9)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group9_0 : verifiedNodes 0x5f5f5f5f4c4c4c4c target 5 group9_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 0 [35]] (by decide +kernel)

def nodeState11 : Position := ([0xc0c0c0c, 0x5f5f00004c4c, 0x5f005f004c004c, 0x505050544444444, 0xf0f0f0f0c0c0c0c, 0x1313131300000000], 361700865251492932, 723401728347080712, 1085102593598573644, 3)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound11 : excluded 0x5f5f5f5f4c4c4c4c target 5 nodeState11 :=
  joinSelected (ps := []) (codes := (readCodes 24 0x807807823924b8f824907907b8f69c69cb8fb87b87797b8fb8f78f78f2dc69cb8f69cb8f)) (by decide) (by decide) (by decide +kernel) (show verifiedNodes 0x5f5f5f5f4c4c4c4c target 4 [] from True.intro)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound9 : excluded 0x5f5f5f5f4c4c4c4c target 6 nodeState9 :=
  joinSelected (ps := ([nodeState10] ++ (group9_0States ++ ([nodeState11] ++ [])))) (codes := (readCodes 52 0xb8f927907907807807823927bab69c82382469c0007bc79782b823797b87b87797b8f7974dc4dc7977974dc49c79778f83382378fb8f78f78f00078f2dc2dc78f78f2dc29c78f787787ba778f000)) (by decide) (by decide) (by decide +kernel) (verified_append (show verifiedNodes 0x5f5f5f5f4c4c4c4c target 5 [nodeState10] from ⟨nodeBound10, True.intro⟩) (verified_append group9_0 (verified_append (show verifiedNodes 0x5f5f5f5f4c4c4c4c target 5 [nodeState11] from ⟨nodeBound11, True.intro⟩) (show verifiedNodes 0x5f5f5f5f4c4c4c4c target 5 [] from True.intro))))

def group5_2States : List Position := (readCodes 16 0xa65965b54754753553743543742542a32932961561751a51).map (stepNumber 0x5f5f5f5f4c4c4c4c nodeState5)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group5_2 : verifiedNodes 0x5f5f5f5f4c4c4c4c target 6 group5_2States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 8 [], .cut 10 [], .cut 8 [], .cut 1 [36], .cut 2 [35], .cut 2 [35], .cut 11 [2084], .cut 4 [36], .cut 2 [35], .cut 2 [35], .cut 2 [35], .cut 2 [35], .cut 5 [4], .cut 5 [4], .cut 1 [36], .cut 1 [36]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound5 : excluded 0x5f5f5f5f4c4c4c4c target 7 nodeState5 :=
  joinSelected (ps := (group5_0States ++ ([nodeState6] ++ (group5_1States ++ ([nodeState9] ++ (group5_2States ++ [])))))) (codes := (readCodes 168 0xbab823823000927827000823823bab92792369c86469ce3a823823e3a86482469c82369c000000bac797823797c7aa2b82bc7a823823797a2b7977970007974dcbab4dc4dc0004dc797bab7977970007974dc69c4dc4dc00049c79769c79778f82378fa7ac33833a7a82382378fc3378f78fbab78f2dcfbb2dc2dcbab2dc78ffbb78f78f00078f2dc69c2dc2dc00029c78f69c78f78fba7787000797787000ba7ba778f79778f000000907b8f000b8f000babbab0000007bb00000000000000008700069c69c000e3ae3a00069c69c000e3ae3a0004dc4dc0007977970004dc4dc0007977970002dc2dc00078f78f0002dc2dc00078f78f0000000a3)) (by decide) (by decide) (by decide +kernel) (verified_append group5_0 (verified_append (show verifiedNodes 0x5f5f5f5f4c4c4c4c target 6 [nodeState6] from ⟨nodeBound6, True.intro⟩) (verified_append group5_1 (verified_append (show verifiedNodes 0x5f5f5f5f4c4c4c4c target 6 [nodeState9] from ⟨nodeBound9, True.intro⟩) (verified_append group5_2 (show verifiedNodes 0x5f5f5f5f4c4c4c4c target 6 [] from True.intro))))))

def nodeState12 : Position := ([0x4c4c4c4c, 0x5f5f00004c4c, 0x5f005f004c004c, 0xa0a0a0a08080808, 0xf0f0f0f0c0c0c0c, 0xf0f0f0f4c4c4c4c, 0x1313131300000000], 1085102593598573644, 1280068684, 1085102592520621068, 1)

def group12_0States : List Position := (readCodes 4 0xb50750b40640).map (stepNumber 0x5f5f5f5f4c4c4c4c nodeState12)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group12_0 : verifiedNodes 0x5f5f5f5f4c4c4c4c target 6 group12_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 10 [], .cut 10 [], .cut 1 [3108], .cut 10 []] (by decide +kernel)

def nodeState13 : Position := ([0x5f5f00004c4c, 0x5f005f004c004c, 0xa0a0a0a08080808, 0xf0f0f0f0c0c0c0c, 0xf0f0f0f4c4c4c4c, 0x131313134c4c4c4c], 1374463284883508300, 1280068684, 1374463283603439616, 1)

def group13_0States : List Position := (readCodes 12 0xb32732721521b50850b40840720520a10910).map (stepNumber 0x5f5f5f5f4c4c4c4c nodeState13)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group13_0 : verifiedNodes 0x5f5f5f5f4c4c4c4c target 5 group13_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 2 [1059], .cut 2 [1059], .cut 11 [3108], .cut 4 [1060], .cut 10 [], .cut 1 [1060], .cut 10 [], .cut 1 [1060], .cut 2 [1059], .cut 2 [1059], .cut 5 [1028], .cut 5 [1028]] (by decide +kernel)

def nodeState14 : Position := ([0x5f5f00004c4c, 0x5f005f004c004c, 0x505050544444444, 0xf0f0f0f0c0c0c0c, 0x131313134c4c4c4c], 361700865251492932, 723401728347080712, 1085102593598573644, 3)

def group14_0States : List Position := (readCodes 2 0xb42842).map (stepNumber 0x5f5f5f5f4c4c4c4c nodeState14)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group14_0 : verifiedNodes 0x5f5f5f5f4c4c4c4c target 4 group14_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 1 [2052], .cut 1 [4]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound14 : excluded 0x5f5f5f5f4c4c4c4c target 5 nodeState14 :=
  joinSelected (ps := (group14_0States ++ [])) (codes := (readCodes 60 0xbac0a3f9c0879270870870a3087bac9279240000a3b8f9070e49079070a39070000e40e390708708769cf1c69c69c087087907f1c0c74dc907907797b0fb077979079074dcb0f90f2dc90790778fd17d0778f9079072dcd17917)) (by decide) (by decide) (by decide +kernel) (verified_append group14_0 (show verifiedNodes 0x5f5f5f5f4c4c4c4c target 4 [] from True.intro))

def nodeState15 : Position := ([0x5f5f00004c4c, 0x5f005f004c004c, 0x505050544444444, 0xa0a0a0a08080808, 0xf0f0f0f0c0c0c0c, 0x131313134c4c4c4c], 361700865251492932, 723401728347080712, 1085102593598573644, 3)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound15 : excluded 0x5f5f5f5f4c4c4c4c target 5 nodeState15 :=
  joinSelected (ps := []) (codes := (readCodes 24 0xa30870879270e40a30e40a3b8f9079070e4bab08790769c907b0790790f907d07907917)) (by decide) (by decide) (by decide +kernel) (show verifiedNodes 0x5f5f5f5f4c4c4c4c target 4 [] from True.intro)

def group13_1States : List Position := (readCodes 9 0xb54854b53853b43743b52852b42).map (stepNumber 0x5f5f5f5f4c4c4c4c nodeState13)

end Rows5f5f5f5f4c4c4c4ch9

end SixInput128114
