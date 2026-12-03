import RowSlice0332

namespace SixInput128114
open SynthesisBounds TableRestriction

namespace Rowsffffffffcccccccch11
def group571_6States : List Position := (readCodes 6 0xd53c53f43e43d43c43).map (stepNumber 0xffffffffcccccccc nodeState571)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group571_6 : verifiedNodes 0xffffffffcccccccc target 7 group571_6States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 29 [2113], .cut 65 [1061], .cut 116 [1061], .cut 24 [2117, 1094], .cut 26 [2117, 1094], .cut 27 [2117, 1094]] (by decide +kernel)

def nodeState590 : Position := ([0xc0c0c0c0, 0xffff0000cccc, 0xff00ff00cc00cc, 0xa0a0a0a08080808, 0xf0f0f0f0c0c0c0c, 0x33333333cccccccc, 0x5555555544444444], 723401728347080712, 1085102592520621068, 6148914690950186052, 2)

def group590_0States : List Position := (readCodes 21 0xb64764963563b53a53953853b43743732632532432731631531431930530130).map (stepNumber 0xffffffffcccccccc nodeState590)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group590_0 : verifiedNodes 0xffffffffcccccccc target 6 group590_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 26 [1093, 1094], .cut 17 [1061], .cut 26 [1093, 1094], .cut 6 [2117, 1094], .cut 170 [69, 1094], .cut 6 [2117, 1094], .cut 6 [2117, 2083, 1127], .cut 56 [2117, 1094], .cut 171 [2116, 1093], .cut 56 [2117, 1094], .cut 46 [2117, 1094], .cut 26 [2117, 1094], .cut 1 [2117, 35, 1127], .cut 46 [2117, 1094], .cut 36 [2117, 1094], .cut 36 [2117, 1094], .cut 17 [1061], .cut 27 [2117, 1094], .cut 1 [2117, 1094, 1092], .cut 26 [2117, 1094], .cut 26 [2117, 1094]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound590 : excluded 0xffffffffcccccccc target 7 nodeState590 :=
  joinSelected (ps := (group590_0States ++ [])) (codes := (readCodes 60 0xe41c71c70a3bb00a30a31c71c70e4bb00e40000000a600000069c0000e40e40000a30a30000e40e40000a30a30000000e67970007974dc0004dc4dc0004dc79700079778f00078f2dc0002dc2dc0002dc78f00078f000000000)) (by decide) (by decide) (by decide +kernel) (verified_append group590_0 (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro))

def nodeState591 : Position := ([0xc0c0c0c0, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x33333333cccccccc, 0x5050505040404040, 0x5555555544444444], 5787213826776645696, 1085102592520621068, 6148914690950186052, 3)

def group591_0States : List Position := (readCodes 22 0xb65765664464754654554454953553752652552452751651551451750650550450).map (stepNumber 0xffffffffcccccccc nodeState591)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group591_0 : verifiedNodes 0xffffffffcccccccc target 6 group591_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 12 [5, 1094], .cut 36 [2117, 1094], .cut 12 [2053, 1094], .cut 72 [2117, 1094], .cut 6 [2117, 37, 1127], .cut 34 [2117, 1094], .cut 6 [2117, 2085, 1127], .cut 34 [2117, 1094], .cut 8 [2117, 1094], .cut 77 [2117, 1094], .cut 8 [2117, 1094], .cut 55 [69, 1094], .cut 1 [2117, 1094, 1092], .cut 27 [2117, 1094], .cut 17 [1061], .cut 65 [1061], .cut 29 [2113, 3107], .cut 72 [2117, 1094], .cut 17 [1061], .cut 29 [2113, 3107], .cut 26 [2117, 1094], .cut 1 [2117, 35, 1127]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound591 : excluded 0xffffffffcccccccc target 7 nodeState591 :=
  joinSelected (ps := (group591_0States ++ [])) (codes := (readCodes 66 0x1c70e469c69c0a30000a30a369c69c0e40000e30a30000a39270009279270009270a30000a3000000bab4dc0004dc7970007977970007974dc0004dc1d80001d878f00078f78f00078f1d80001d81e60001e69070009079070009071e60001e6)) (by decide) (by decide) (by decide +kernel) (verified_append group591_0 (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro))

def group571_7States : List Position := (readCodes 4 0xf54e54d54c54).map (stepNumber 0xffffffffcccccccc nodeState571)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group571_7 : verifiedNodes 0xffffffffcccccccc target 7 group571_7States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 29 [2113], .cut 36 [2117, 1094], .cut 29 [2113], .cut 28 [1061]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound571 : excluded 0xffffffffcccccccc target 8 nodeState571 :=
  joinSelected (ps := (group571_0States ++ ([nodeState572] ++ (group571_1States ++ ([nodeState577] ++ (group571_2States ++ ([nodeState582] ++ (group571_3States ++ ([nodeState583] ++ (group571_4States ++ ([nodeState585] ++ (group571_5States ++ ([nodeState588] ++ (group571_6States ++ ([nodeState590] ++ ([nodeState591] ++ (group571_7States ++ []))))))))))))))))) (codes := (readCodes 164 0xe41c71c70000a3bb00a30000a31c71c70000e4bb00e30000e669c69c000bab1c71c7000bab69c69c0000e61c71c7000bab0a30a30000e69270e60000e60a30a3000bab9279230004dc1c71c70007973cf3c70007971c71c70004dc3cf1cf000ba70a30a30007972ab7970007970a3797000ba72ab2a30007970e67970004dcbab4dc0004dc0e64dc000797bab7970001d81c71c700078f69c78f00078f1c71c70001d869c1d70000000a30a300078f4b378f00078f0a378f0000004b34a300078f0e678f0002dc4f62dc0002dc0e62dc00078f4f678f00078fba77870001d87977870001d8ba71d800078f79778f000000000b8f)) (by decide) (by decide) (by decide +kernel) (verified_append group571_0 (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState572] from ⟨nodeBound572, True.intro⟩) (verified_append group571_1 (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState577] from ⟨nodeBound577, True.intro⟩) (verified_append group571_2 (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState582] from ⟨nodeBound582, True.intro⟩) (verified_append group571_3 (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState583] from ⟨nodeBound583, True.intro⟩) (verified_append group571_4 (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState585] from ⟨nodeBound585, True.intro⟩) (verified_append group571_5 (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState588] from ⟨nodeBound588, True.intro⟩) (verified_append group571_6 (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState590] from ⟨nodeBound590, True.intro⟩) (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState591] from ⟨nodeBound591, True.intro⟩) (verified_append group571_7 (show verifiedNodes 0xffffffffcccccccc target 7 [] from True.intro)))))))))))))))))

def nodeState592 : Position := ([0xc0c0c0c0, 0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x33333333cccccccc, 0x5555555544444444], 3689348817318890700, 3435973836, 3689348813882916864, 1)

def group592_0States : List Position := (readCodes 7 0xf51b51751f50b50750350).map (stepNumber 0xffffffffcccccccc nodeState592)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group592_0 : verifiedNodes 0xffffffffcccccccc target 7 group592_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 16 [36], .cut 12 [], .cut 16 [36], .cut 12 [1061], .cut 1 [2117], .cut 1 [2117, 1094], .cut 1 [2117, 1094]] (by decide +kernel)

def nodeState593 : Position := ([0x44444444, 0xc0c0c0c0, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x33333333cccccccc, 0x5555555544444444], 1145324612, 3435973836, 6148914690950186052, 0)

def group593_0States : List Position := (readCodes 16 0x840b30a30930830b20a20920820b10710a10910510110810).map (stepNumber 0xffffffffcccccccc nodeState593)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group593_0 : verifiedNodes 0xffffffffcccccccc target 6 group593_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 12 [5, 1094], .cut 26 [2117, 1094], .cut 12 [5, 1094], .cut 26 [2117, 1094], .cut 26 [2117, 1094], .cut 27 [2053, 1094], .cut 12 [2053, 1094], .cut 33 [2117, 1094], .cut 34 [2117, 1094], .cut 34 [2117, 1094], .cut 33 [2117, 1094], .cut 8 [2117, 1094], .cut 133 [1061], .cut 69 [2117, 1094], .cut 8 [2117, 1094], .cut 26 [2117, 1094]] (by decide +kernel)

def nodeState594 : Position := ([0xc0c0c0c0, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f4c4c4c4c, 0x33333333cccccccc, 0x5555555544444444], 1085102593598573644, 1145324612, 1085102592520621068, 1)

def group594_0States : List Position := (readCodes 8 0xb41841750550b40740730530).map (stepNumber 0xffffffffcccccccc nodeState594)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group594_0 : verifiedNodes 0xffffffffcccccccc target 5 group594_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 1 [2117, 1126, 1127], .cut 1 [2117, 1094], .cut 12 [5, 1120], .cut 16 [4, 1088, 102], .cut 27 [2117, 1126, 1127], .cut 18 [2117, 1121, 1127], .cut 67 [2050, 1094], .cut 20 [2050, 1094]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound594 : excluded 0xffffffffcccccccc target 6 nodeState594 :=
  joinSelected (ps := (group594_0States ++ [])) (codes := (readCodes 171 0xe469c69c0a3bb00a30a369c69c0e4bb00e30e669c1c7bab9261c7bab69c69c0e6926f1cbab0a30a30e69270e60e60a30a3bab9279234dc92649c79769c7977979267974dc69c4dcba70a30a37972ab7977970a3797ba72ab2a3ba70e6ba3797bab7977970e6797ba7bab2e61d89261d878f69c78f78f92678f1d869c1d80000a30a378f4b378f78f0a378f0004b34a31d80e61d878f4f678f78f0e678f1d84f61d878fba77871d87977871d8ba71d878f79778f1e60000c708769c0870870000871e669cd180000001e81e60009070870e60870870000871e60e64d828f7972870874dc08708779708728f4dc08f49778f4870872dc08708778f0874972dc097)) (by decide) (by decide) (by decide +kernel) (verified_append group594_0 (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro))

def group593_1States : List Position := (readCodes 1 0x540).map (stepNumber 0xffffffffcccccccc nodeState593)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group593_1 : verifiedNodes 0xffffffffcccccccc target 6 group593_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 62 [2117, 1094]] (by decide +kernel)

def nodeState595 : Position := ([0xc0c0c0c0, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0xf0f0f0f4c4c4c4c, 0x33333333cccccccc, 0x5555555544444444], 1085102593598573644, 1145324612, 1085102592520621068, 1)

end Rowsffffffffcccccccch11

end SixInput128114
