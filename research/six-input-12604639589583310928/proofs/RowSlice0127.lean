import RowSlice0126

namespace SixInput128114
open SynthesisBounds TableRestriction

namespace Rowsffff5555cccc4444h9
def nodeState13 : Position := ([0xcccc4444, 0x555500004444, 0xff005500cc0044, 0xf0f05050c0c0404, 0xfff05550ccc0444, 0x33331111cccc4444, 0x5555555544444444], 1152645892475192388, 71776484146806852, 1085091554454668292, 1)

def group13_0States : List Position := (readCodes 2 0x241141).map (stepNumber 0xffff5555cccc4444 nodeState13)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group13_0 : verifiedNodes 0xffff5555cccc4444 target 5 group13_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 14 [1027], .cut 8 [2083]] (by decide +kernel)

def nodeState14 : Position := ([0xcccc4444, 0x555500004444, 0xff005500cc0044, 0x33301110ccc0444, 0xf0f05050c0c0404, 0x5555555544444444], 230529178666796100, 1152645892475192388, 3689311287894623300, 0)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound14 : excluded 0xffff5555cccc4444 target 5 nodeState14 :=
  joinSelected (ps := []) (codes := (readCodes 20 0x69c7a069c7a008728f0879237977974dca2378f83382378fb0f907907b0f)) (by decide) (by decide) (by decide +kernel) (show verifiedNodes 0xffff5555cccc4444 target 4 [] from True.intro)

def group13_1States : List Position := (readCodes 1 0x254).map (stepNumber 0xffff5555cccc4444 nodeState13)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group13_1 : verifiedNodes 0xffff5555cccc4444 target 5 group13_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 3 [3108]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound13 : excluded 0xffff5555cccc4444 target 6 nodeState13 :=
  joinSelected (ps := (group13_0States ++ ([nodeState14] ++ (group13_1States ++ [])))) (codes := (readCodes 40 0x69c82369cc7369c7a069c7a08230008230004980870874d782308708792328f49c49cd364dc8234dc4dca237970874dc78f00000078fb0f907907b0f)) (by decide) (by decide) (by decide +kernel) (verified_append group13_0 (verified_append (show verifiedNodes 0xffff5555cccc4444 target 5 [nodeState14] from ⟨nodeBound14, True.intro⟩) (verified_append group13_1 (show verifiedNodes 0xffff5555cccc4444 target 5 [] from True.intro))))

def group9_2States : List Position := (readCodes 5 0xe42d42c42f32e32).map (stepNumber 0xffff5555cccc4444 nodeState9)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group9_2 : verifiedNodes 0xffff5555cccc4444 target 6 group9_2States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 15 [], .cut 17 [1061], .cut 3 [], .cut 3 [], .cut 3 []] (by decide +kernel)

def nodeState15 : Position := ([0xcccc4444, 0x555500004444, 0xff005500cc0044, 0xf0f05050c0c0404, 0x33001100cc004400, 0x33331111cccc4444, 0x5555555544444444], 3674955991054566400, 71776484146806852, 3689311287894623300, 3)

def group15_0States : List Position := (readCodes 2 0x341041).map (stepNumber 0xffff5555cccc4444 nodeState15)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group15_0 : verifiedNodes 0xffff5555cccc4444 target 5 group15_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 8 [100], .cut 1 [2115]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound15 : excluded 0xffff5555cccc4444 target 6 nodeState15 :=
  joinSelected (ps := (group15_0States ++ [])) (codes := (readCodes 34 0x69c82369cc7369cd3669cd36a2b4980870874d782308708792308728f28f087d3669cba769c79700078f78f000907b0fb0f907)) (by decide) (by decide) (by decide +kernel) (verified_append group15_0 (show verifiedNodes 0xffff5555cccc4444 target 5 [] from True.intro))

def group9_3States : List Position := (readCodes 4 0xf52e52d52c52).map (stepNumber 0xffff5555cccc4444 nodeState9)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group9_3 : verifiedNodes 0xffff5555cccc4444 target 6 group9_3States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 16 [], .cut 18 [], .cut 18 [], .cut 19 [1027]] (by decide +kernel)

def nodeState16 : Position := ([0xcccc4444, 0x555500004444, 0xff005500cc0044, 0x30301010c0c0404, 0xf0f05050c0c0404, 0x33331111cccc4444, 0x5555555544444444], 217018311052624900, 1085091554454668292, 3689311287894623300, 0)

def group16_0States : List Position := (readCodes 4 0x231131230130).map (stepNumber 0xffff5555cccc4444 nodeState16)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group16_0 : verifiedNodes 0xffff5555cccc4444 target 5 group16_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 8 [], .cut 2 [2117, 1094], .cut 1 [2083], .cut 0 [1060]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound16 : excluded 0xffff5555cccc4444 target 6 nodeState16 :=
  joinSelected (ps := (group16_0States ++ [])) (codes := (readCodes 29 0x69c92769cfbe69c7a069c7a0bab92792369c7a069c7a08230877974dc4dc79778f00000078f907000000907)) (by decide) (by decide) (by decide +kernel) (verified_append group16_0 (show verifiedNodes 0xffff5555cccc4444 target 5 [] from True.intro))

def group9_4States : List Position := (readCodes 2 0xe43d43).map (stepNumber 0xffff5555cccc4444 nodeState9)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group9_4 : verifiedNodes 0xffff5555cccc4444 target 6 group9_4States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 5 [], .cut 5 []] (by decide +kernel)

def nodeState17 : Position := ([0xcccc4444, 0x555500004444, 0xff005500cc0044, 0xf0f05050c0c0404, 0x30301010c0c04040, 0x33331111cccc4444, 0x5555555544444444], 3472292976841998400, 1085091554454668292, 3689311287894623300, 3)

def group17_0States : List Position := (readCodes 4 0x341041340040).map (stepNumber 0xffff5555cccc4444 nodeState17)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group17_0 : verifiedNodes 0xffff5555cccc4444 target 5 group17_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 2 [2117, 1094], .cut 2 [3106, 1094], .cut 0 [1060], .cut 1 [2083]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound17 : excluded 0xffff5555cccc4444 target 6 nodeState17 :=
  joinSelected (ps := (group17_0States ++ [])) (codes := (readCodes 26 0x69c82369cc737a069c7a069c92769c7a069c7a00874dc7977974dc00078f78f000000907907000)) (by decide) (by decide) (by decide +kernel) (verified_append group17_0 (show verifiedNodes 0xffff5555cccc4444 target 5 [] from True.intro))

def group9_5States : List Position := (readCodes 4 0xf53e53d53c53).map (stepNumber 0xffff5555cccc4444 nodeState9)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group9_5 : verifiedNodes 0xffff5555cccc4444 target 6 group9_5States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 13 [1060], .cut 10 [], .cut 10 [], .cut 10 []] (by decide +kernel)

def nodeState18 : Position := ([0xcccc4444, 0x555500004444, 0xff005500cc0044, 0xf0f05050c0c0404, 0x1111111144444444, 0x33331111cccc4444, 0x5555555544444444], 1229782939106296900, 3689311287894623300, 6148914690950186052, 0)

def group18_0States : List Position := (readCodes 4 0x341041340040).map (stepNumber 0xffff5555cccc4444 nodeState18)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group18_0 : verifiedNodes 0xffff5555cccc4444 target 5 group18_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 2 [5, 1094], .cut 2 [1, 1094], .cut 8 [100], .cut 1 [3168]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound18 : excluded 0xffff5555cccc4444 target 6 nodeState18 :=
  joinSelected (ps := (group18_0States ++ [])) (codes := (readCodes 21 0xc74fc0c7369c8234d80870874d84dc7977974dc00078f78f000000907907000)) (by decide) (by decide) (by decide +kernel) (verified_append group18_0 (show verifiedNodes 0xffff5555cccc4444 target 5 [] from True.intro))

def group9_6States : List Position := (readCodes 3 0xf54e54d54).map (stepNumber 0xffff5555cccc4444 nodeState9)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group9_6 : verifiedNodes 0xffff5555cccc4444 target 6 group9_6States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 1 [], .cut 1 [], .cut 1 []] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound9 : excluded 0xffff5555cccc4444 target 7 nodeState9 :=
  joinSelected (ps := (group9_0States ++ ([nodeState10] ++ (group9_1States ++ ([nodeState13] ++ (group9_2States ++ ([nodeState15] ++ (group9_3States ++ ([nodeState16] ++ (group9_4States ++ ([nodeState17] ++ (group9_5States ++ ([nodeState18] ++ (group9_6States ++ [])))))))))))))) (codes := (readCodes 168 0xc7469c69c000823fc082300082369c69c000c74fc0c730004d869c4980000877a008700008769c0870004d87a04d7000bab823823000087927087000087823087000bab9279230004dcd3649c00079769c797000797d367970004dc69c798000ba7823823000797a2b797000797823797000ba7a2ba230007970870870004dc28f08f0004dc08708700079728f28700000000029c00000082382300078fc3378f00078f82378f000000c33c2300078f08708700000049709700000008708700078f49748700078fba7787000000797787000000ba7ba700078f79778f00000069c69c000907d3690700090769c907000000d36d18000000000b8f)) (by decide) (by decide) (by decide +kernel) (verified_append group9_0 (verified_append (show verifiedNodes 0xffff5555cccc4444 target 6 [nodeState10] from ⟨nodeBound10, True.intro⟩) (verified_append group9_1 (verified_append (show verifiedNodes 0xffff5555cccc4444 target 6 [nodeState13] from ⟨nodeBound13, True.intro⟩) (verified_append group9_2 (verified_append (show verifiedNodes 0xffff5555cccc4444 target 6 [nodeState15] from ⟨nodeBound15, True.intro⟩) (verified_append group9_3 (verified_append (show verifiedNodes 0xffff5555cccc4444 target 6 [nodeState16] from ⟨nodeBound16, True.intro⟩) (verified_append group9_4 (verified_append (show verifiedNodes 0xffff5555cccc4444 target 6 [nodeState17] from ⟨nodeBound17, True.intro⟩) (verified_append group9_5 (verified_append (show verifiedNodes 0xffff5555cccc4444 target 6 [nodeState18] from ⟨nodeBound18, True.intro⟩) (verified_append group9_6 (show verifiedNodes 0xffff5555cccc4444 target 6 [] from True.intro))))))))))))))

end Rowsffff5555cccc4444h9

end SixInput128114
