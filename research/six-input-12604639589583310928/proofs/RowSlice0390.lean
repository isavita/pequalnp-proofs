import RowSlice0389

namespace SixInput128114
open SynthesisBounds TableRestriction

namespace Rowsffffffffcccccccch11
def group776_9States : List Position := (readCodes 4 0xf65e65d65c65).map (stepNumber 0xffffffffcccccccc nodeState776)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group776_9 : verifiedNodes 0xffffffffcccccccc target 8 group776_9States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 64 [5], .cut 66 [5], .cut 64 [5], .cut 64 [5]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound776 : excluded 0xffffffffcccccccc target 9 nodeState776 :=
  joinSelected (ps := (group776_0States ++ ([nodeState777] ++ (group776_1States ++ ([nodeState790] ++ (group776_2States ++ ([nodeState819] ++ (group776_3States ++ ([nodeState884] ++ (group776_4States ++ ([nodeState895] ++ (group776_5States ++ ([nodeState899] ++ (group776_6States ++ ([nodeState902] ++ (group776_7States ++ ([nodeState904] ++ (group776_8States ++ ([nodeState906] ++ ([nodeState907] ++ (group776_9States ++ []))))))))))))))))))))) (codes := (readCodes 232 0x864926824000823bb0823000823926823000864bb08630004d8e3a4d8000087926087000087e3a0870004d89264d80000878230870008669278660008668238230000879270870004dc9264dc000797b2e7970007979267970004dcb2e4dc000797823797000c7aa2b82b000c7a823823000797a2b7970007970870870004dc28f08f0004dc08708700079728f2870001d89261d800078fd3678f00078f92678f0001d8d361d800078f82378f000a7ac33833000a7a82382300078fc3378f00078f0870870002dc4970970002dc08708700078f49748700078fba77870001d87977870001d8ba71d800078f79778f0000e40000e4000000926926000000000fa00000000001c70000000000000000000870870000004d84d80000000870870000004d84d80000007977970000004dc4dc0000007977970000004dc4dc00000078f78f0000001d81d800000078f78f0000001d81d8000000000b8f)) (by decide) (by decide) (by decide +kernel) (verified_append group776_0 (verified_append (show verifiedNodes 0xffffffffcccccccc target 8 [nodeState777] from ⟨nodeBound777, True.intro⟩) (verified_append group776_1 (verified_append (show verifiedNodes 0xffffffffcccccccc target 8 [nodeState790] from ⟨nodeBound790, True.intro⟩) (verified_append group776_2 (verified_append (show verifiedNodes 0xffffffffcccccccc target 8 [nodeState819] from ⟨nodeBound819, True.intro⟩) (verified_append group776_3 (verified_append (show verifiedNodes 0xffffffffcccccccc target 8 [nodeState884] from ⟨nodeBound884, True.intro⟩) (verified_append group776_4 (verified_append (show verifiedNodes 0xffffffffcccccccc target 8 [nodeState895] from ⟨nodeBound895, True.intro⟩) (verified_append group776_5 (verified_append (show verifiedNodes 0xffffffffcccccccc target 8 [nodeState899] from ⟨nodeBound899, True.intro⟩) (verified_append group776_6 (verified_append (show verifiedNodes 0xffffffffcccccccc target 8 [nodeState902] from ⟨nodeBound902, True.intro⟩) (verified_append group776_7 (verified_append (show verifiedNodes 0xffffffffcccccccc target 8 [nodeState904] from ⟨nodeBound904, True.intro⟩) (verified_append group776_8 (verified_append (show verifiedNodes 0xffffffffcccccccc target 8 [nodeState906] from ⟨nodeBound906, True.intro⟩) (verified_append (show verifiedNodes 0xffffffffcccccccc target 8 [nodeState907] from ⟨nodeBound907, True.intro⟩) (verified_append group776_9 (show verifiedNodes 0xffffffffcccccccc target 8 [] from True.intro)))))))))))))))))))))

def group0_3States : List Position := (readCodes 1 0xd50).map (stepNumber 0xffffffffcccccccc nodeState0)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group0_3 : verifiedNodes 0xffffffffcccccccc target 9 group0_3States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 36 []] (by decide +kernel)

def nodeState908 : Position := ([0x88888888, 0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x3333333300000000, 0x5555555544444444], 2290649224, 3435973836, 6148914690950186052, 2)

def group908_0States : List Position := (readCodes 13 0xc30830f20b20e20a20d20920c20820f10b10710).map (stepNumber 0xffffffffcccccccc nodeState908)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group908_0 : verifiedNodes 0xffffffffcccccccc target 8 group908_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 35 [], .cut 1 [5], .cut 35 [], .cut 15 [], .cut 15 [2053], .cut 0 [], .cut 35 [], .cut 0 [], .cut 0 [2053], .cut 15 [], .cut 35 [], .cut 8 [], .cut 8 [2053]] (by decide +kernel)

def nodeState909 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xff00ff88cc88cc, 0xf0f0f0f0c0c0c0c, 0x3333333300000000, 0x5555555544444444], 71777216572983500, 2290649224, 71777214291247308, 1)

def group909_0States : List Position := (readCodes 22 0xf40e40d40c40f30730e30630d30530c30430f20e20620d20c20420f10e10d10c10).map (stepNumber 0xffffffffcccccccc nodeState909)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group909_0 : verifiedNodes 0xffffffffcccccccc target 7 group909_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 37 [], .cut 7 [2053, 1152], .cut 0 [2053, 1152], .cut 2 [2053, 1152], .cut 8 [2053, 1152], .cut 8 [2053, 1152], .cut 187 [2053], .cut 9 [3], .cut 9 [3], .cut 11 [2053, 1152], .cut 8 [2053], .cut 187 [2053], .cut 1 [1125], .cut 187 [2053], .cut 8 [5], .cut 9 [3], .cut 1 [3173], .cut 11 [2053, 1152], .cut 12 [2053, 1152], .cut 155 [1120], .cut 133 [], .cut 134 [3]] (by decide +kernel)

def nodeState910 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xff00ff88cc88cc, 0xf0f0f0f0c0c0c0c, 0x33333333cccccccc, 0x5555555544444444], 3689348817318890700, 3435973836, 3689348813882916864, 1)

def group910_0States : List Position := (readCodes 25 0xa53953853b43a43943843a62962b52852b42842b32732b51851731631531431721521b50750).map (stepNumber 0xffffffffcccccccc nodeState910)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group910_0 : verifiedNodes 0xffffffffcccccccc target 6 group910_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 1 [2053, 1152], .cut 1 [2053, 1152, 1127], .cut 69 [1061], .cut 3 [2053, 1152, 1127], .cut 36 [128, 1094], .cut 0 [1124, 1094], .cut 36 [3200, 1094], .cut 0 [3172, 1094], .cut 29 [2049, 1152], .cut 186 [1061], .cut 8 [2053, 1094], .cut 35 [1061], .cut 50 [2053, 1152, 1127], .cut 68 [3, 1094], .cut 81 [2053, 1152, 1127], .cut 9 [3, 1094], .cut 106 [1061], .cut 56 [2053, 1152, 1127], .cut 12 [67, 1094], .cut 27 [1091, 1094], .cut 27 [2115, 1094], .cut 12 [3139, 1094], .cut 81 [2053, 1094], .cut 1 [1061, 1158], .cut 40 [3173, 1094]] (by decide +kernel)

def group910_1States : List Position := (readCodes 5 0xb63a63963863b53).map (stepNumber 0xffffffffcccccccc nodeState910)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group910_1 : verifiedNodes 0xffffffffcccccccc target 6 group910_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 92 [5, 1094], .cut 1 [3, 1094], .cut 56 [1061, 1062], .cut 56 [2053, 1094], .cut 1 [1061, 3108]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound910 : excluded 0xffffffffcccccccc target 7 nodeState910 :=
  joinSelected (ps := (group910_0States ++ (group910_1States ++ []))) (codes := (readCodes 186 0x8641c71c7823bb08238231c71c7864bb08634d8e3a4980871c7087087e3a0874d81c70c7bab823823087927087087823087bab9279230001c71c7000b2eb2e0001c71c7000b2e3cf000823823000a2ba2b000823823000a2ba2b00008708700028f28f00008708700028f28f4dc1c71c7000b2e3c70001c71c74dcb2e4dc0008238234dca2b4dc4dc8234dc000a2ba2b0000870874dc28f28f4dc08708700028f28f0000007971d81c71c778fd3678f78f1c71c71d8d361d700082382378fc3378f78f82378f000c33c2378f0870872dc4970972dc08708778f49748778f00078f1d80001d81d80001d878f00078f78f00078f1d84dc1d81d80001d878f4dc78f1e61c71c79079269079071c71c71e6926d18000000b8f)) (by decide) (by decide) (by decide +kernel) (verified_append group910_0 (verified_append group910_1 (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro)))

def group909_1States : List Position := (readCodes 25 0xc51f41e41d41c41f31731e31631d31531c31431f21721e21d21521c21f60e60d60c60d50950).map (stepNumber 0xffffffffcccccccc nodeState909)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group909_1 : verifiedNodes 0xffffffffcccccccc target 7 group909_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 16 [2052, 1120], .cut 16 [2052, 1120], .cut 35 [], .cut 36 [1120], .cut 1 [2053, 1152], .cut 36 [1120], .cut 3 [2053, 1152], .cut 69 [], .cut 80 [2052], .cut 3 [2053, 1152], .cut 3 [2053, 1152], .cut 3 [2053, 1152], .cut 36 [128], .cut 35 [], .cut 0 [1124], .cut 69 [], .cut 36 [3200], .cut 4 [2053, 1152], .cut 0 [3172], .cut 35 [], .cut 6 [2053, 1152], .cut 13 [2053, 1152], .cut 6 [2053, 1152], .cut 6 [2053, 1152], .cut 48 [2053, 1152]] (by decide +kernel)

def group909_2States : List Position := (readCodes 25 0xd62962c62f52e52a52d52952c52f42b42e42d42c42842f32b32732f61e61d61c61f51e51d51).map (stepNumber 0xffffffffcccccccc nodeState909)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group909_2 : verifiedNodes 0xffffffffcccccccc target 7 group909_2States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 48 [2053, 1152], .cut 19 [2053, 1152], .cut 48 [2053, 1152], .cut 33 [2053, 1152], .cut 168 [], .cut 15 [2053, 1152], .cut 34 [2053, 1152], .cut 8 [2053], .cut 35 [], .cut 80 [2052], .cut 50 [2053, 1152], .cut 50 [2053, 1152], .cut 80 [2052], .cut 8 [2053, 1152], .cut 68 [3], .cut 80 [2052], .cut 1 [2053, 1152], .cut 1 [2053, 1152], .cut 1 [2053, 1152], .cut 40 [2053, 1152], .cut 40 [2053, 1152], .cut 1 [2053, 1152], .cut 41 [2053, 1152], .cut 106 [], .cut 80 [2052]] (by decide +kernel)

def group909_3States : List Position := (readCodes 8 0xa43d43943c43843f62e62a62).map (stepNumber 0xffffffffcccccccc nodeState909)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group909_3 : verifiedNodes 0xffffffffcccccccc target 7 group909_3States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 56 [2053, 1152], .cut 56 [2053, 1152], .cut 187 [2053], .cut 12 [67], .cut 77 [], .cut 27 [1091], .cut 77 [], .cut 27 [2115]] (by decide +kernel)

end Rowsffffffffcccccccch11

end SixInput128114
