import RowSlice0440

namespace SixInput128114
open SynthesisBounds TableRestriction

namespace Rowsffffffffcccccccch11
def group1201_0States : List Position := (readCodes 8 0xb64a64964864b54754760560).map (stepNumber 0xffffffffcccccccc nodeState1201)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group1201_0 : verifiedNodes 0xffffffffcccccccc target 6 group1201_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 9 [3074, 1094], .cut 9 [3074], .cut 26 [3075, 1026], .cut 26 [3075, 1026], .cut 64 [3074, 3076, 1027], .cut 16 [3073, 3075], .cut 8 [3074, 1026], .cut 64 [3074, 3076, 1027]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound1201 : excluded 0xffffffffcccccccc target 7 nodeState1201 :=
  joinSelected (ps := (group1201_0States ++ [])) (codes := (readCodes 75 0x69c82369ce3a864824e3a82382369c86469c0009279270008238230009279270008238230000001c74d88234d88669278668668238234d89274d84dc8234dcc7aa2b82bc7a8237974dca2b7971d88231d878fc3378f78f82378f1d8c331d80a30000a3b0f823b0fb0f0009070a3823907)) (by decide) (by decide) (by decide +kernel) (verified_append group1201_0 (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro))

def group1198_2States : List Position := (readCodes 18 0xb76776b75775375b65765365764664564464754a54654254954554).map (stepNumber 0xffffffffcccccccc nodeState1198)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group1198_2 : verifiedNodes 0xffffffffcccccccc target 7 group1198_2States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 16 [3073, 3075], .cut 55 [2], .cut 1 [3074], .cut 1 [3074], .cut 1 [3074, 3076], .cut 1 [3074, 3076], .cut 64 [3074, 3076], .cut 16 [3073, 3075], .cut 64 [3074, 3076], .cut 64 [3074, 3076], .cut 8 [], .cut 8 [3074], .cut 8 [3074], .cut 26 [3], .cut 79 [], .cut 26 [3], .cut 26 [3075], .cut 26 [3075]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound1198 : excluded 0xffffffffcccccccc target 8 nodeState1198 :=
  joinSelected (ps := (group1198_0States ++ ([nodeState1199] ++ (group1198_1States ++ ([nodeState1201] ++ (group1198_2States ++ [])))))) (codes := (readCodes 111 0x1c7000000000000000000864e3a82482369c69c823e3a82386469c69c82300082392700092792700092782300082382300082300000000000000000082300082300000049800069c69c4d80004d80000000870000000004d88234d88669278668668238234d89274d84dc00049c00069c49c0000000004dc69c4dc0000007971d80001d878f00078f78f00078f1d80001d80a30000a3b8f000b8fb8f000b8f0a30000a3)) (by decide) (by decide) (by decide +kernel) (verified_append group1198_0 (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState1199] from ⟨nodeBound1199, True.intro⟩) (verified_append group1198_1 (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState1201] from ⟨nodeBound1201, True.intro⟩) (verified_append group1198_2 (show verifiedNodes 0xffffffffcccccccc target 7 [] from True.intro))))))

def group1117_6States : List Position := (readCodes 18 0xf65b65765f64e64d64c64f54754e54654d54554c54454d53953553).map (stepNumber 0xffffffffcccccccc nodeState1117)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group1117_6 : verifiedNodes 0xffffffffcccccccc target 8 group1117_6States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 1 [1026], .cut 27 [], .cut 27 [], .cut 64 [], .cut 64 [3074], .cut 16 [3073], .cut 16 [3073], .cut 64 [], .cut 64 [3074], .cut 64 [3074], .cut 64 [3074], .cut 64 [3074], .cut 66 [3074], .cut 64 [3074], .cut 64 [3074], .cut 26 [], .cut 1 [2], .cut 26 []] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound1117 : excluded 0xffffffffcccccccc target 9 nodeState1117 :=
  joinSelected (ps := (group1117_0States ++ ([nodeState1118] ++ (group1117_1States ++ ([nodeState1131] ++ ([nodeState1164] ++ (group1117_2States ++ ([nodeState1183] ++ (group1117_3States ++ ([nodeState1189] ++ (group1117_4States ++ ([nodeState1197] ++ (group1117_5States ++ ([nodeState1198] ++ (group1117_6States ++ []))))))))))))))) (codes := (readCodes 88 0x1c7000864e3a82400082369c69c000823e3a82300086469c69c0008230008230009270009270009270009270008230008230000000000870004dc0004dc0007970007970007970007970004dc0004dc0001d80001d800078f00078f00078f00078f0001d80001d80000a30000a3000b8f000b8f000b8f000b8f0000a30000a3)) (by decide) (by decide) (by decide +kernel) (verified_append group1117_0 (verified_append (show verifiedNodes 0xffffffffcccccccc target 8 [nodeState1118] from ⟨nodeBound1118, True.intro⟩) (verified_append group1117_1 (verified_append (show verifiedNodes 0xffffffffcccccccc target 8 [nodeState1131] from ⟨nodeBound1131, True.intro⟩) (verified_append (show verifiedNodes 0xffffffffcccccccc target 8 [nodeState1164] from ⟨nodeBound1164, True.intro⟩) (verified_append group1117_2 (verified_append (show verifiedNodes 0xffffffffcccccccc target 8 [nodeState1183] from ⟨nodeBound1183, True.intro⟩) (verified_append group1117_3 (verified_append (show verifiedNodes 0xffffffffcccccccc target 8 [nodeState1189] from ⟨nodeBound1189, True.intro⟩) (verified_append group1117_4 (verified_append (show verifiedNodes 0xffffffffcccccccc target 8 [nodeState1197] from ⟨nodeBound1197, True.intro⟩) (verified_append group1117_5 (verified_append (show verifiedNodes 0xffffffffcccccccc target 8 [nodeState1198] from ⟨nodeBound1198, True.intro⟩) (verified_append group1117_6 (show verifiedNodes 0xffffffffcccccccc target 8 [] from True.intro)))))))))))))))

def group0_11States : List Position := (readCodes 4 0xf54e54d54c54).map (stepNumber 0xffffffffcccccccc nodeState0)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group0_11 : verifiedNodes 0xffffffffcccccccc target 9 group0_11States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 64 [], .cut 66 [], .cut 64 [], .cut 64 []] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound0 : excluded 0xffffffffcccccccc target 10 nodeState0 :=
  joinSelected (ps := ([nodeState1] ++ (group0_0States ++ ([nodeState318] ++ (group0_1States ++ ([nodeState351] ++ ([nodeState401] ++ ([nodeState661] ++ ([nodeState689] ++ (group0_2States ++ ([nodeState776] ++ (group0_3States ++ ([nodeState908] ++ ([nodeState949] ++ (group0_4States ++ ([nodeState989] ++ (group0_5States ++ ([nodeState1018] ++ (group0_6States ++ ([nodeState1036] ++ (group0_7States ++ ([nodeState1064] ++ (group0_8States ++ ([nodeState1068] ++ (group0_9States ++ ([nodeState1078] ++ (group0_10States ++ ([nodeState1116] ++ ([nodeState1117] ++ (group0_11States ++ [])))))))))))))))))))))))))))))) (codes := (readCodes 228 0x8649268240008231c71c70008239268230008641c71c70004d869c4980000871c708700008769c0870004d81c70c70000878230870008669278660008668238230000879270870004dc1c71c70007973cf3c70007971c71c70004dc3cf1cf000797823797000c7aa2b82b000c7a823823000797a2b7970007970870870004dc28f08f0004dc08708700079728f2870001d81c71c700078f69c78f00078f1c71c70001d869c1d700078f82378f000a7ac33833000a7a82382300078fc3378f00078f0870870002dc4970970002dc08708700078f49748700078fba77870001d87977870001d8ba71d800078f79778f0000e41c71c7000b8f926b8f000b8f1c71c70000e4926fa0000000000907000b8f0870870000a38660a30000a3087087000b8f866b8f000b8f797b870000a3ba7b870000a3797797000b8fba7b8f0004b378f78f000b8fa7ab8f000b8f78f78f0004b3a7a4a3)) (by decide) (by decide) (by decide +kernel) (verified_append (show verifiedNodes 0xffffffffcccccccc target 9 [nodeState1] from ⟨nodeBound1, True.intro⟩) (verified_append group0_0 (verified_append (show verifiedNodes 0xffffffffcccccccc target 9 [nodeState318] from ⟨nodeBound318, True.intro⟩) (verified_append group0_1 (verified_append (show verifiedNodes 0xffffffffcccccccc target 9 [nodeState351] from ⟨nodeBound351, True.intro⟩) (verified_append (show verifiedNodes 0xffffffffcccccccc target 9 [nodeState401] from ⟨nodeBound401, True.intro⟩) (verified_append (show verifiedNodes 0xffffffffcccccccc target 9 [nodeState661] from ⟨nodeBound661, True.intro⟩) (verified_append (show verifiedNodes 0xffffffffcccccccc target 9 [nodeState689] from ⟨nodeBound689, True.intro⟩) (verified_append group0_2 (verified_append (show verifiedNodes 0xffffffffcccccccc target 9 [nodeState776] from ⟨nodeBound776, True.intro⟩) (verified_append group0_3 (verified_append (show verifiedNodes 0xffffffffcccccccc target 9 [nodeState908] from ⟨nodeBound908, True.intro⟩) (verified_append (show verifiedNodes 0xffffffffcccccccc target 9 [nodeState949] from ⟨nodeBound949, True.intro⟩) (verified_append group0_4 (verified_append (show verifiedNodes 0xffffffffcccccccc target 9 [nodeState989] from ⟨nodeBound989, True.intro⟩) (verified_append group0_5 (verified_append (show verifiedNodes 0xffffffffcccccccc target 9 [nodeState1018] from ⟨nodeBound1018, True.intro⟩) (verified_append group0_6 (verified_append (show verifiedNodes 0xffffffffcccccccc target 9 [nodeState1036] from ⟨nodeBound1036, True.intro⟩) (verified_append group0_7 (verified_append (show verifiedNodes 0xffffffffcccccccc target 9 [nodeState1064] from ⟨nodeBound1064, True.intro⟩) (verified_append group0_8 (verified_append (show verifiedNodes 0xffffffffcccccccc target 9 [nodeState1068] from ⟨nodeBound1068, True.intro⟩) (verified_append group0_9 (verified_append (show verifiedNodes 0xffffffffcccccccc target 9 [nodeState1078] from ⟨nodeBound1078, True.intro⟩) (verified_append group0_10 (verified_append (show verifiedNodes 0xffffffffcccccccc target 9 [nodeState1116] from ⟨nodeBound1116, True.intro⟩) (verified_append (show verifiedNodes 0xffffffffcccccccc target 9 [nodeState1117] from ⟨nodeBound1117, True.intro⟩) (verified_append group0_11 (show verifiedNodes 0xffffffffcccccccc target 9 [] from True.intro))))))))))))))))))))))))))))))

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
lemma result : LowU true 0xffffffffcccccccc target 11 :=
  certifiedStarts (mask := 0xaeecacec88c04040) (flip := true) (pts := points 0x51135313440c8c8c) (states := [[0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x3333333300000000, 0x5555555544444444]])
    (by decide +kernel) (by decide +kernel) ⟨nodeBound0, True.intro⟩

end Rowsffffffffcccccccch11

lemma f_ffffffffcccccccc_11 : LowU true 0xffffffffcccccccc target 11 := Rowsffffffffcccccccch11.result

end SixInput128114
