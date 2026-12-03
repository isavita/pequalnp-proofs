import RowSlice0394

namespace SixInput128114
open SynthesisBounds TableRestriction

namespace Rowsffffffffcccccccch11
def group932_1States : List Position := (readCodes 12 0xb65a65965865b54754a63963b53753b43643).map (stepNumber 0xffffffffcccccccc nodeState932)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group932_1 : verifiedNodes 0xffffffffcccccccc target 6 group932_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 22 [2053, 1088], .cut 214 [5, 1088], .cut 118 [2112, 1089], .cut 214 [5, 1088], .cut 27 [5, 1088, 1124], .cut 46 [1056, 1027], .cut 157 [3136, 1089], .cut 22 [2053, 1088], .cut 64 [2, 2086, 1120], .cut 36 [1056], .cut 36 [1056], .cut 64 [2053, 1088, 3140]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound932 : excluded 0xffffffffcccccccc target 7 nodeState932 :=
  joinSelected (ps := (group932_0States ++ ([nodeState933] ++ (group932_1States ++ [])))) (codes := (readCodes 84 0x926926000bb0bb0000926926000bb0bb0864926824823bb082382392669c864bb069c0000009274d8e3a4d8000926826000e3ae3a4d89264d80000000870008238234d80004d87970007974dc0004dc4dc0004dc79700079778f00078f1d80001d81d80001d878f00078fb8f000b8f0a30000a30a30000a3b8f000b8f)) (by decide) (by decide) (by decide +kernel) (verified_append group932_0 (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState933] from ⟨nodeBound933, True.intro⟩) (verified_append group932_1 (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro))))

def group913_7States : List Position := (readCodes 1 0xe43).map (stepNumber 0xffffffffcccccccc nodeState913)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group913_7 : verifiedNodes 0xffffffffcccccccc target 7 group913_7States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 59 [1056]] (by decide +kernel)

def nodeState934 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x3030303080808080, 0x3333333388888888, 0x5555555544444444], 3472328297575121024, 1085102592520621068, 3689348816173566088, 3)

def group934_0States : List Position := (readCodes 9 0x442741641541441740640540440).map (stepNumber 0xffffffffcccccccc nodeState934)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group934_0 : verifiedNodes 0xffffffffcccccccc target 6 group934_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 24 [2053, 1088, 3076], .cut 24 [2053, 1088], .cut 27 [5, 1088], .cut 1 [2113, 2086, 1120], .cut 207 [], .cut 13 [2053, 1088], .cut 207 [], .cut 13 [2053, 1088], .cut 8 [2053, 1088]] (by decide +kernel)

def nodeState935 : Position := ([0xcccccccc, 0xffff0000cccc, 0xf0f0f0f0c0c0c0c, 0x30ff30ff80cc80cc, 0x3333333388888888, 0x5555555544444444], 3530594506817437900, 71777214291247308, 3472328297575121024, 1)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound935 : excluded 0xffffffffcccccccc target 6 nodeState935 :=
  joinSelected (ps := []) (codes := (readCodes 96 0x864926824823bb08238239261c7864bb01c74dc9264dc797bb07977979267974dcbb04dc7978237974dca2b4dc4dc8234dc797a2b7974d8e3a4d8087926087087e3a0874d89264d80878230874d89274d84d88234d808792708728f4dc08f0877970870874dc08728f79728778fba77871d87977871d8ba71d878f79778fb8f797b870a3ba7b870a3797797b8fba7b8f)) (by decide) (by decide) (by decide +kernel) (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro)

def nodeState936 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x30ff30ff80cc80cc, 0x3333333388888888, 0x5555555544444444], 3530594506817437900, 71777214291247308, 3472328297575121024, 1)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound936 : excluded 0xffffffffcccccccc target 6 nodeState936 :=
  joinSelected (ps := []) (codes := (readCodes 41 0x8248231c71c7926bb0926bb0823a2b823a2b4d80870874d80874d84d808728f08708728f92692e926b26823a2b823b2779778f1d81d878fb8f0a30a3b8f)) (by decide) (by decide) (by decide +kernel) (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro)

def group934_1States : List Position := (readCodes 15 0xb64a64964864b54754b63863943543742a42642242942).map (stepNumber 0xffffffffcccccccc nodeState934)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group934_1 : verifiedNodes 0xffffffffcccccccc target 6 group934_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 214 [5, 1088], .cut 8 [2053, 1088], .cut 8 [2053, 1088], .cut 214 [5, 1088], .cut 185 [5, 1088], .cut 118 [1056, 1121], .cut 214 [5, 1088], .cut 26 [2053, 1088, 3076], .cut 214 [5, 1088], .cut 213 [2053], .cut 157 [64, 1089], .cut 64 [2053, 1088], .cut 36 [1056, 97], .cut 64 [2053, 1088, 3076], .cut 64 [2053, 1088]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound934 : excluded 0xffffffffcccccccc target 7 nodeState934 :=
  joinSelected (ps := (group934_0States ++ ([nodeState935] ++ ([nodeState936] ++ (group934_1States ++ []))))) (codes := (readCodes 78 0x864926824823bb082382392669c864bb069c000926926000bb0bb0000926926000bb0bb0000000927000e3ae3a087926087087e3a0870009269260000004d879700079700000000000000000079700079778f00078f1d80001d81d80001d878f00078fb8f000b8f1e60001e61e60001e6b8f000b8f)) (by decide) (by decide) (by decide +kernel) (verified_append group934_0 (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState935] from ⟨nodeBound935, True.intro⟩) (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState936] from ⟨nodeBound936, True.intro⟩) (verified_append group934_1 (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro)))))

def group913_8States : List Position := (readCodes 3 0xe53d53c53).map (stepNumber 0xffffffffcccccccc nodeState913)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group913_8 : verifiedNodes 0xffffffffcccccccc target 7 group913_8States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 26 [2053, 1088], .cut 27 [5, 1088], .cut 46 [1056]] (by decide +kernel)

def nodeState937 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x3333333388888888, 0x5050505040404040, 0x5555555544444444], 5787213826776645696, 1085102592520621068, 6148914690950186052, 3)

def group937_0States : List Position := (readCodes 22 0xb65765664464754654554454953553752652552452751651551451750650550450).map (stepNumber 0xffffffffcccccccc nodeState937)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group937_0 : verifiedNodes 0xffffffffcccccccc target 6 group937_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 35 [2117], .cut 36 [1056, 3174], .cut 26 [2053, 1088], .cut 36 [1056, 1126], .cut 6 [4, 2086, 1120], .cut 34 [2053, 1088], .cut 6 [2052, 2086, 1120], .cut 34 [2053, 1088], .cut 8 [2053, 1088], .cut 77 [5, 1088], .cut 8 [2053, 1088], .cut 55 [2053, 1088], .cut 1 [2053, 1088, 1092], .cut 27 [5, 1088], .cut 64 [2053, 1088], .cut 157 [1056, 3169], .cut 64 [2053, 1088], .cut 64 [2053, 1088, 3140], .cut 64 [2053, 1088, 3140], .cut 64 [2053, 1088, 3140], .cut 26 [2053, 1088], .cut 1 [2, 2086, 1120]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound937 : excluded 0xffffffffcccccccc target 7 nodeState937 :=
  joinSelected (ps := (group937_0States ++ [])) (codes := (readCodes 66 0x926864e3a824823000823823e3a69c86400069c8230008239270009279270009278230008230000000874dc0004dc7970007977970007974dc0004dc1d80001d878f00078f78f00078f1d80001d80a30000a3b8f000b8fb8f000b8f0a30000a3)) (by decide) (by decide) (by decide +kernel) (verified_append group937_0 (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro))

def group913_9States : List Position := (readCodes 4 0xf54e54d54c54).map (stepNumber 0xffffffffcccccccc nodeState913)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group913_9 : verifiedNodes 0xffffffffcccccccc target 7 group913_9States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 64 [2053, 1088], .cut 36 [1056], .cut 64 [2053, 1088], .cut 64 [2053, 1088]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound913 : excluded 0xffffffffcccccccc target 8 nodeState913 :=
  joinSelected (ps := (group913_0States ++ ([nodeState914] ++ (group913_1States ++ ([nodeState915] ++ (group913_2States ++ ([nodeState918] ++ (group913_3States ++ ([nodeState923] ++ (group913_4States ++ ([nodeState925] ++ (group913_5States ++ ([nodeState927] ++ (group913_6States ++ ([nodeState929] ++ ([nodeState931] ++ ([nodeState932] ++ (group913_7States ++ ([nodeState934] ++ (group913_8States ++ ([nodeState937] ++ (group913_9States ++ [])))))))))))))))))))))) (codes := (readCodes 240 0x864926824000823bb08230008239261c7000864bb01c70004d8e3a4d8000087926087000087e3a0870004d89264d80000878230870004d89274d80004d88234d80000879270870004dc9264dc000797b2e7970007979267970004dcb2e4dc0007978237970004dca2b4dc0004dc8234dc000797a2b7970007970870870004dc28f08f0004dc08708700079728f2870001d89261d800078fd3678f00078f92678f0001d8d361d800078f82378f0001d8c331d80001d88231d800078fc3378f00078f0870870002dc4970970002dc08708700078f49748700078fba77870001d87977870001d8ba71d800078f79778f0001e60000a4000b8f926b8f000b8f000b8f0001e6926d18000b8f000b8f0001e68238230001e6000907000b8f823907000b8f0870870000a38660a30000a3087087000b8f866b8f000b8f797b870000a3ba7b870000a3797797000b8fba7b8f0004b378f78f000b8fa7ab8f000b8f78f78f0004b3a7aa5c)) (by decide) (by decide) (by decide +kernel) (verified_append group913_0 (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState914] from ⟨nodeBound914, True.intro⟩) (verified_append group913_1 (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState915] from ⟨nodeBound915, True.intro⟩) (verified_append group913_2 (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState918] from ⟨nodeBound918, True.intro⟩) (verified_append group913_3 (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState923] from ⟨nodeBound923, True.intro⟩) (verified_append group913_4 (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState925] from ⟨nodeBound925, True.intro⟩) (verified_append group913_5 (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState927] from ⟨nodeBound927, True.intro⟩) (verified_append group913_6 (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState929] from ⟨nodeBound929, True.intro⟩) (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState931] from ⟨nodeBound931, True.intro⟩) (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState932] from ⟨nodeBound932, True.intro⟩) (verified_append group913_7 (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState934] from ⟨nodeBound934, True.intro⟩) (verified_append group913_8 (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState937] from ⟨nodeBound937, True.intro⟩) (verified_append group913_9 (show verifiedNodes 0xffffffffcccccccc target 7 [] from True.intro))))))))))))))))))))))

end Rowsffffffffcccccccch11

end SixInput128114
