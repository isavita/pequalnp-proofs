import RowSlice0392

namespace SixInput128114
open SynthesisBounds TableRestriction

namespace Rowsffffffffcccccccch11
def nodeState922 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xccc0ccc04440444, 0xf0f0f0f0c0c0c0c, 0x3333333388888888, 0x5555555544444444], 922126094088537156, 1152657617735912652, 3689348816173566088, 2)

def group922_0States : List Position := (readCodes 5 0x363163132231131).map (stepNumber 0xffffffffcccccccc nodeState922)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group922_0 : verifiedNodes 0xffffffffcccccccc target 5 group922_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 82 [2053, 3136], .cut 208 [2053, 1088], .cut 38 [2053, 1088], .cut 36 [1056], .cut 92 [2053, 1088, 3140]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound922 : excluded 0xffffffffcccccccc target 6 nodeState922 :=
  joinSelected (ps := (group922_0States ++ [])) (codes := (readCodes 25 0x926b303cf3cf00092600092682308728f0874d87977970004dc78f00000078fb8f0a30a3b8f)) (by decide) (by decide) (by decide +kernel) (verified_append group922_0 (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro))

def group918_3States : List Position := (readCodes 5 0xb64a64964864b54).map (stepNumber 0xffffffffcccccccc nodeState918)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group918_3 : verifiedNodes 0xffffffffcccccccc target 6 group918_3States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 185 [5, 1088], .cut 79 [2053, 1088], .cut 27 [5, 1088], .cut 27 [5, 1088], .cut 55 [2053, 1088]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound918 : excluded 0xffffffffcccccccc target 7 nodeState918 :=
  joinSelected (ps := (group918_0States ++ ([nodeState919] ++ (group918_1States ++ ([nodeState921] ++ (group918_2States ++ ([nodeState922] ++ (group918_3States ++ [])))))))) (codes := (readCodes 120 0x864926824823bb08238239261c7864bb01c7000926926000b2eb2e000926926000b2eb2e0008238230000000000008238230000000004d8e3a4d8087926087087e3a0874d89264d80878230874d89274d84d88234d808792708700000028f4dc9264dc000b2eb2e0009269264dcb2e4dc0008238234dca2b4dc4dc8234dc000a2ba230000007970000870874dc0004dc78f00078f1d80001d81d80001d878f00078fb8f000b8f0a30000a30a30000a3b8f000b8f)) (by decide) (by decide) (by decide +kernel) (verified_append group918_0 (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState919] from ⟨nodeBound919, True.intro⟩) (verified_append group918_1 (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState921] from ⟨nodeBound921, True.intro⟩) (verified_append group918_2 (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState922] from ⟨nodeBound922, True.intro⟩) (verified_append group918_3 (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro))))))))

def group913_3States : List Position := (readCodes 3 0xc42f32e32).map (stepNumber 0xffffffffcccccccc nodeState913)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group913_3 : verifiedNodes 0xffffffffcccccccc target 7 group913_3States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 8 [2053, 1088], .cut 189 [1056], .cut 81 [2053, 1088]] (by decide +kernel)

def nodeState923 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x3333333388888888, 0x33ff33ff88cc88cc, 0x5555555544444444], 3746770587600324812, 71777214291247308, 3689348816173566088, 1)

def group923_0States : List Position := (readCodes 17 0x653553453a62962b52752b42642751651551451750650550450).map (stepNumber 0xffffffffcccccccc nodeState923)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group923_0 : verifiedNodes 0xffffffffcccccccc target 6 group923_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 8 [2053, 1088], .cut 1 [2053, 1088, 1191], .cut 35 [2149], .cut 1 [2053, 1088, 3239], .cut 4 [2053, 1088], .cut 82 [2053, 3136], .cut 4 [2053, 1088], .cut 188 [1056], .cut 8 [2053, 1088], .cut 209 [5, 1088], .cut 81 [2053, 1088], .cut 209 [5, 1088], .cut 209 [5, 1088], .cut 56 [2053, 1088, 1029], .cut 189 [1056], .cut 55 [2053, 1088], .cut 38 [2053, 1088]] (by decide +kernel)

def nodeState924 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x30f030f080c080c0, 0x3333333388888888, 0x5555555544444444], 3526372317741482176, 1085102592520621068, 3746770587600324812, 3)

def group924_0States : List Position := (readCodes 1 0x142).map (stepNumber 0xffffffffcccccccc nodeState924)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group924_0 : verifiedNodes 0xffffffffcccccccc target 5 group924_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 189 [1056, 1028]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound924 : excluded 0xffffffffcccccccc target 6 nodeState924 :=
  joinSelected (ps := (group924_0States ++ [])) (codes := (readCodes 29 0x8248231c71c7926bb0926bb0927823927823e3a28f28f9260877977970004dc78f1d81d878fb8f1e61e6b8f)) (by decide) (by decide) (by decide +kernel) (verified_append group924_0 (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro))

def group923_1States : List Position := (readCodes 6 0xb65a65965865b54754).map (stepNumber 0xffffffffcccccccc nodeState923)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group923_1 : verifiedNodes 0xffffffffcccccccc target 6 group923_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 8 [2053, 1088], .cut 8 [2053, 1088], .cut 1 [3, 2086, 1120], .cut 36 [1056], .cut 93 [2053, 1088], .cut 1 [2053, 1088, 3141]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound923 : excluded 0xffffffffcccccccc target 7 nodeState923 :=
  joinSelected (ps := (group923_0States ++ ([nodeState924] ++ (group923_1States ++ [])))) (codes := (readCodes 108 0x926926000bb0bb0000926926000bb0bb0864926824823bb08238239261c7864bb01c7000000a2b4d8e3a4d8087926087087e3a0874d89264d828f00028f08700008708700008728f00028f0878230874d89274d84d88234d80879270874dc9264dc000b2e92e0009269264dcb2e4dc0000007970008238234dc0004dc78f00078f1d80001d81d80001d878f00078fb8f000b8f0a30000a30a30000a3b8f000b8f)) (by decide) (by decide) (by decide +kernel) (verified_append group923_0 (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState924] from ⟨nodeBound924, True.intro⟩) (verified_append group923_1 (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro))))

def group913_4States : List Position := (readCodes 1 0xe42).map (stepNumber 0xffffffffcccccccc nodeState913)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group913_4 : verifiedNodes 0xffffffffcccccccc target 7 group913_4States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 8 [2053, 1088]] (by decide +kernel)

def nodeState925 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x3300330088008800, 0x3333333388888888, 0x5555555544444444], 3674993373309077504, 71777214291247308, 3689348816173566088, 3)

def group925_0States : List Position := (readCodes 13 0x443b62862942542741641541441740640540440).map (stepNumber 0xffffffffcccccccc nodeState925)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group925_0 : verifiedNodes 0xffffffffcccccccc target 6 group925_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 1 [2053, 1088, 3077], .cut 1 [2053, 1088], .cut 35 [], .cut 1 [2053, 1088], .cut 4 [2053, 1088], .cut 82 [2053, 3136], .cut 4 [2053, 1088], .cut 207 [3107], .cut 8 [2053, 1088], .cut 209 [5, 1088], .cut 41 [2053, 1088, 3077], .cut 209 [5, 1088], .cut 210 [2053, 1088]] (by decide +kernel)

def nodeState926 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x3333333388888888, 0x3f0f3f0f8c0c8c0c, 0x5555555544444444], 4543919885046811660, 1085102592520621068, 3674993373309077504, 1)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound926 : excluded 0xffffffffcccccccc target 6 nodeState926 :=
  joinSelected (ps := []) (codes := (readCodes 33 0xb2e926b2e9268248231c71c7927823823927a2e926e3a9260878239278239277974dc4dc79778f2dc2dc78fb8f0a30a3b8f)) (by decide) (by decide) (by decide +kernel) (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro)

def group925_1States : List Position := (readCodes 8 0xb64a64964864b54754743643).map (stepNumber 0xffffffffcccccccc nodeState925)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group925_1 : verifiedNodes 0xffffffffcccccccc target 6 group925_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 189 [1056], .cut 185 [5, 1088], .cut 81 [2053, 1088], .cut 8 [2053, 1088], .cut 1 [2053, 1088], .cut 36 [1056, 129], .cut 1 [2053, 1088, 3077], .cut 1 [2053, 1088]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound925 : excluded 0xffffffffcccccccc target 7 nodeState925 :=
  joinSelected (ps := (group925_0States ++ ([nodeState926] ++ (group925_1States ++ [])))) (codes := (readCodes 102 0x864926824823bb08238239261c7864bb01c7000b2eb2e000926926000b2eb2e000926926000000a2b4d8e3a4d8087926087087e3a0874d89264d80878230874d89274d84d88234d8087927087087000087a6e000a6ea6e000a6e087000087000926926797b2e797797926797000b2eba80000004dc78f00078f2dc0002dc2dc0002dc78f00078fb8f000b8f3ee0003ee3ee0003eeb8f000b8f)) (by decide) (by decide) (by decide +kernel) (verified_append group925_0 (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState926] from ⟨nodeBound926, True.intro⟩) (verified_append group925_1 (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro))))

def group913_5States : List Position := (readCodes 1 0xc52).map (stepNumber 0xffffffffcccccccc nodeState913)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group913_5 : verifiedNodes 0xffffffffcccccccc target 7 group913_5States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 41 [2053, 1088]] (by decide +kernel)

end Rowsffffffffcccccccch11

end SixInput128114
