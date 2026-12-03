import RowSlice0431

namespace SixInput128114
open SynthesisBounds TableRestriction

namespace Rowsffffffffcccccccch11
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound1142 : excluded 0xffffffffcccccccc target 6 nodeState1142 :=
  joinSelected (ps := (group1142_0States ++ ([nodeState1143] ++ (group1142_1States ++ [])))) (codes := (readCodes 77 0x69c8231c71c749849869c4d80870874d892349c7977974dc7974dc4dc7977974dc4d879792669c92669c823833823c238664d88664d8ba7797ba779769c926d18d184b3823d17d174d88664d8c58797f97797c5c000a7aa5c00069c00069c0008230008230004d80004d800079700079778fb8f)) (by decide) (by decide) (by decide +kernel) (verified_append group1142_0 (verified_append (show verifiedNodes 0xffffffffcccccccc target 5 [nodeState1143] from ⟨nodeBound1143, True.intro⟩) (verified_append group1142_1 (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro))))

def group1136_0States : List Position := (readCodes 25 0xc21f50e50d50c50f40740e40d40540c40f30e30a30d30930c30f20e20d20c20f10b10e10d10).map (stepNumber 0xffffffffcccccccc nodeState1136)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group1136_0 : verifiedNodes 0xffffffffcccccccc target 6 group1136_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 7 [3074, 2054, 1120], .cut 0 [3074, 2054, 1120], .cut 2 [3074, 2054, 1120], .cut 2 [3074, 2054, 1120], .cut 8 [3074, 2054, 1120], .cut 9 [3074, 2054, 1120], .cut 136 [1061], .cut 11 [3074, 2054, 1120], .cut 12 [2053, 1088], .cut 59 [1056], .cut 59 [1056], .cut 12 [2053, 1088], .cut 12 [2053, 1088], .cut 12 [2053, 1088], .cut 1 [3074, 2054, 1120], .cut 1 [1061], .cut 16 [3073, 2053], .cut 62 [1061], .cut 1 [], .cut 1 [3074, 2054, 1120], .cut 62 [1061], .cut 36 [1088, 6, 1120], .cut 26 [2053, 1088], .cut 18 [3232, 1088], .cut 3 [3074, 2054, 1120]] (by decide +kernel)

def nodeState1144 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xffffff00cccccc, 0xf0f0f0f0c0c0c0c, 0x333333338c8c8c8c, 0x5555555544444444], 72057589756382412, 281470681795788, 71777214291247308, 1)

def group1144_0States : List Position := (readCodes 2 0x330030).map (stepNumber 0xffffffffcccccccc nodeState1144)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group1144_0 : verifiedNodes 0xffffffffcccccccc target 5 group1144_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 0 [3074, 2054, 1120], .cut 7 [3074, 2054, 1120]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound1144 : excluded 0xffffffffcccccccc target 6 nodeState1144 :=
  joinSelected (ps := (group1144_0States ++ [])) (codes := (readCodes 56 0x69c8231c71c749849869c4d80870874d892392669c92669c823e3b823e3b4d8fbb4d8fbb92669c92669c82382b823a234d8ba34d8a667971d869c9261d88231d81d8c230d80d88661d878fba71d8000b8fb8f000)) (by decide) (by decide) (by decide +kernel) (verified_append group1144_0 (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro))

def group1136_1States : List Position := (readCodes 6 0xf31e31d31c31f21e21).map (stepNumber 0xffffffffcccccccc nodeState1136)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group1136_1 : verifiedNodes 0xffffffffcccccccc target 6 group1136_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 3 [3074, 2054, 1120], .cut 3 [3074, 2054, 1120], .cut 6 [3074, 2054, 1120], .cut 13 [2, 2054, 1120], .cut 6 [3074, 2054, 1120], .cut 6 [3074, 2054, 1120]] (by decide +kernel)

def nodeState1145 : Position := ([0xcccccccc, 0x333300008c8c, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x333333338c8c8c8c, 0x5555555544444444], 56294136384652, 281470681795788, 3689348816240938124, 0)

def group1145_0States : List Position := (readCodes 2 0x331131).map (stepNumber 0xffffffffcccccccc nodeState1145)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group1145_0 : verifiedNodes 0xffffffffcccccccc target 5 group1145_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 4 [3074, 2054, 1120], .cut 3 [3074, 2054, 1120]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound1145 : excluded 0xffffffffcccccccc target 6 nodeState1145 :=
  joinSelected (ps := (group1145_0States ++ [])) (codes := (readCodes 49 0x69cbb069c7a049849869c4d84974974d8bab49c7977974dc7974dc4dc7977974dc4d879792678f78f69c78fc33c2392669c92669c8238664d88664d80007970007971d8b8f1e61e6b8f)) (by decide) (by decide) (by decide +kernel) (verified_append group1145_0 (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro))

def group1136_2States : List Position := (readCodes 1 0xd41).map (stepNumber 0xffffffffcccccccc nodeState1136)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group1136_2 : verifiedNodes 0xffffffffcccccccc target 6 group1136_2States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 61 [2053, 3136]] (by decide +kernel)

def nodeState1146 : Position := ([0xcccccccc, 0xcccc00004040, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x333333338c8c8c8c, 0x5555555544444444], 225176545411136, 281470681795788, 3689348816240938124, 2)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound1146 : excluded 0xffffffffcccccccc target 6 nodeState1146 :=
  joinSelected (ps := []) (codes := (readCodes 47 0x69cbb069c7a049849869c4d84974974d8bab49c7977974dc7974dc4dc7977974dc4d87971d829c9261d8833bb069cbb069c823bab4d8bab4d8ba7797ba779778f1e6b8fb8f1e6)) (by decide) (by decide) (by decide +kernel) (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro)

def nodeState1147 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x333300008c8c0000, 0x333333338c8c8c8c, 0x5555555544444444], 3689292522104553472, 281470681795788, 3689348816240938124, 3)

def group1147_0States : List Position := (readCodes 2 0x240140).map (stepNumber 0xffffffffcccccccc nodeState1147)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group1147_0 : verifiedNodes 0xffffffffcccccccc target 5 group1147_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 48 [3074, 2054, 1120], .cut 0 [3074, 2054, 1120]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound1147 : excluded 0xffffffffcccccccc target 6 nodeState1147 :=
  joinSelected (ps := (group1147_0States ++ [])) (codes := (readCodes 46 0x69c8231c71c769c92669c926c3349849869c4d80870874d89238664d84d886649c7977974dc7974dc4dc7977974dc4dc7977974dc4d879792678f78f69c1d8b8f000000b8f)) (by decide) (by decide) (by decide +kernel) (verified_append group1147_0 (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro))

def group1136_3States : List Position := (readCodes 5 0xc32f51e51d51c51).map (stepNumber 0xffffffffcccccccc nodeState1136)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group1136_3 : verifiedNodes 0xffffffffcccccccc target 6 group1136_3States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 33 [3074, 2054, 1120], .cut 73 [1061], .cut 15 [3074, 2054, 1120], .cut 34 [2112, 2054, 1120], .cut 50 [3074, 2054, 1120]] (by decide +kernel)

def nodeState1148 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0xfff0fff0ccc0ccc, 0x333333338c8c8c8c, 0x5555555544444444], 1152657617735912652, 71777214291247308, 1085102592520621068, 1)

def group1148_0States : List Position := (readCodes 2 0x254054).map (stepNumber 0xffffffffcccccccc nodeState1148)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group1148_0 : verifiedNodes 0xffffffffcccccccc target 5 group1148_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 161 [36], .cut 161 [3108]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound1148 : excluded 0xffffffffcccccccc target 6 nodeState1148 :=
  joinSelected (ps := (group1148_0States ++ [])) (codes := (readCodes 40 0x69c8231c71c769cb2e69cb2e82300082300049849869c4d80870874d8923bab49c49c9264dc8234dc4dca237974d84dc78f1d81d878fb8f1e61e6b8f)) (by decide) (by decide) (by decide +kernel) (verified_append group1148_0 (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro))

def group1136_4States : List Position := (readCodes 1 0xe32).map (stepNumber 0xffffffffcccccccc nodeState1136)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group1136_4 : verifiedNodes 0xffffffffcccccccc target 6 group1136_4States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 8 [3074, 2054, 1120]] (by decide +kernel)

def nodeState1149 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf000f000c000c00, 0xf0f0f0f0c0c0c0c, 0x333333338c8c8c8c, 0x5555555544444444], 1080880403444665344, 71777214291247308, 1085102592520621068, 3)

def group1149_0States : List Position := (readCodes 2 0x230130).map (stepNumber 0xffffffffcccccccc nodeState1149)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group1149_0 : verifiedNodes 0xffffffffcccccccc target 5 group1149_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 9 [3074, 2054, 1120], .cut 12 [2053, 1088]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound1149 : excluded 0xffffffffcccccccc target 6 nodeState1149 :=
  joinSelected (ps := (group1149_0States ++ [])) (codes := (readCodes 38 0x69c8231c71c749849869c4d80870874d892369c92669c926a2b823a2b823bab92679779769c797a2b8237974dc78f2dc2dc78fb8f000000b8f)) (by decide) (by decide) (by decide +kernel) (verified_append group1149_0 (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro))

def group1136_5States : List Position := (readCodes 1 0xc42).map (stepNumber 0xffffffffcccccccc nodeState1136)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group1136_5 : verifiedNodes 0xffffffffcccccccc target 6 group1136_5States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 81 [3074, 2054, 1120]] (by decide +kernel)

end Rowsffffffffcccccccch11

end SixInput128114
