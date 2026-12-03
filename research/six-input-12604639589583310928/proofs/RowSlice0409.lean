import RowSlice0408

namespace SixInput128114
open SynthesisBounds TableRestriction

namespace Rowsffffffffcccccccch11
def nodeState1014 : Position := ([0xcccccccc, 0xffff0000cccc, 0xffffff00cccccc, 0xf0f0f0f0c0c0c0c, 0x3333333300000000, 0x5000500040004000, 0x5050505040404040, 0x5555555544444444], 5764695485038215168, 71777214291247308, 5787213826776645696, 3)

def group1014_0States : List Position := (readCodes 6 0x153172262162252032).map (stepNumber 0xffffffffcccccccc nodeState1014)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group1014_0 : verifiedNodes 0xffffffffcccccccc target 6 group1014_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 6 [67, 3107, 3077], .cut 4 [3074], .cut 43 [3074, 3076], .cut 77 [1026], .cut 45 [1088, 1028], .cut 27 [1124, 2148]] (by decide +kernel)

def nodeState1015 : Position := ([0xcccccccc, 0xffff0000cccc, 0xffffff00cccccc, 0xf0f0f0f0c0c0c0c, 0x5050505040404040, 0x5555555544444444, 0x7333733340004000], 8301105202128240640, 3689348813882916864, 5764695485038215168, 1)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound1015 : excluded 0xffffffffcccccccc target 6 nodeState1015 :=
  joinSelected (ps := []) (codes := (readCodes 25 0x69c82482369c9278239278231c74d88668234d84dcc7a7977971d88338231d80a390f907907)) (by decide) (by decide) (by decide +kernel) (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro)

def group1014_1States : List Position := (readCodes 2 0x375365).map (stepNumber 0xffffffffcccccccc nodeState1014)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group1014_1 : verifiedNodes 0xffffffffcccccccc target 6 group1014_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 8 [1124], .cut 26 [1124, 36]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound1014 : excluded 0xffffffffcccccccc target 7 nodeState1014 :=
  joinSelected (ps := (group1014_0States ++ ([nodeState1015] ++ (group1014_1States ++ [])))) (codes := (readCodes 52 0x1c700000082469c82369c823927927823823b2700082349869c4d80870004d88668234d849c49c0004dc4dc0000004dc4dc0007977974dcc7a8234dc4d84dc4d80001d8bb7ba71d80a3b8fb87b87)) (by decide) (by decide) (by decide +kernel) (verified_append group1014_0 (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState1015] from ⟨nodeBound1015, True.intro⟩) (verified_append group1014_1 (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro))))

def group1005_3States : List Position := (readCodes 6 0x963563163863463063).map (stepNumber 0xffffffffcccccccc nodeState1005)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group1005_3 : verifiedNodes 0xffffffffcccccccc target 7 group1005_3States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 34 [2112], .cut 43 [3074], .cut 34 [2112], .cut 34 [1124], .cut 34 [1124], .cut 43 [3074]] (by decide +kernel)

def nodeState1016 : Position := ([0xcccccccc, 0xffff0000cccc, 0xafafaf008c8c8c, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x3333333300000000, 0x5555555544444444], 49451287087713420, 72057589756382412, 5787213826776645696, 2)

def group1016_0States : List Position := (readCodes 25 0x562862b52a52952852b42a42942842b32732a32932532132832721621521421720620520420).map (stepNumber 0xffffffffcccccccc nodeState1016)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group1016_0 : verifiedNodes 0xffffffffcccccccc target 6 group1016_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 164 [2053], .cut 71 [3077], .cut 164 [5], .cut 71 [1029], .cut 6 [2052], .cut 8 [1124], .cut 6 [4], .cut 8 [3172], .cut 8 [], .cut 4 [], .cut 4 [3074, 2052], .cut 4 [], .cut 4 [], .cut 8 [1124, 3107, 2049], .cut 8 [], .cut 6 [67], .cut 27 [], .cut 27 [], .cut 6 [3139], .cut 16 [], .cut 16 [1091, 3106, 2049], .cut 16 [1091, 3106, 2049], .cut 16 [], .cut 26 [], .cut 45 [1088, 5]] (by decide +kernel)

def group1016_1States : List Position := (readCodes 5 0xb62762362a62962).map (stepNumber 0xffffffffcccccccc nodeState1016)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group1016_1 : verifiedNodes 0xffffffffcccccccc target 6 group1016_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 56 [1028], .cut 56 [2052], .cut 26 [], .cut 26 [1124, 2080], .cut 26 []] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound1016 : excluded 0xffffffffcccccccc target 7 nodeState1016 :=
  joinSelected (ps := (group1016_0States ++ (group1016_1States ++ []))) (codes := (readCodes 108 0x864e3a82482369c69c823e3a82386469c69c4d869c498fbb7a0498fbb69c69c4d87a04d84d88234d88669278668668238234d89274d800000000000069c69c0000001c700069c1c70008238230009279270008238230009279270004d8087000fbb0870004d84d8000fbbfbb0000004dc00079779700000000000079779778f00078f1d80001d81d80001d878f00078fb8f000b8f0a30000a30a30000a3b8f000b8f)) (by decide) (by decide) (by decide +kernel) (verified_append group1016_0 (verified_append group1016_1 (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro)))

def group1005_4States : List Position := (readCodes 1 0x663).map (stepNumber 0xffffffffcccccccc nodeState1005)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group1005_4 : verifiedNodes 0xffffffffcccccccc target 7 group1005_4States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 43 [3074]] (by decide +kernel)

def nodeState1017 : Position := ([0xcccccccc, 0xffff0000cccc, 0xafafaf008c8c8c, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x3333333300000000, 0x5050505040404040, 0x5555555544444444], 49451287087713420, 72057589756382412, 5787213826776645696, 2)

def group1017_0States : List Position := (readCodes 6 0x372172162242042132).map (stepNumber 0xffffffffcccccccc nodeState1017)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group1017_0 : verifiedNodes 0xffffffffcccccccc target 6 group1017_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 4 [3074], .cut 6 [67, 3107], .cut 27 [], .cut 34 [1124], .cut 56 [3074, 1061], .cut 26 []] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound1017 : excluded 0xffffffffcccccccc target 7 nodeState1017 :=
  joinSelected (ps := (group1017_0States ++ [])) (codes := (readCodes 42 0x7a082469c82369c82392792782349869c4d8fbb4d88668234d800069c00069c0008239278239274d80004d80004dc79700079778f1d81d878fb8f0a30a3b8f)) (by decide) (by decide) (by decide +kernel) (verified_append group1017_0 (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro))

def group1005_5States : List Position := (readCodes 11 0xb76776765665565465964564b63763363).map (stepNumber 0xffffffffcccccccc nodeState1005)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group1005_5 : verifiedNodes 0xffffffffcccccccc target 7 group1005_5States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 34 [], .cut 34 [1124], .cut 34 [2112], .cut 1 [1124, 1059], .cut 27 [1124], .cut 64 [1124], .cut 16 [1091, 3106], .cut 64 [1124], .cut 64 [1124, 3107], .cut 26 [1124], .cut 1 [1124, 35]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound1005 : excluded 0xffffffffcccccccc target 8 nodeState1005 :=
  joinSelected (ps := (group1005_0States ++ ([nodeState1006] ++ (group1005_1States ++ ([nodeState1011] ++ (group1005_2States ++ ([nodeState1014] ++ (group1005_3States ++ ([nodeState1016] ++ (group1005_4States ++ ([nodeState1017] ++ (group1005_5States ++ [])))))))))))) (codes := (readCodes 78 0x1c7864e3a82482369c69c823e3a82386469c69c823000823927000927927000927823000823000000087000000000000000000000000000000000000000000000ba7000ba7ba7000ba70000000001d80001d80000000000000000001d80001d80a30000a3b8f000b8fb8f000b8f0a30000a3)) (by decide) (by decide) (by decide +kernel) (verified_append group1005_0 (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState1006] from ⟨nodeBound1006, True.intro⟩) (verified_append group1005_1 (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState1011] from ⟨nodeBound1011, True.intro⟩) (verified_append group1005_2 (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState1014] from ⟨nodeBound1014, True.intro⟩) (verified_append group1005_3 (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState1016] from ⟨nodeBound1016, True.intro⟩) (verified_append group1005_4 (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState1017] from ⟨nodeBound1017, True.intro⟩) (verified_append group1005_5 (show verifiedNodes 0xffffffffcccccccc target 7 [] from True.intro))))))))))))

def group989_5States : List Position := (readCodes 4 0xf65e65d65c65).map (stepNumber 0xffffffffcccccccc nodeState989)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group989_5 : verifiedNodes 0xffffffffcccccccc target 8 group989_5States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 64 [1124], .cut 66 [1124], .cut 64 [1124], .cut 64 [1124]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound989 : excluded 0xffffffffcccccccc target 9 nodeState989 :=
  joinSelected (ps := (group989_0States ++ (group989_1States ++ ([nodeState990] ++ (group989_2States ++ (group989_3States ++ ([nodeState999] ++ (group989_4States ++ ([nodeState1005] ++ (group989_5States ++ [])))))))))) (codes := (readCodes 224 0x8649268240008231c71c70008239268230008641c71c70004d869c4980000871c708700008769c0870004d81c70c70000878230870008669278660008668238230000879270870000001c71c700000069c69c0000001c71c700000069c69c000000823823000000e3be3b000000823823000000e3be3b000000087087000000fbbfbb000000087087000000fbbfbb0000001c71c7000ba73cf3c7000ba71c71c70000003cf1cf000ba7823823000000a2b82b000000823823000ba7a2ba23000ba708708700000028f08f000000087087000ba728f2870000000007970001d81c71c700000069c69c0000001c71c70001d869c1d70001d88231d8000000c338330000008238230001d8c331d80001d80870870000004970970000000870870001d849748700000000078f000000ba7ba70001d80001d80006bb0006bb000b8f000b8f000b8f000b8f0006bb0006bb)) (by decide) (by decide) (by decide +kernel) (verified_append group989_0 (verified_append group989_1 (verified_append (show verifiedNodes 0xffffffffcccccccc target 8 [nodeState990] from ⟨nodeBound990, True.intro⟩) (verified_append group989_2 (verified_append group989_3 (verified_append (show verifiedNodes 0xffffffffcccccccc target 8 [nodeState999] from ⟨nodeBound999, True.intro⟩) (verified_append group989_4 (verified_append (show verifiedNodes 0xffffffffcccccccc target 8 [nodeState1005] from ⟨nodeBound1005, True.intro⟩) (verified_append group989_5 (show verifiedNodes 0xffffffffcccccccc target 8 [] from True.intro))))))))))

end Rowsffffffffcccccccch11

end SixInput128114
