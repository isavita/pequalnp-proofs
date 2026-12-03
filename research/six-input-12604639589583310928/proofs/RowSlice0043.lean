import RowSlice0042

namespace SixInput128114
open SynthesisBounds TableRestriction

namespace Rowsfffff0f0ccccc0c0h10
def group21_1States : List Position := (readCodes 1 0x643).map (stepNumber 0xfffff0f0ccccc0c0 nodeState21)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group21_1 : verifiedNodes 0xfffff0f0ccccc0c0 target 5 group21_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 2 [2051]] (by decide +kernel)

def nodeState23 : Position := ([0xccccc0c0, 0xff00f000cc00c0, 0xf0f00000c0c0000, 0x333330300000c0c0, 0x4040404040400000, 0x5555505044444040], 4629771061636890624, 3689345502463180992, 5787213826776645696, 3)

def group23_0States : List Position := (readCodes 2 0x240140).map (stepNumber 0xfffff0f0ccccc0c0 nodeState23)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group23_0 : verifiedNodes 0xfffff0f0ccccc0c0 target 4 group23_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 14 [100, 1061], .cut 7 [36]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound23 : excluded 0xfffff0f0ccccc0c0 target 5 nodeState23 :=
  joinSelected (ps := (group23_0States ++ [])) (codes := (readCodes 15 0x7a01c769c1c71d878f4974dc7977974dc907000000907)) (by decide) (by decide) (by decide +kernel) (verified_append group23_0 (show verifiedNodes 0xfffff0f0ccccc0c0 target 4 [] from True.intro))

def group21_2States : List Position := (readCodes 2 0xb54754).map (stepNumber 0xfffff0f0ccccc0c0 nodeState21)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group21_2 : verifiedNodes 0xfffff0f0ccccc0c0 target 5 group21_2States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 14 [100], .cut 1 [1, 133]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound21 : excluded 0xfffff0f0ccccc0c0 target 6 nodeState21 :=
  joinSelected (ps := (group21_0States ++ ([nodeState22] ++ (group21_1States ++ ([nodeState23] ++ (group21_2States ++ [])))))) (codes := (readCodes 54 0x1c71d8e3a1d878f69c78f78fe3a78f1d869c1d81d80001d878f00078f78f00078f1d80001d80000004974dc0004dc7970007977970007974dc0004dc1e60001e69070009079070009071e60001e6)) (by decide) (by decide) (by decide +kernel) (verified_append group21_0 (verified_append (show verifiedNodes 0xfffff0f0ccccc0c0 target 5 [nodeState22] from ⟨nodeBound22, True.intro⟩) (verified_append group21_1 (verified_append (show verifiedNodes 0xfffff0f0ccccc0c0 target 5 [nodeState23] from ⟨nodeBound23, True.intro⟩) (verified_append group21_2 (show verifiedNodes 0xfffff0f0ccccc0c0 target 5 [] from True.intro))))))

def group9_5States : List Position := (readCodes 3 0xe43d43c43).map (stepNumber 0xfffff0f0ccccc0c0 nodeState9)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group9_5 : verifiedNodes 0xfffff0f0ccccc0c0 target 6 group9_5States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 20 [], .cut 24 [], .cut 21 []] (by decide +kernel)

def nodeState24 : Position := ([0xccccc0c0, 0xff00f000cc00c0, 0xf0f00000c0c0000, 0x333330300000c0c0, 0x4444404044440000, 0x5555505044444040], 4919127337762816000, 3689345502463180992, 6148909171917209664, 3)

def group24_0States : List Position := (readCodes 9 0x442741641541441740640540440).map (stepNumber 0xfffff0f0ccccc0c0 nodeState24)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group24_0 : verifiedNodes 0xfffff0f0ccccc0c0 target 5 group24_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 2 [3075], .cut 1 [100, 1061], .cut 8 [133, 1088], .cut 1 [100, 3109], .cut 5 [67], .cut 18 [100, 1088], .cut 5 [67], .cut 18 [100, 1088], .cut 1 [1, 133]] (by decide +kernel)

def nodeState25 : Position := ([0xccccc0c0, 0xff00f000cc00c0, 0xf0f00000c0c0000, 0x333330300000c0c0, 0x4f4f40404c4c0000, 0x5555505044444040], 5714857097058582528, 1085086035421691904, 4919127337762816000, 1)

def group25_0States : List Position := (readCodes 2 0x341041).map (stepNumber 0xfffff0f0ccccc0c0 nodeState25)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group25_0 : verifiedNodes 0xfffff0f0ccccc0c0 target 4 group25_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 5 [67], .cut 18 [100, 1088]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound25 : excluded 0xfffff0f0ccccc0c0 target 5 nodeState25 :=
  joinSelected (ps := (group25_0States ++ [])) (codes := (readCodes 25 0x69c1c769c1c71c769c1c71d81d8c3378f78f69c1c74971c74d80007977970009074b34b3907)) (by decide) (by decide) (by decide +kernel) (verified_append group25_0 (show verifiedNodes 0xfffff0f0ccccc0c0 target 4 [] from True.intro))

def group24_1States : List Position := (readCodes 1 0x642).map (stepNumber 0xfffff0f0ccccc0c0 nodeState24)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group24_1 : verifiedNodes 0xfffff0f0ccccc0c0 target 5 group24_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 1 [2049, 133]] (by decide +kernel)

def nodeState26 : Position := ([0xccccc0c0, 0xff00f000cc00c0, 0xf0f00000c0c0000, 0x333330300000c0c0, 0x4040404040400000, 0x5555505044444040], 4629771061636890624, 1085086035421691904, 4919127337762816000, 3)

def group26_0States : List Position := (readCodes 2 0x240140).map (stepNumber 0xfffff0f0ccccc0c0 nodeState26)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group26_0 : verifiedNodes 0xfffff0f0ccccc0c0 target 4 group26_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 14 [100, 1061], .cut 7 [36]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound26 : excluded 0xfffff0f0ccccc0c0 target 5 nodeState26 :=
  joinSelected (ps := (group26_0States ++ [])) (codes := (readCodes 19 0x7a01c769c1c71d878f4981c769c1c74974dc7977974dc907000000907)) (by decide) (by decide) (by decide +kernel) (verified_append group26_0 (show verifiedNodes 0xfffff0f0ccccc0c0 target 4 [] from True.intro))

def group24_2States : List Position := (readCodes 4 0xb54754943543).map (stepNumber 0xfffff0f0ccccc0c0 nodeState24)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group24_2 : verifiedNodes 0xfffff0f0ccccc0c0 target 5 group24_2States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 2 [1027], .cut 22 [67], .cut 20 [], .cut 2 [3]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound24 : excluded 0xfffff0f0ccccc0c0 target 6 nodeState24 :=
  joinSelected (ps := (group24_0States ++ ([nodeState25] ++ (group24_1States ++ ([nodeState26] ++ (group24_2States ++ [])))))) (codes := (readCodes 42 0x69c00000078f4d80004d84970004974970004974d80004d84dc0004dc7970007977970007974dc0004dc9070009074b30004b34b30004b3907000907)) (by decide) (by decide) (by decide +kernel) (verified_append group24_0 (verified_append (show verifiedNodes 0xfffff0f0ccccc0c0 target 5 [nodeState25] from ⟨nodeBound25, True.intro⟩) (verified_append group24_1 (verified_append (show verifiedNodes 0xfffff0f0ccccc0c0 target 5 [nodeState26] from ⟨nodeBound26, True.intro⟩) (verified_append group24_2 (show verifiedNodes 0xfffff0f0ccccc0c0 target 5 [] from True.intro))))))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound9 : excluded 0xfffff0f0ccccc0c0 target 7 nodeState9 :=
  joinSelected (ps := (group9_0States ++ ([nodeState10] ++ (group9_1States ++ ([nodeState12] ++ (group9_2States ++ ([nodeState14] ++ (group9_3States ++ ([nodeState17] ++ (group9_4States ++ ([nodeState21] ++ (group9_5States ++ ([nodeState24] ++ []))))))))))))) (codes := (readCodes 160 0x1d81c71c700078f69c78f00078f1c71c70001d869c1d70004d869c4980004971c71c700049769c4970004d81c71c7000497c33497000c6678f78f000c66c3348700049778f4870004dc1c71c70007973cf3c70007971c71c70004dc3cf1cf0007971d8787000c7a78f787000c7a1d81d800079778f78f0007974974970004dcbbb4dc0004dc497497000797bbb6970001e61c71c70009079269070009071c71c70001e6926ba00004b378f78f00090792790700090778f9070004b39279170009074979070004b3c66c660004b3497c07000907c66907000b0f797b07000907ba7907000907797907000b0fba790f)) (by decide) (by decide) (by decide +kernel) (verified_append group9_0 (verified_append (show verifiedNodes 0xfffff0f0ccccc0c0 target 6 [nodeState10] from ⟨nodeBound10, True.intro⟩) (verified_append group9_1 (verified_append (show verifiedNodes 0xfffff0f0ccccc0c0 target 6 [nodeState12] from ⟨nodeBound12, True.intro⟩) (verified_append group9_2 (verified_append (show verifiedNodes 0xfffff0f0ccccc0c0 target 6 [nodeState14] from ⟨nodeBound14, True.intro⟩) (verified_append group9_3 (verified_append (show verifiedNodes 0xfffff0f0ccccc0c0 target 6 [nodeState17] from ⟨nodeBound17, True.intro⟩) (verified_append group9_4 (verified_append (show verifiedNodes 0xfffff0f0ccccc0c0 target 6 [nodeState21] from ⟨nodeBound21, True.intro⟩) (verified_append group9_5 (verified_append (show verifiedNodes 0xfffff0f0ccccc0c0 target 6 [nodeState24] from ⟨nodeBound24, True.intro⟩) (show verifiedNodes 0xfffff0f0ccccc0c0 target 6 [] from True.intro)))))))))))))

def group1_2States : List Position := (readCodes 25 0xc32f51e51d51c51d41941541f31b31e31d31c31831f21e21d21c21f50e50d50c50d40940540).map (stepNumber 0xfffff0f0ccccc0c0 nodeState1)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group1_2 : verifiedNodes 0xfffff0f0ccccc0c0 target 7 group1_2States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 0 [], .cut 1 [100], .cut 1 [100], .cut 0 [], .cut 0 [], .cut 8 [133], .cut 0 [], .cut 1 [100], .cut 1 [100], .cut 2 [], .cut 1 [100], .cut 6 [133], .cut 6 [133], .cut 2 [], .cut 2 [], .cut 2 [], .cut 2 [], .cut 2 [], .cut 1 [100], .cut 1 [100], .cut 2 [], .cut 2 [], .cut 8 [133], .cut 2 [], .cut 5 [67]] (by decide +kernel)

def nodeState27 : Position := ([0xc0c0, 0xccccc0c0, 0xff00f000cc00c0, 0xf0f00000c0c0000, 0xfff00f00ccc00c0, 0x3333303000000000, 0x5555505044444040], 1152641060636983488, 71777149866737856, 1085086035421691904, 1)

def group27_0States : List Position := (readCodes 24 0x954854454054b43743a62962b42742b32632b41741341641541841441041740640540440).map (stepNumber 0xfffff0f0ccccc0c0 nodeState27)

end Rowsfffff0f0ccccc0c0h10

end SixInput128114
