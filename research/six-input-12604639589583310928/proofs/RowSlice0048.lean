import RowSlice0047

namespace SixInput128114
open SynthesisBounds TableRestriction

namespace Rowsfffff0f0ccccc0c0h10
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group36_4 : verifiedNodes 0xfffff0f0ccccc0c0 target 7 group36_4States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 15 [2148]] (by decide +kernel)

def nodeState50 : Position := ([0xcccc0000, 0xccccc0c0, 0xff00f000cc00c0, 0xf0f00000c0c0000, 0x3333303000000000, 0x5050505040404040, 0x5555505044444040], 5787213826776645696, 1085086035421691904, 6148909171917209664, 3)

def group50_0States : List Position := (readCodes 20 0xb65765754654554454953553752652552452751651551451750650550450).map (stepNumber 0xfffff0f0ccccc0c0 nodeState50)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group50_0 : verifiedNodes 0xfffff0f0ccccc0c0 target 6 group50_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 7 [2084], .cut 2 [2051], .cut 7 [2084], .cut 2 [3], .cut 2 [3073], .cut 2 [], .cut 2 [3073], .cut 2 [], .cut 5 [2115], .cut 29 [], .cut 5 [2115], .cut 23 [], .cut 1 [2148, 1058], .cut 22 [2115], .cut 1 [2148], .cut 1 [2148, 3106], .cut 1 [2148], .cut 1 [2148, 3106], .cut 14 [2148], .cut 1 [2148, 34]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound50 : excluded 0xfffff0f0ccccc0c0 target 7 nodeState50 :=
  joinSelected (ps := (group50_0States ++ [])) (codes := (readCodes 66 0x1c7c74e3ac3492769c69c927e3a927c7469c69cc33000c33927000927927000927c33000c330000004974dc0004dc7970007977970007974dc0004dc1e80001e8b8f000b8fb8f000b8f1e80001e81d80001d878f00078f78f00078f1d80001d8)) (by decide) (by decide) (by decide +kernel) (verified_append group50_0 (show verifiedNodes 0xfffff0f0ccccc0c0 target 6 [] from True.intro))

def group36_5States : List Position := (readCodes 4 0xf54e54d54c54).map (stepNumber 0xfffff0f0ccccc0c0 nodeState36)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group36_5 : verifiedNodes 0xfffff0f0ccccc0c0 target 7 group36_5States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 1 [2148], .cut 1 [2148], .cut 1 [2148], .cut 1 [2148]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound36 : excluded 0xfffff0f0ccccc0c0 target 8 nodeState36 :=
  joinSelected (ps := (group36_0States ++ ([nodeState37] ++ (group36_1States ++ ([nodeState45] ++ (group36_2States ++ ([nodeState47] ++ (group36_3States ++ ([nodeState48] ++ (group36_4States ++ ([nodeState50] ++ (group36_5States ++ [])))))))))))) (codes := (readCodes 204 0xc749269260009271c71c7000927926926000c741c71c70004d869c4980004971c71c700049769c4970004d81c71c7000497c33497000c66927c66000c66c33c660004979274970004dc1c71c70007973cf3c70007971c71c70004dc3cf1cf000797927797000c7ae3bc7a000c7a927927000797e3b7970007974974970004dcbbb4dc0004dc497497000797bbb6970001e81c71c7000b8f926b8f000b8f1c71c70001e8926926000000000907000b8f497b8f000000c66c66000000497497000b8fc66b8f000b8f797b870001e8ba7b870001e8797797000b8fba7b8f0001d869c1d700078f1c71c700078f69c78f0001d81c71c700000000000000078f497487000000c6648700000049749700078fc6678f00078f79778f0001d8ba71d80001d879778700078fba77870000000004b3)) (by decide) (by decide) (by decide +kernel) (verified_append group36_0 (verified_append (show verifiedNodes 0xfffff0f0ccccc0c0 target 7 [nodeState37] from ⟨nodeBound37, True.intro⟩) (verified_append group36_1 (verified_append (show verifiedNodes 0xfffff0f0ccccc0c0 target 7 [nodeState45] from ⟨nodeBound45, True.intro⟩) (verified_append group36_2 (verified_append (show verifiedNodes 0xfffff0f0ccccc0c0 target 7 [nodeState47] from ⟨nodeBound47, True.intro⟩) (verified_append group36_3 (verified_append (show verifiedNodes 0xfffff0f0ccccc0c0 target 7 [nodeState48] from ⟨nodeBound48, True.intro⟩) (verified_append group36_4 (verified_append (show verifiedNodes 0xfffff0f0ccccc0c0 target 7 [nodeState50] from ⟨nodeBound50, True.intro⟩) (verified_append group36_5 (show verifiedNodes 0xfffff0f0ccccc0c0 target 7 [] from True.intro))))))))))))

def nodeState51 : Position := ([0xcccc0000, 0xccccc0c0, 0xf0f00000c0c0, 0xff00f000cc00c0, 0xf0f00000c0c0000, 0x3333303000000000, 0x5555505044444040], 3435921408, 3435970752, 264913582866624, 2)

def group51_0States : List Position := (readCodes 22 0xf40b40e40a40d40940c40840f30b30e30a30d30930c30830d20920520f10b10710).map (stepNumber 0xfffff0f0ccccc0c0 nodeState51)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group51_0 : verifiedNodes 0xfffff0f0ccccc0c0 target 7 group51_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 0 [], .cut 1 [100], .cut 2 [], .cut 2 [], .cut 1 [1124], .cut 2 [], .cut 1 [2146], .cut 3 [2181], .cut 11 [], .cut 30 [], .cut 11 [], .cut 11 [2181], .cut 1 [98], .cut 5 [2115], .cut 1 [36], .cut 6 [2181], .cut 2 [], .cut 2 [], .cut 7 [], .cut 7 [2084], .cut 1 [3108], .cut 2 []] (by decide +kernel)

def nodeState52 : Position := ([0xccccc0c0, 0xf0f00000c0c0, 0xff00f000cc00c0, 0xf0f00000c0c0000, 0x33333030cccc0000, 0x5555505044444040], 3689345505899053056, 3435921408, 3689345502463131648, 1)

def group52_0States : List Position := (readCodes 25 0xc50f40740e40d40540c40f30e30a30d30930c30f20e20d20c20f10710e10610d10510c10410).map (stepNumber 0xfffff0f0ccccc0c0 nodeState52)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group52_0 : verifiedNodes 0xfffff0f0ccccc0c0 target 6 group52_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 2 [], .cut 2 [], .cut 2 [], .cut 2 [], .cut 1 [2148], .cut 1 [2148], .cut 2 [], .cut 2 [], .cut 1 [2148], .cut 1 [2148], .cut 2 [], .cut 1 [2148], .cut 6 [2181, 1088], .cut 2 [], .cut 2 [], .cut 30 [], .cut 2 [], .cut 2 [], .cut 1 [2148], .cut 1 [], .cut 1 [2148], .cut 2 [], .cut 1 [], .cut 1 [2148], .cut 2 []] (by decide +kernel)

def group52_1States : List Position := (readCodes 25 0x951c51851f41b41e41a41d41941c41841d31931531f21b21e21a21d21921c21821f50e50d50).map (stepNumber 0xfffff0f0ccccc0c0 nodeState52)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group52_1 : verifiedNodes 0xfffff0f0ccccc0c0 target 6 group52_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 2 [], .cut 8 [2181, 1088], .cut 2 [], .cut 5 [2115], .cut 5 [2115], .cut 30 [], .cut 0 [1060], .cut 4 [2181, 1088], .cut 4 [2181, 1088], .cut 5 [2115], .cut 5 [2115], .cut 0 [1060], .cut 7 [2084], .cut 0 [1060], .cut 1 [2148], .cut 1 [2148], .cut 2 [], .cut 2 [], .cut 1 [2148], .cut 1 [2148], .cut 1 [2148], .cut 1 [2148], .cut 0 [1060], .cut 0 [1060], .cut 30 []] (by decide +kernel)

def group52_2States : List Position := (readCodes 25 0xf53e53d53c53f43e43d43c43f52e52d52c52f42e42d42c42f32e32d32c32f51b51e51a51d51).map (stepNumber 0xfffff0f0ccccc0c0 nodeState52)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group52_2 : verifiedNodes 0xfffff0f0ccccc0c0 target 6 group52_2States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 0 [1060], .cut 0 [1060], .cut 0 [1060], .cut 30 [], .cut 0 [1060], .cut 5 [2115], .cut 30 [], .cut 5 [2115], .cut 10 [2148], .cut 5 [2115], .cut 30 [], .cut 5 [2115], .cut 30 [], .cut 5 [2115], .cut 12 [2181, 1088], .cut 13 [2181, 1088], .cut 23 [], .cut 2 [], .cut 2 [], .cut 2 [], .cut 7 [2084], .cut 14 [2148], .cut 30 [], .cut 15 [2148], .cut 30 []] (by decide +kernel)

def group52_3States : List Position := (readCodes 4 0xf54e54d54c54).map (stepNumber 0xfffff0f0ccccc0c0 nodeState52)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group52_3 : verifiedNodes 0xfffff0f0ccccc0c0 target 6 group52_3States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 31 [], .cut 31 [], .cut 31 [], .cut 31 []] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound52 : excluded 0xfffff0f0ccccc0c0 target 7 nodeState52 :=
  joinSelected (ps := (group52_0States ++ (group52_1States ++ (group52_2States ++ (group52_3States ++ []))))) (codes := (readCodes 228 0xc7469c69c0009271c71c700092769c69c000c741c71c70004d869c4980004971c71c700049769c4970004d81c71c7000fbbc33c33000497927497000497c33497000fbb9279270004dc1c71c70007973cf3c70007971c71c70004dc3cf1cf000ba7927927000797e3b797000797927797000ba7e3bb270007974974970004dcfbb4dc0004dc497497000797fbb6970000001c71c700000069c69c0000001c71c700000069c69c000000927927000000c33c3300000092778f000000c3378f000000000c66000000ba7ba7000000797797000000ba7ba70000007977970001e81c71c7000b8f926b8f000b8f1c71c70001e8926d18000b8f000b8f000d17927d17000d17000907000b8f927907000b8f497b8f000000c764f6000000497497000b8fc76b8f000b8f797b87000d17ba7b87000d17797797000b8fba7b8f000d17000f8f000b8f000b8f000b8f000b8f000d17000917)) (by decide) (by decide) (by decide +kernel) (verified_append group52_0 (verified_append group52_1 (verified_append group52_2 (verified_append group52_3 (show verifiedNodes 0xfffff0f0ccccc0c0 target 6 [] from True.intro)))))

def group51_1States : List Position := (readCodes 9 0xe60a60d60960c60860d50950550).map (stepNumber 0xfffff0f0ccccc0c0 nodeState51)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group51_1 : verifiedNodes 0xfffff0f0ccccc0c0 target 7 group51_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 30 [], .cut 1 [2148], .cut 1 [2148], .cut 30 [], .cut 30 [], .cut 8 [], .cut 30 [], .cut 8 [], .cut 8 [2181]] (by decide +kernel)

def nodeState53 : Position := ([0xccccc0c0, 0xf0f00000c0c0, 0xff00f000cc00c0, 0xf0f00000c0c0000, 0x3333303000000000, 0x5555505000004040, 0x5555505044444040], 6148909170771902528, 3435921408, 6148909171917209664, 3)

def group53_0States : List Position := (readCodes 25 0x761a61961561751a51651951551151451a41941931531660460750650550450940540610410).map (stepNumber 0xfffff0f0ccccc0c0 nodeState53)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group53_0 : verifiedNodes 0xfffff0f0ccccc0c0 target 6 group53_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 2 [3], .cut 1 [2148, 3104], .cut 2 [3], .cut 1 [2148, 3104], .cut 8 [133], .cut 1 [1028], .cut 8 [2181], .cut 1 [3076], .cut 2 [3], .cut 8 [2181, 3104], .cut 0 [3076], .cut 7 [2084, 3104], .cut 1 [2148, 3104], .cut 1 [2148, 3104], .cut 1 [3], .cut 2 [], .cut 2 [], .cut 2 [3], .cut 1 [2051], .cut 0 [3076], .cut 2 [], .cut 0 [3076], .cut 30 [], .cut 0 [3076], .cut 0 [3076]] (by decide +kernel)

end Rowsfffff0f0ccccc0c0h10

end SixInput128114
