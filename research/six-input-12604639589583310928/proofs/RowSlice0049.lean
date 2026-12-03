import RowSlice0048

namespace SixInput128114
open SynthesisBounds TableRestriction

namespace Rowsfffff0f0ccccc0c0h10
def group53_1States : List Position := (readCodes 18 0xb65765764564754654554454753653553453762562752652552452).map (stepNumber 0xfffff0f0ccccc0c0 nodeState53)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group53_1 : verifiedNodes 0xfffff0f0ccccc0c0 target 6 group53_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 3 [3], .cut 11 [1027], .cut 3 [2051], .cut 11 [3075], .cut 12 [2181, 1056], .cut 23 [], .cut 15 [3108], .cut 7 [2049], .cut 15 [36], .cut 2 [3], .cut 1 [], .cut 1 [2148, 3104], .cut 1 [], .cut 1 [2148, 3104], .cut 1 [2148, 3104], .cut 1 [2148, 3104], .cut 30 [], .cut 8 [2181]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound53 : excluded 0xfffff0f0ccccc0c0 target 7 nodeState53 :=
  joinSelected (ps := (group53_0States ++ (group53_1States ++ []))) (codes := (readCodes 225 0x1c7c74000c7492769c69c927000927c7469c69cc74000c74927000927927000927c74000c744d869c4984977a049749769c4974d87a04d7497000497fbb000fbbfbb000fbb497000497497c33497c76927927c76c33c334979274974dc00049c79769c7977970007974dc69c798797000797ba7000ba7ba7000ba7797000797797927797c7ae3bc7ac7a927927797e3b7977974974974dcfbb4dc4dc497497797fbb6971d80001d800069c69c0000001d71d869c1d71d800078f00000078f0000000001d80001d81d89271d8000c33c330009279271d8c331d80000003dc3e0ba71e01d87977971d8ba71d83e07977971e869c69cb8f000b8fb8f69cb8f1e80001e81e80001e8b8f000b8fb8f000b8f1e80001e8000000907b8f497b8f4f4c764f44f4497497b8fc76b8fb8f797b871e8ba7b871e8797797b8fba7b8f4f41d8f8fb8f000b8fb8f1d8b8f4f40004f4)) (by decide) (by decide) (by decide +kernel) (verified_append group53_0 (verified_append group53_1 (show verifiedNodes 0xfffff0f0ccccc0c0 target 6 [] from True.intro)))

def group51_2States : List Position := (readCodes 25 0xd32932c32832f61e61d61c61d51951551f41e41a41d41941c41f31e31d31c31f21b21721f60).map (stepNumber 0xfffff0f0ccccc0c0 nodeState51)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group51_2 : verifiedNodes 0xfffff0f0ccccc0c0 target 7 group51_2States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 30 [], .cut 2 [], .cut 2 [], .cut 2 [], .cut 1 [2148], .cut 1 [2148], .cut 2 [], .cut 1 [2148], .cut 6 [2181], .cut 2 [], .cut 2 [], .cut 30 [], .cut 2 [], .cut 2 [], .cut 2 [], .cut 1 [2148], .cut 1 [2148], .cut 2 [], .cut 2 [], .cut 8 [2181], .cut 2 [], .cut 5 [2115], .cut 5 [2115], .cut 30 [], .cut 0 []] (by decide +kernel)

def group51_3States : List Position := (readCodes 25 0xd43c43f62b62e62a62d62962c62862f52b52e52a52d52952c52852d42942542f32b32e32a32).map (stepNumber 0xfffff0f0ccccc0c0 nodeState51)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group51_3 : verifiedNodes 0xfffff0f0ccccc0c0 target 7 group51_3States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 4 [2181], .cut 4 [2181], .cut 5 [2115], .cut 5 [2115], .cut 0 [], .cut 7 [2084], .cut 0 [], .cut 1 [2148], .cut 1 [2148], .cut 1 [2148], .cut 1 [2148], .cut 1 [2148], .cut 1 [2148], .cut 1 [2148], .cut 1 [2148], .cut 0 [], .cut 0 [], .cut 30 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 30 [], .cut 0 [], .cut 5 [2115], .cut 30 []] (by decide +kernel)

def group51_4States : List Position := (readCodes 22 0xf65e65d65c65f64e64d64c64f54e54d54c54f63e63d63c63f53e53d53c53f43e43).map (stepNumber 0xfffff0f0ccccc0c0 nodeState51)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group51_4 : verifiedNodes 0xfffff0f0ccccc0c0 target 7 group51_4States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 5 [2115], .cut 10 [2148], .cut 1 [2148], .cut 1 [2148], .cut 1 [2148], .cut 1 [2148], .cut 5 [2115], .cut 12 [2181], .cut 13 [2181], .cut 23 [], .cut 1 [2148], .cut 1 [2148], .cut 1 [2148], .cut 1 [2148], .cut 14 [2148], .cut 30 [], .cut 15 [2148], .cut 30 [], .cut 1 [2148], .cut 1 [2148], .cut 1 [2148], .cut 1 [2148]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound51 : excluded 0xfffff0f0ccccc0c0 target 8 nodeState51 :=
  joinSelected (ps := (group51_0States ++ ([nodeState52] ++ (group51_1States ++ ([nodeState53] ++ (group51_2States ++ (group51_3States ++ (group51_4States ++ [])))))))) (codes := (readCodes 264 0xc749269260009271c71c7000927926926000c741c71c70004d869c4980004971c71c700049769c4970004d81c71c7000497c33497000c76927927000c76c33c330004979274970004dc1c71c70007973cf3c70007971c71c70004dc3cf1cf000797927797000c7ae3bc7a000c7a927927000797e3b7970007974974970004dcfbb4dc0004dc497497000797fbb6970000001c71c700000069c69c0000001c71c700000069c69c000000927927000000c33c33000000927927000000c33d27000000000c66000000ba7ba7000000797797000000ba7ba70000007977970001e81c71c7000b8f926b8f000b8f1c71c70001e8926926000000000907000b8f497b8f000000c76c76000000497497000b8fc76b8f000b8f797b870001e8ba7b870001e8797797000b8fba7b8f000000000f8f00000069c69c0000001c71c700000069c69c0000001c71c7000000000000000000497497000000c76c76000000497497000000c76c76000000797797000000ba7ba7000000797797000000ba7ba700000000078f0000000004b3)) (by decide) (by decide) (by decide +kernel) (verified_append group51_0 (verified_append (show verifiedNodes 0xfffff0f0ccccc0c0 target 7 [nodeState52] from ⟨nodeBound52, True.intro⟩) (verified_append group51_1 (verified_append (show verifiedNodes 0xfffff0f0ccccc0c0 target 7 [nodeState53] from ⟨nodeBound53, True.intro⟩) (verified_append group51_2 (verified_append group51_3 (verified_append group51_4 (show verifiedNodes 0xfffff0f0ccccc0c0 target 7 [] from True.intro))))))))

def group0_1States : List Position := (readCodes 7 0xd30c30f20e20d20c20f10).map (stepNumber 0xfffff0f0ccccc0c0 nodeState0)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group0_1 : verifiedNodes 0xfffff0f0ccccc0c0 target 8 group0_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 2 [], .cut 1 [], .cut 1 [], .cut 11 [], .cut 1 [], .cut 6 [], .cut 2 []] (by decide +kernel)

def nodeState54 : Position := ([0xc0c0c0c0, 0xccccc0c0, 0xf0f00000c0c0, 0xff00f000cc00c0, 0xf0f00000c0c0000, 0x3333303000000000, 0x5555505044444040], 3233857728, 3435970752, 1085086035421691904, 2)

def group54_0States : List Position := (readCodes 25 0x940540f30b30e30a30d30930c30830f20b20e20a20620220d20920c20820420020f10b10710).map (stepNumber 0xfffff0f0ccccc0c0 nodeState54)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group54_0 : verifiedNodes 0xfffff0f0ccccc0c0 target 7 group54_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 6 [], .cut 1 [36], .cut 6 [], .cut 1 [100], .cut 2 [], .cut 1 [100], .cut 2 [], .cut 2 [], .cut 2 [], .cut 7 [], .cut 7 [36], .cut 7 [], .cut 7 [36], .cut 1 [3172], .cut 2 [], .cut 1 [2082], .cut 3 [2117], .cut 11 [], .cut 34 [], .cut 11 [], .cut 11 [2117], .cut 1 [34], .cut 5 [2083], .cut 2 [], .cut 1 [1060]] (by decide +kernel)

def group54_1States : List Position := (readCodes 25 0xc32f61e61d61c61d51951551151f41b41741f60b60e60a60d60960c60860d50950550150d40).map (stepNumber 0xfffff0f0ccccc0c0 nodeState54)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group54_1 : verifiedNodes 0xfffff0f0ccccc0c0 target 7 group54_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 2 [], .cut 35 [], .cut 9 [], .cut 1 [2084], .cut 1 [2084], .cut 26 [], .cut 9 [], .cut 8 [], .cut 36 [], .cut 8 [], .cut 8 [2117], .cut 9 [], .cut 9 [], .cut 6 [], .cut 6 [], .cut 6 [], .cut 35 [], .cut 2 [], .cut 1 [2084], .cut 1 [2084], .cut 2 [], .cut 2 [], .cut 8 [2117], .cut 2 [], .cut 5 [2083]] (by decide +kernel)

def group54_2States : List Position := (readCodes 25 0xc63f53e53d53c53f43e43d43c43f62e62d62c62f52e52a52d52952c52d42942542f32e32d32).map (stepNumber 0xfffff0f0ccccc0c0 nodeState54)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group54_2 : verifiedNodes 0xfffff0f0ccccc0c0 target 7 group54_2States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 30 [], .cut 4 [2117], .cut 5 [2083], .cut 7 [36], .cut 7 [36], .cut 7 [36], .cut 1 [2084], .cut 1 [2084], .cut 1 [2084], .cut 1 [2084], .cut 1 [2084], .cut 1 [2084], .cut 0 [2116], .cut 30 [], .cut 0 [2116], .cut 30 [], .cut 5 [2083], .cut 9 [], .cut 5 [2083], .cut 10 [2084], .cut 1 [2084], .cut 1 [2084], .cut 1 [2084], .cut 1 [2084], .cut 5 [2083]] (by decide +kernel)

def group54_3States : List Position := (readCodes 2 0xe63d63).map (stepNumber 0xfffff0f0ccccc0c0 nodeState54)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group54_3 : verifiedNodes 0xfffff0f0ccccc0c0 target 7 group54_3States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 12 [2117], .cut 13 [2117]] (by decide +kernel)

def nodeState55 : Position := ([0xc0c0c0c0, 0xccccc0c0, 0xf0f00000c0c0, 0xff00f000cc00c0, 0xf0f00000c0c0000, 0x3333303000000000, 0x5500500044004000, 0x5555505044444040], 6124983455294963712, 71777149866737856, 6148909171917209664, 3)

def group55_0States : List Position := (readCodes 4 0x360260160060).map (stepNumber 0xfffff0f0ccccc0c0 nodeState55)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group55_0 : verifiedNodes 0xfffff0f0ccccc0c0 target 6 group55_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 11 [], .cut 34 [], .cut 11 [2117], .cut 11 [3075]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound55 : excluded 0xfffff0f0ccccc0c0 target 7 nodeState55 :=
  joinSelected (ps := (group55_0States ++ [])) (codes := (readCodes 34 0x3cf9261c79261c7927e3be3b927c361c7fbb1c7c76fbbfbbc76c33927c339277971d878f78f1d84b36bb6bb4b3000000000000)) (by decide) (by decide) (by decide +kernel) (verified_append group55_0 (show verifiedNodes 0xfffff0f0ccccc0c0 target 6 [] from True.intro))

def group54_4States : List Position := (readCodes 12 0xf65e65d65c65f64e64d64c64f54e54d54c54).map (stepNumber 0xfffff0f0ccccc0c0 nodeState54)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group54_4 : verifiedNodes 0xfffff0f0ccccc0c0 target 7 group54_4States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 1 [2084], .cut 1 [2084], .cut 1 [2084], .cut 1 [2084], .cut 14 [2084], .cut 9 [], .cut 15 [2084], .cut 9 [], .cut 1 [2084], .cut 1 [2084], .cut 1 [2084], .cut 1 [2084]] (by decide +kernel)

end Rowsfffff0f0ccccc0c0h10

end SixInput128114
