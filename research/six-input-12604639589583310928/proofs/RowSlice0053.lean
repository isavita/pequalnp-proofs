import RowSlice0052

namespace SixInput128114
open SynthesisBounds TableRestriction

namespace Rowsfffff0f0ccccc0c0h10
def group62_4States : List Position := (readCodes 9 0xe63d63c63f53e53d53c53f43e43).map (stepNumber 0xfffff0f0ccccc0c0 nodeState62)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group62_4 : verifiedNodes 0xfffff0f0ccccc0c0 target 7 group62_4States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 5 [3], .cut 10 [4], .cut 1 [4], .cut 1 [4], .cut 1 [4], .cut 1 [4], .cut 5 [3], .cut 12 [2053], .cut 13 [5]] (by decide +kernel)

def nodeState71 : Position := ([0x44444040, 0xccccc0c0, 0xf0f00000c0c0, 0xff00f000cc00c0, 0xf0f00000c0c0000, 0x3333303000000000, 0x5500500044004000, 0x5555505044444040], 6124983455294963712, 71777149866737856, 6148909171917209664, 3)

def group71_0States : List Position := (readCodes 6 0x261161360260160060).map (stepNumber 0xfffff0f0ccccc0c0 nodeState71)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group71_0 : verifiedNodes 0xfffff0f0ccccc0c0 target 6 group71_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 3 [5], .cut 1 [], .cut 1 [2], .cut 1 [3076], .cut 1 [4, 1061], .cut 8 [101]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound71 : excluded 0xfffff0f0ccccc0c0 target 7 nodeState71 :=
  joinSelected (ps := (group71_0States ++ [])) (codes := (readCodes 34 0xb2e926927926c73927e3be3b9274d84974974d8497fbbfbb497497927c334977971d878f78f1d81e80000001e8000000000000)) (by decide) (by decide) (by decide +kernel) (verified_append group71_0 (show verifiedNodes 0xfffff0f0ccccc0c0 target 6 [] from True.intro))

def group62_5States : List Position := (readCodes 7 0xe64d64c64f54e54d54c54).map (stepNumber 0xfffff0f0ccccc0c0 nodeState62)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group62_5 : verifiedNodes 0xfffff0f0ccccc0c0 target 7 group62_5States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 1 [4], .cut 1 [4], .cut 1 [4], .cut 1 [4], .cut 14 [4], .cut 22 [], .cut 15 [4]] (by decide +kernel)

def nodeState72 : Position := ([0x44444040, 0xccccc0c0, 0xf0f00000c0c0, 0xff00f000cc00c0, 0xf0f00000c0c0000, 0x3333303000000000, 0x5050505040404040, 0x5555505044444040], 5787213826776645696, 1085086035421691904, 6148909171917209664, 3)

def group72_0States : List Position := (readCodes 6 0x261161360260160060).map (stepNumber 0xfffff0f0ccccc0c0 nodeState72)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group72_0 : verifiedNodes 0xfffff0f0ccccc0c0 target 6 group72_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 8 [2117], .cut 14 [], .cut 15 [36], .cut 14 [3076], .cut 2 [], .cut 8 [69]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound72 : excluded 0xfffff0f0ccccc0c0 target 7 nodeState72 :=
  joinSelected (ps := (group72_0States ++ [])) (codes := (readCodes 26 0x926c34927927c73c33927927c334974dc7977974dc1d878f78f1d81e80000001e8000000000000)) (by decide) (by decide) (by decide +kernel) (verified_append group72_0 (show verifiedNodes 0xfffff0f0ccccc0c0 target 6 [] from True.intro))

def group62_6States : List Position := (readCodes 4 0xf65e65d65c65).map (stepNumber 0xfffff0f0ccccc0c0 nodeState62)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group62_6 : verifiedNodes 0xfffff0f0ccccc0c0 target 7 group62_6States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 1 [4], .cut 1 [4], .cut 1 [4], .cut 1 [4]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound62 : excluded 0xfffff0f0ccccc0c0 target 8 nodeState62 :=
  joinSelected (ps := (group62_0States ++ ([nodeState63] ++ (group62_1States ++ ([nodeState65] ++ (group62_2States ++ (group62_3States ++ ([nodeState69] ++ (group62_4States ++ ([nodeState71] ++ (group62_5States ++ ([nodeState72] ++ (group62_6States ++ []))))))))))))) (codes := (readCodes 220 0xc74926926000927bb0927000927926926000c74bb0bae0004d8e3a4d8000497926497000497e3a4970004d89264d8000497c33497000c76927927000c76c33c330004979274970004dc9264dc000797b2e7970007979267970004dcb2e4dc000797927797000c7ae3bc7a000c7a927927000797e3b7970007974974970004dcfbb4dc0004dc497497000797fbb6970001d89261d800078fd3678f00078f92678f0001d8d361d800078f92778f000000c33c3300000092792700078fc3378f00000000048700078fba77870001d87977870001d8ba71d800078f79778f0001e80001e8000000926926000000000fa00000000001c70000000000000000004974970000004d84d80000004974970000004d84d80000007977970000004dc4dc0000007977970000004dc4dc00000078f78f0000001d81d800000078f78f0000001d81d8000000000b8f)) (by decide) (by decide) (by decide +kernel) (verified_append group62_0 (verified_append (show verifiedNodes 0xfffff0f0ccccc0c0 target 7 [nodeState63] from ⟨nodeBound63, True.intro⟩) (verified_append group62_1 (verified_append (show verifiedNodes 0xfffff0f0ccccc0c0 target 7 [nodeState65] from ⟨nodeBound65, True.intro⟩) (verified_append group62_2 (verified_append group62_3 (verified_append (show verifiedNodes 0xfffff0f0ccccc0c0 target 7 [nodeState69] from ⟨nodeBound69, True.intro⟩) (verified_append group62_4 (verified_append (show verifiedNodes 0xfffff0f0ccccc0c0 target 7 [nodeState71] from ⟨nodeBound71, True.intro⟩) (verified_append group62_5 (verified_append (show verifiedNodes 0xfffff0f0ccccc0c0 target 7 [nodeState72] from ⟨nodeBound72, True.intro⟩) (verified_append group62_6 (show verifiedNodes 0xfffff0f0ccccc0c0 target 7 [] from True.intro)))))))))))))

def group0_4States : List Position := (readCodes 4 0xc21f50e50d50).map (stepNumber 0xfffff0f0ccccc0c0 nodeState0)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group0_4 : verifiedNodes 0xfffff0f0ccccc0c0 target 8 group0_4States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 2 [], .cut 8 [], .cut 2 [], .cut 5 []] (by decide +kernel)

def nodeState73 : Position := ([0xccccc0c0, 0xf0f00000c0c0, 0xff00f000cc00c0, 0xfff0f000ccc0c0, 0xf0f00000c0c0000, 0x3333303000000000, 0x5555505044444040], 72041032657453248, 264913582866624, 71777149866737856, 1)

def group73_0States : List Position := (readCodes 25 0xc61f51e51a51d51951c51d41941541f31b31731f21b21e21621f30730e30630d30530c30430).map (stepNumber 0xfffff0f0ccccc0c0 nodeState73)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group73_0 : verifiedNodes 0xfffff0f0ccccc0c0 target 7 group73_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 11 [], .cut 28 [], .cut 1 [1124], .cut 2 [1091], .cut 11 [], .cut 11 [1124], .cut 1 [3172], .cut 2 [1091], .cut 4 [], .cut 5 [], .cut 5 [], .cut 5 [], .cut 1 [2146], .cut 5 [], .cut 5 [], .cut 0 [], .cut 7 [1089], .cut 0 [], .cut 1 [1122], .cut 1 [1122], .cut 1 [1122], .cut 1 [1122], .cut 1 [1122], .cut 1 [1122], .cut 0 []] (by decide +kernel)

def group73_1States : List Position := (readCodes 25 0xb62e62d62c62862f52e52a52d52952c52f42e42a42d42942c42f32b32732f61e61a61d61961).map (stepNumber 0xfffff0f0ccccc0c0 nodeState73)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group73_1 : verifiedNodes 0xfffff0f0ccccc0c0 target 7 group73_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 30 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 1 [3170], .cut 4 [], .cut 5 [], .cut 5 [], .cut 28 [], .cut 5 [], .cut 5 [], .cut 5 [], .cut 10 [1091], .cut 1 [1122], .cut 1 [1122], .cut 1 [1122], .cut 1 [1122], .cut 1 [1122], .cut 1 [1122], .cut 5 [], .cut 5 [], .cut 5 [], .cut 13 [1124], .cut 23 []] (by decide +kernel)

def group73_2States : List Position := (readCodes 17 0xf53b53e53a53d53953c53853f43b43e43a43d43943c43843f62).map (stepNumber 0xfffff0f0ccccc0c0 nodeState73)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group73_2 : verifiedNodes 0xfffff0f0ccccc0c0 target 7 group73_2States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 5 [], .cut 1 [34], .cut 5 [], .cut 7 [], .cut 7 [1089], .cut 5 [], .cut 5 [], .cut 1 [3106], .cut 10 [1091], .cut 1 [], .cut 1 [1122], .cut 1 [1122], .cut 1 [1122], .cut 1 [1122], .cut 1 [1122], .cut 1 [], .cut 1 [1122]] (by decide +kernel)

def nodeState74 : Position := ([0xccccc0c0, 0xf0f00000c0c0, 0x55505000444040, 0xff00f000cc00c0, 0xf0f00000c0c0000, 0x3333303000000000, 0x5555505044444040], 24013677552484416, 72041032657453248, 6148909171917209664, 0)

def group74_0States : List Position := (readCodes 25 0xb62762b52a52952852b42a42942842b32a32932832721a21621921521121421720620520420).map (stepNumber 0xfffff0f0ccccc0c0 nodeState74)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group74_0 : verifiedNodes 0xfffff0f0ccccc0c0 target 6 group74_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 11 [5], .cut 2 [], .cut 11 [2053], .cut 2 [], .cut 1 [3], .cut 13 [1124], .cut 13 [1124], .cut 5 [2], .cut 1 [2051], .cut 0 [3], .cut 13 [3172], .cut 1 [2], .cut 5 [2], .cut 5 [2], .cut 1 [2050], .cut 10 [1], .cut 7 [2049], .cut 5 [2], .cut 10 [2049], .cut 1 [], .cut 1 [1122, 32], .cut 1 [1122, 32], .cut 1 [], .cut 28 [], .cut 5 [3074]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound74 : excluded 0xfffff0f0ccccc0c0 target 7 nodeState74 :=
  joinSelected (ps := (group74_0States ++ [])) (codes := (readCodes 99 0xc74e3ac7492769c69c927e3a927c7469c69c4d869c4d84977a049749769c4974d87a04d8497c33497c76927927c76c33c334979274970000001c7000927927000c74c74000927927000c74c740004974970004d84d80004974970004d84d8000ba77970004dc797000ba7ba70004dc4dc1d800078f00000078f0000000001d80001d81e80001e8b8f000b8fb8f000b8f1e80001e8)) (by decide) (by decide) (by decide +kernel) (verified_append group74_0 (show verifiedNodes 0xfffff0f0ccccc0c0 target 6 [] from True.intro))

def group73_3States : List Position := (readCodes 19 0xf65e65d65c65f64e64d64c64f54e54d54c54f63b63e63a63d63963c63).map (stepNumber 0xfffff0f0ccccc0c0 nodeState73)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group73_3 : verifiedNodes 0xfffff0f0ccccc0c0 target 7 group73_3States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 28 [], .cut 12 [], .cut 12 [1124], .cut 12 [], .cut 28 [], .cut 28 [], .cut 28 [], .cut 1 [1122], .cut 1 [1122], .cut 1 [1122], .cut 1 [1122], .cut 14 [1091], .cut 30 [], .cut 15 [1091], .cut 30 [], .cut 1 [1122], .cut 1 [1122], .cut 1 [1122], .cut 1 [1122]] (by decide +kernel)

end Rowsfffff0f0ccccc0c0h10

end SixInput128114
