import RowSlice0051

namespace SixInput128114
open SynthesisBounds TableRestriction

namespace Rowsfffff0f0ccccc0c0h10
def group62_1States : List Position := (readCodes 5 0xf40b40e40a40d40).map (stepNumber 0xfffff0f0ccccc0c0 nodeState62)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group62_1 : verifiedNodes 0xfffff0f0ccccc0c0 target 7 group62_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 26 [], .cut 26 [], .cut 26 [], .cut 14 [], .cut 9 []] (by decide +kernel)

def nodeState65 : Position := ([0xccccc0c0, 0xf0f00000c0c0, 0xff00f000cc00c0, 0xf0f00000c0c0000, 0x3333303044444040, 0x5555505044444040], 3689345503608455232, 1145323584, 3689345502463131648, 1)

def group65_0States : List Position := (readCodes 25 0x750e50d50550c50f40740e40d40540c40f30e30d30c30f20e20d20c20f10e10610d10c10410).map (stepNumber 0xfffff0f0ccccc0c0 nodeState65)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group65_0 : verifiedNodes 0xfffff0f0ccccc0c0 target 6 group65_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 2 [], .cut 2 [], .cut 2 [], .cut 2 [], .cut 2 [], .cut 2 [], .cut 1 [4], .cut 1 [4], .cut 2 [], .cut 1 [4], .cut 6 [5, 1088], .cut 2 [], .cut 2 [], .cut 2 [], .cut 1 [4], .cut 1 [], .cut 1 [4], .cut 8 [1061], .cut 1 [], .cut 1 [4], .cut 1 [4], .cut 8 [1061], .cut 8 [1061], .cut 8 [1061], .cut 2 []] (by decide +kernel)

def group65_1States : List Position := (readCodes 17 0xc32f51e51d51c51f41e41d41c41d31931531f21e21d21c21f50).map (stepNumber 0xfffff0f0ccccc0c0 nodeState65)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group65_1 : verifiedNodes 0xfffff0f0ccccc0c0 target 6 group65_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 2 [], .cut 5 [3], .cut 26 [], .cut 4 [5, 1088], .cut 5 [3], .cut 7 [4], .cut 7 [4], .cut 7 [4], .cut 0 [4, 1088], .cut 26 [], .cut 0 [4, 1088], .cut 26 [], .cut 0 [4, 1088], .cut 26 [], .cut 0 [4, 1088], .cut 26 [], .cut 5 [3]] (by decide +kernel)

def nodeState66 : Position := ([0xccccc0c0, 0xf0f00000c0c0, 0xff00f000cc00c0, 0xf0f00000c0c0000, 0xfff00f00ccc00c0, 0x3333303044444040, 0x5555505044444040], 1152641060636983488, 71777149866737856, 1085086035421691904, 1)

def group66_0States : List Position := (readCodes 2 0x254054).map (stepNumber 0xfffff0f0ccccc0c0 nodeState66)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group66_0 : verifiedNodes 0xfffff0f0ccccc0c0 target 5 group66_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 25 [34], .cut 25 [2082]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound66 : excluded 0xfffff0f0ccccc0c0 target 6 nodeState66 :=
  joinSelected (ps := (group66_0States ++ [])) (codes := (readCodes 40 0x1c71c7926bae926b2e926b2e9270009270004d84974974d84d84974974d8fbb4dcb2e9264dc4dcc7a9274dc7974974dc78f1d81d878fb0f907907b0f)) (by decide) (by decide) (by decide +kernel) (verified_append group66_0 (show verifiedNodes 0xfffff0f0ccccc0c0 target 5 [] from True.intro))

def group65_2States : List Position := (readCodes 9 0xe52d52c52f42e42d42c42f32e32).map (stepNumber 0xfffff0f0ccccc0c0 nodeState65)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group65_2 : verifiedNodes 0xfffff0f0ccccc0c0 target 6 group65_2States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 5 [3], .cut 10 [4], .cut 5 [3], .cut 37 [], .cut 5 [3], .cut 37 [], .cut 5 [3], .cut 12 [2053, 1088], .cut 13 [5, 1088]] (by decide +kernel)

def nodeState67 : Position := ([0xccccc0c0, 0xf0f00000c0c0, 0xff00f000cc00c0, 0xf0f00000c0c0000, 0x3333303044444040, 0x5500500044004000, 0x5555505044444040], 6124983455294963712, 71777149866737856, 6148909171917209664, 3)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound67 : excluded 0xfffff0f0ccccc0c0 target 6 nodeState67 :=
  joinSelected (ps := []) (codes := (readCodes 30 0xb2e1c71c7926c73927e3be3b9274d84974974d8497fbbfbb4974d84974974d87971d878f78f1d8907b0fb0f907)) (by decide) (by decide) (by decide +kernel) (show verifiedNodes 0xfffff0f0ccccc0c0 target 5 [] from True.intro)

def group65_3States : List Position := (readCodes 7 0xe53d53c53f43e43d43c43).map (stepNumber 0xfffff0f0ccccc0c0 nodeState65)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group65_3 : verifiedNodes 0xfffff0f0ccccc0c0 target 6 group65_3States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 14 [4], .cut 37 [], .cut 9 [], .cut 37 [], .cut 14 [4], .cut 22 [], .cut 15 [4]] (by decide +kernel)

def nodeState68 : Position := ([0xccccc0c0, 0xf0f00000c0c0, 0xff00f000cc00c0, 0xf0f00000c0c0000, 0x3333303044444040, 0x5050505040404040, 0x5555505044444040], 5787213826776645696, 1085086035421691904, 6148909171917209664, 3)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound68 : excluded 0xfffff0f0ccccc0c0 target 6 nodeState68 :=
  joinSelected (ps := []) (codes := (readCodes 22 0x92669c69c927c73c33927927c334974dc7977974dc1d878f78f1d81e89079071e8)) (by decide) (by decide) (by decide +kernel) (show verifiedNodes 0xfffff0f0ccccc0c0 target 5 [] from True.intro)

def group65_4States : List Position := (readCodes 4 0xf54e54d54c54).map (stepNumber 0xfffff0f0ccccc0c0 nodeState65)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group65_4 : verifiedNodes 0xfffff0f0ccccc0c0 target 6 group65_4States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 1 [4], .cut 1 [4], .cut 1 [4], .cut 2 []] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound65 : excluded 0xfffff0f0ccccc0c0 target 7 nodeState65 :=
  joinSelected (ps := (group65_0States ++ (group65_1States ++ ([nodeState66] ++ (group65_2States ++ ([nodeState67] ++ (group65_3States ++ ([nodeState68] ++ (group65_4States ++ []))))))))) (codes := (readCodes 228 0xc749261c7000927bb01c7000927926926000c74bb0bae0004d8e3a4d8000497926497000497e3a4970004d89264d80004d8c334d8000497927497000497c334970004d89274d80004dc9264dc000797b2e7970007979267970004dcb2e4dc0004dc9274dc000797e3b7970007979277970004dce3b4dc0007974974970004dcfbb4dc0004dc497497000797fbb6970001d89261d800078fd3678f00078f92678f0001d8d361d80001d89271d800078fc3378f00078f92778f0001d8c331d800000000048700078fba77870001d87977870001d8ba71d800078f79778f0001e80001e80009079269070009070009070001e8926fa00001e8000b8f0009079279070009070009070001e89271e60009074979070004f4c764f40004f4497497000907c76907000b0f797b07000907ba7907000907797907000b0fba790f000d1778fd0700090700090700090778f907000d17000917)) (by decide) (by decide) (by decide +kernel) (verified_append group65_0 (verified_append group65_1 (verified_append (show verifiedNodes 0xfffff0f0ccccc0c0 target 6 [nodeState66] from ⟨nodeBound66, True.intro⟩) (verified_append group65_2 (verified_append (show verifiedNodes 0xfffff0f0ccccc0c0 target 6 [nodeState67] from ⟨nodeBound67, True.intro⟩) (verified_append group65_3 (verified_append (show verifiedNodes 0xfffff0f0ccccc0c0 target 6 [nodeState68] from ⟨nodeBound68, True.intro⟩) (verified_append group65_4 (show verifiedNodes 0xfffff0f0ccccc0c0 target 6 [] from True.intro)))))))))

def group62_2States : List Position := (readCodes 25 0xe52a52d52952c52d42942542f32e32d32c32f61761e61a61d61961561f60b60760d50950550).map (stepNumber 0xfffff0f0ccccc0c0 nodeState62)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group62_2 : verifiedNodes 0xfffff0f0ccccc0c0 target 7 group62_2States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 26 [], .cut 1 [4], .cut 1 [4], .cut 2 [], .cut 1 [3076], .cut 2 [], .cut 8 [], .cut 8 [], .cut 8 [], .cut 8 [], .cut 8 [], .cut 2 [], .cut 2 [], .cut 5 [3], .cut 26 [], .cut 4 [5], .cut 5 [3], .cut 7 [4], .cut 7 [4], .cut 7 [4], .cut 1 [4], .cut 1 [4], .cut 1 [4], .cut 1 [4], .cut 1 [4]] (by decide +kernel)

def group62_3States : List Position := (readCodes 6 0xc43f62e62d62c62f52).map (stepNumber 0xfffff0f0ccccc0c0 nodeState62)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group62_3 : verifiedNodes 0xfffff0f0ccccc0c0 target 7 group62_3States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 1 [4], .cut 0 [4], .cut 26 [], .cut 0 [4], .cut 26 [], .cut 5 [3]] (by decide +kernel)

def nodeState69 : Position := ([0x44444040, 0xccccc0c0, 0xf0f00000c0c0, 0xff00f000cc00c0, 0xf0f00000c0c0000, 0xfff00f00ccc00c0, 0x3333303000000000, 0x5555505044444040], 1152641060636983488, 71777149866737856, 1085086035421691904, 1)

def group69_0States : List Position := (readCodes 5 0x65350250150050).map (stepNumber 0xfffff0f0ccccc0c0 nodeState69)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group69_0 : verifiedNodes 0xfffff0f0ccccc0c0 target 6 group69_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 11 [5], .cut 11 [1091], .cut 11 [], .cut 25 [], .cut 1 [4]] (by decide +kernel)

def nodeState70 : Position := ([0x44444040, 0xccccc0c0, 0xf0f00000c0c0, 0xff00f000cc00c0, 0xccc00c00ccc00c0, 0xf0f00000c0c0000, 0x5555505044444040], 922112848552526016, 1152641060636983488, 3689345502463131648, 2)

def group70_0States : List Position := (readCodes 2 0x340140).map (stepNumber 0xfffff0f0ccccc0c0 nodeState70)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group70_0 : verifiedNodes 0xfffff0f0ccccc0c0 target 5 group70_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 11 [1091, 2112], .cut 25 [2082]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound70 : excluded 0xfffff0f0ccccc0c0 target 6 nodeState70 :=
  joinSelected (ps := (group70_0States ++ [])) (codes := (readCodes 24 0xc73926927926497c334979277977974dcc7a78f1d81d878f1e61e61e8927000927000927)) (by decide) (by decide) (by decide +kernel) (verified_append group70_0 (show verifiedNodes 0xfffff0f0ccccc0c0 target 5 [] from True.intro))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound69 : excluded 0xfffff0f0ccccc0c0 target 7 nodeState69 :=
  joinSelected (ps := (group69_0States ++ ([nodeState70] ++ []))) (codes := (readCodes 44 0x926927926bae926b2e926b2e9270009270004d84974974d8497927c33497fbb4dcb2e9264dc4dcc7a9274dc7974974dc78f1d81d878f3f01e81e83f0000000000000)) (by decide) (by decide) (by decide +kernel) (verified_append group69_0 (verified_append (show verifiedNodes 0xfffff0f0ccccc0c0 target 6 [nodeState70] from ⟨nodeBound70, True.intro⟩) (show verifiedNodes 0xfffff0f0ccccc0c0 target 6 [] from True.intro)))

end Rowsfffff0f0ccccc0c0h10

end SixInput128114
