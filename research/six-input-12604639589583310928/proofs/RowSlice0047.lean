import RowSlice0046

namespace SixInput128114
open SynthesisBounds TableRestriction

namespace Rowsfffff0f0ccccc0c0h10
def group36_1States : List Position := (readCodes 25 0xc32f51e51d51c51d41941541f31e31a31d31931c31f21e21d21c21f50e50d50c50d40940540).map (stepNumber 0xfffff0f0ccccc0c0 nodeState36)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group36_1 : verifiedNodes 0xfffff0f0ccccc0c0 target 7 group36_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 27 [], .cut 1 [2148], .cut 1 [2148], .cut 30 [], .cut 27 [], .cut 8 [2181], .cut 27 [], .cut 1 [2148], .cut 1 [2148], .cut 2 [], .cut 1 [2148], .cut 6 [2181], .cut 2 [], .cut 2 [], .cut 27 [], .cut 2 [], .cut 2 [], .cut 2 [], .cut 1 [2148], .cut 1 [2148], .cut 2 [], .cut 2 [], .cut 8 [2181], .cut 2 [], .cut 5 [2115]] (by decide +kernel)

def nodeState45 : Position := ([0xcccc0000, 0xccccc0c0, 0xff00f000cc00c0, 0xf0f00000c0c0000, 0xfff00f00ccc00c0, 0x3333303000000000, 0x5555505044444040], 1152641060636983488, 71777149866737856, 1085086035421691904, 1)

def group45_0States : List Position := (readCodes 20 0x954854454054b43743a62962b42742b32632741641541441740640540440).map (stepNumber 0xfffff0f0ccccc0c0 nodeState45)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group45_0 : verifiedNodes 0xfffff0f0ccccc0c0 target 6 group45_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 11 [2181], .cut 2 [2115], .cut 11 [2181], .cut 2 [67], .cut 2 [1058], .cut 1 [2148, 1093], .cut 2 [1058], .cut 1 [2148, 3141], .cut 5 [2115], .cut 10 [2148], .cut 1 [2148, 3139], .cut 10 [2148], .cut 12 [2181, 1124], .cut 13 [2181, 1124], .cut 1 [2148, 2115], .cut 5 [2115], .cut 1 [2148], .cut 1 [2148, 1091], .cut 1 [2148], .cut 1 [2148, 1091]] (by decide +kernel)

def nodeState46 : Position := ([0xcccc0000, 0xccccc0c0, 0xff00f000cc00c0, 0xccc00c00ccc00c0, 0xf0f00000c0c0000, 0x5555505044444040], 922112848552526016, 1152641060636983488, 3689345502463131648, 2)

def group46_0States : List Position := (readCodes 4 0x731531730530).map (stepNumber 0xfffff0f0ccccc0c0 nodeState46)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group46_0 : verifiedNodes 0xfffff0f0ccccc0c0 target 5 group46_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 2 [2115], .cut 2 [67], .cut 1 [2148, 1093], .cut 1 [2148, 3141]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound46 : excluded 0xfffff0f0ccccc0c0 target 6 nodeState46 :=
  joinSelected (ps := (group46_0States ++ [])) (codes := (readCodes 60 0xc741c71c79273cf3cf9271c71c7c743cf3cf927497497c33c66c66c33497497927c66c66c7a9277974dce3b7974dc9274dcc7ae3bc7ab0f0009071e89279071e80001e8b0f927b0f78f00078f1d89271d81d80001d878f92778f)) (by decide) (by decide) (by decide +kernel) (verified_append group46_0 (show verifiedNodes 0xfffff0f0ccccc0c0 target 5 [] from True.intro))

def group45_1States : List Position := (readCodes 7 0xb64a64964864b54a54654).map (stepNumber 0xfffff0f0ccccc0c0 nodeState45)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group45_1 : verifiedNodes 0xfffff0f0ccccc0c0 target 6 group45_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 18 [2148], .cut 1 [2148, 1091], .cut 1 [2148], .cut 29 [], .cut 12 [2181], .cut 12 [2181], .cut 23 []] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound45 : excluded 0xfffff0f0ccccc0c0 target 7 nodeState45 :=
  joinSelected (ps := (group45_0States ++ ([nodeState46] ++ (group45_1States ++ [])))) (codes := (readCodes 120 0xc749269269271c71c7927926926c741c71c70001c71c70003cf3cf0001c71c70003cf3cf0009279270000000000009279270000000004d869c4984971c71c749769c4974d81c71c7497c33497c66927c66c66c33c66497927497000000bbb4dc1c71c70003cf3cf0001c71c74dc3cf3cf4dc9274dcc7ae3bc7ac7a9279274dce3b4dc0000007970004974974dc0004dcb8f000b8f1e80001e81e80001e8b8f000b8f78f00078f1d80001d81d80001d878f00078f)) (by decide) (by decide) (by decide +kernel) (verified_append group45_0 (verified_append (show verifiedNodes 0xfffff0f0ccccc0c0 target 6 [nodeState46] from ⟨nodeBound46, True.intro⟩) (verified_append group45_1 (show verifiedNodes 0xfffff0f0ccccc0c0 target 6 [] from True.intro))))

def group36_2States : List Position := (readCodes 9 0xe52d52c52f42e42d42c42f32e32).map (stepNumber 0xfffff0f0ccccc0c0 nodeState36)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group36_2 : verifiedNodes 0xfffff0f0ccccc0c0 target 7 group36_2States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 5 [2115], .cut 10 [2148], .cut 1 [2148], .cut 1 [2148], .cut 1 [2148], .cut 1 [2148], .cut 5 [2115], .cut 12 [2181], .cut 13 [2181]] (by decide +kernel)

def nodeState47 : Position := ([0xcccc0000, 0xccccc0c0, 0xff00f000cc00c0, 0xf0f00000c0c0000, 0x3333303000000000, 0x5500500044004000, 0x5555505044444040], 6124983455294963712, 71777149866737856, 6148909171917209664, 3)

def group47_0States : List Position := (readCodes 22 0xb65765754654554454763563753653553453952552751651551451750650550450).map (stepNumber 0xfffff0f0ccccc0c0 nodeState47)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group47_0 : verifiedNodes 0xfffff0f0ccccc0c0 target 6 group47_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 11 [2181], .cut 23 [], .cut 11 [2181], .cut 23 [], .cut 2 [3074], .cut 1 [2148, 1061], .cut 2 [3074], .cut 1 [2148, 3109], .cut 1 [2148, 1059], .cut 12 [2181], .cut 10 [2148], .cut 23 [], .cut 10 [2148], .cut 23 [], .cut 23 [], .cut 23 [], .cut 1 [2148], .cut 1 [2148, 3107], .cut 1 [2148], .cut 1 [2148, 3107], .cut 5 [2115], .cut 1 [2148, 35]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound47 : excluded 0xfffff0f0ccccc0c0 target 7 nodeState47 :=
  joinSelected (ps := (group47_0States ++ [])) (codes := (readCodes 90 0x3cfc749269269271c71c7927926926c741c71c7927000927e3b000e3be3b000e3b9270009274d80004984971c71c74970004974d81c71c7497000497bbb000bbbbbb000bbb497000497497c33497c66927c66c66c33c664979274970000007971e80001e8b8f000b8fb8f000b8f1e80001e81d80001d878f00078f78f00078f1d80001d8)) (by decide) (by decide) (by decide +kernel) (verified_append group47_0 (show verifiedNodes 0xfffff0f0ccccc0c0 target 6 [] from True.intro))

def group36_3States : List Position := (readCodes 5 0xc53f43e43d43c43).map (stepNumber 0xfffff0f0ccccc0c0 nodeState36)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group36_3 : verifiedNodes 0xfffff0f0ccccc0c0 target 7 group36_3States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 1 [2148], .cut 1 [2148], .cut 1 [2148], .cut 1 [2148], .cut 14 [2148]] (by decide +kernel)

def nodeState48 : Position := ([0xcccc0000, 0xccccc0c0, 0xff00f000cc00c0, 0xf0f00000c0c0000, 0x3333303000000000, 0x5555505044444040, 0x5f5f50504c4c4040], 6872299862198337600, 1085086035421691904, 6148909171917209664, 1)

def group48_0States : List Position := (readCodes 25 0x664564864464064b63763b53653b62762362662562862462062761661561461760660560460).map (stepNumber 0xfffff0f0ccccc0c0 nodeState48)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group48_0 : verifiedNodes 0xfffff0f0ccccc0c0 target 6 group48_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 8 [2181], .cut 2 [2051], .cut 8 [2181], .cut 2 [3], .cut 8 [2181], .cut 2 [], .cut 8 [2181], .cut 2 [], .cut 13 [2181], .cut 13 [2181], .cut 29 [], .cut 12 [2181], .cut 13 [2181], .cut 12 [2181], .cut 12 [2181], .cut 23 [], .cut 15 [2148], .cut 22 [2115], .cut 1 [2148, 3106], .cut 22 [2115], .cut 1 [2148], .cut 1 [2148], .cut 1 [2148, 1058], .cut 1 [2148, 1058], .cut 1 [2148]] (by decide +kernel)

def nodeState49 : Position := ([0xcccc0000, 0xccccc0c0, 0xff00f000cc00c0, 0xf0f00000c0c0000, 0x4c4c40404c4c4040, 0x5555505044444040], 5497839890014683200, 3689345502463131648, 6872299862198337600, 3)

def group49_0States : List Position := (readCodes 4 0x741541740540).map (stepNumber 0xfffff0f0ccccc0c0 nodeState49)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group49_0 : verifiedNodes 0xfffff0f0ccccc0c0 target 5 group49_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 2 [2051], .cut 2 [3], .cut 2 [], .cut 2 []] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound49 : excluded 0xfffff0f0ccccc0c0 target 6 nodeState49 :=
  joinSelected (ps := (group49_0States ++ [])) (codes := (readCodes 60 0xc7469c1c79279261c792769c69cc74926926c66c334d8497927497497c33497c66927c66c7a927927797e3b797797927797c7ae3bc7a1e6000907b8f927907b8f000b8f1e69271e61d80001d878f92778f78f00078f1d89271d8)) (by decide) (by decide) (by decide +kernel) (verified_append group49_0 (show verifiedNodes 0xfffff0f0ccccc0c0 target 5 [] from True.intro))

def group48_1States : List Position := (readCodes 4 0xb65765b64764).map (stepNumber 0xfffff0f0ccccc0c0 nodeState48)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group48_1 : verifiedNodes 0xfffff0f0ccccc0c0 target 6 group48_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 1 [2148, 1058], .cut 22 [2115], .cut 1 [2148, 2082], .cut 15 [2148]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound48 : excluded 0xfffff0f0ccccc0c0 target 7 nodeState48 :=
  joinSelected (ps := (group48_0States ++ ([nodeState49] ++ (group48_1States ++ [])))) (codes := (readCodes 72 0x1c7000000000927000927927000927000000000c74e3ac3492769c69c927e3a927c7469c69c0000004d800069c69c4970004970000000007970007977970007970000000001e80001e8b8f000b8fb8f000b8f1e80001e81d80001d878f00078f78f00078f1d80001d8)) (by decide) (by decide) (by decide +kernel) (verified_append group48_0 (verified_append (show verifiedNodes 0xfffff0f0ccccc0c0 target 6 [nodeState49] from ⟨nodeBound49, True.intro⟩) (verified_append group48_1 (show verifiedNodes 0xfffff0f0ccccc0c0 target 6 [] from True.intro))))

def group36_4States : List Position := (readCodes 1 0xe53).map (stepNumber 0xfffff0f0ccccc0c0 nodeState36)

end Rowsfffff0f0ccccc0c0h10

end SixInput128114
