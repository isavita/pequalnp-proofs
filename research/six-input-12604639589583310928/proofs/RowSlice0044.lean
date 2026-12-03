import RowSlice0043

namespace SixInput128114
open SynthesisBounds TableRestriction

namespace Rowsfffff0f0ccccc0c0h10
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group27_0 : verifiedNodes 0xfffff0f0ccccc0c0 target 6 group27_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 1 [98, 133], .cut 0 [1091], .cut 3 [133], .cut 5 [67], .cut 11 [133], .cut 2 [1058], .cut 25 [100], .cut 1 [100, 1093], .cut 2 [1058], .cut 1 [100, 3141], .cut 1 [100, 3141], .cut 2 [1058], .cut 5 [67], .cut 10 [100], .cut 1 [100, 3139], .cut 10 [100], .cut 12 [133, 1124], .cut 13 [133, 1124], .cut 1 [100, 2115], .cut 5 [67], .cut 1 [100], .cut 1 [100, 1091], .cut 1 [100], .cut 1 [100, 1091]] (by decide +kernel)

def nodeState28 : Position := ([0xc0c0, 0xccccc0c0, 0xff00f000cc00c0, 0xccc00c00ccc00c0, 0xf0f00000c0c0000, 0x5555505044444040], 922112848552526016, 1152641060636983488, 3689345502463131648, 2)

def group28_0States : List Position := (readCodes 6 0xb31731531831730530).map (stepNumber 0xfffff0f0ccccc0c0 nodeState28)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group28_0 : verifiedNodes 0xfffff0f0ccccc0c0 target 5 group28_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 0 [1091, 2112], .cut 5 [67], .cut 25 [100, 2115], .cut 1 [100, 1093], .cut 1 [100, 3141], .cut 2 [1058]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound28 : excluded 0xfffff0f0ccccc0c0 target 6 nodeState28 :=
  joinSelected (ps := (group28_0States ++ [])) (codes := (readCodes 60 0xc741c71c79273cf3cf9271c71c7c743cf3cf927497497c33c66c66c33497497927c66c66c7a9277974dce3b7974dc9274dcc7ae3bc7a0000009174b39279174b30004b300092792778f00078f1d89271d81d80001d878f92778f)) (by decide) (by decide) (by decide +kernel) (verified_append group28_0 (show verifiedNodes 0xfffff0f0ccccc0c0 target 5 [] from True.intro))

def group27_1States : List Position := (readCodes 3 0xb54a54654).map (stepNumber 0xfffff0f0ccccc0c0 nodeState27)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group27_1 : verifiedNodes 0xfffff0f0ccccc0c0 target 6 group27_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 18 [100], .cut 1 [100, 1091], .cut 1 [100]] (by decide +kernel)

def nodeState29 : Position := ([0xc0c0, 0xccccc0c0, 0xff00f000cc00c0, 0x555005004440040, 0xf0f00000c0c0000, 0x3333303000000000, 0x5555505044444040], 384213686878994496, 1152641060636983488, 6148909171917209664, 0)

def nodeState30 : Position := ([0xccccc0c0, 0xff00f000cc00c0, 0x55500500444c0c0, 0xf0f00000c0c0000, 0x3333303000000000, 0x5555505044444040], 384213686879043776, 49344, 384213686878994496, 1)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound30 : excluded 0xfffff0f0ccccc0c0 target 5 nodeState30 :=
  joinSelected (ps := []) (codes := (readCodes 57 0xb2e1c79271c74d81c74871c7487c66c664871c778f1c71d878fc7492778f4874d848778f1c73c71c71cf4dcc7a9274dc48748f4876877877871d878f1c7b2e1c7ba0907487c66487c6678fb8f78f4f44dc4b34dc6b3)) (by decide) (by decide) (by decide +kernel) (show verifiedNodes 0xfffff0f0ccccc0c0 target 4 [] from True.intro)

def group29_0States : List Position := (readCodes 2 0x132230).map (stepNumber 0xfffff0f0ccccc0c0 nodeState29)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group29_0 : verifiedNodes 0xfffff0f0ccccc0c0 target 5 group29_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 3 [133], .cut 10 [100]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound29 : excluded 0xfffff0f0ccccc0c0 target 6 nodeState29 :=
  joinSelected (ps := ([nodeState30] ++ (group29_0States ++ []))) (codes := (readCodes 25 0xb2e3cf9273cf1c7927c74927c744974d84974d87977970004dc4f44b34b34f478f00000078f)) (by decide) (by decide) (by decide +kernel) (verified_append (show verifiedNodes 0xfffff0f0ccccc0c0 target 5 [nodeState30] from ⟨nodeBound30, True.intro⟩) (verified_append group29_0 (show verifiedNodes 0xfffff0f0ccccc0c0 target 5 [] from True.intro)))

def group27_2States : List Position := (readCodes 3 0xb64a64964).map (stepNumber 0xfffff0f0ccccc0c0 nodeState27)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group27_2 : verifiedNodes 0xfffff0f0ccccc0c0 target 6 group27_2States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 12 [133], .cut 12 [133], .cut 18 [100]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound27 : excluded 0xfffff0f0ccccc0c0 target 7 nodeState27 :=
  joinSelected (ps := (group27_0States ++ ([nodeState28] ++ (group27_1States ++ ([nodeState29] ++ (group27_2States ++ [])))))) (codes := (readCodes 120 0xc749269269271c71c7927926926c741c71c70001c71c70003cf3cf0001c71c70003cf3cf0009279270000000000009279270000000004d869c4984971c71c749769c4974d81c71c7497c33497c66927c66c66c33c66497927497000000bbb4dc1c71c70003cf3cf0001c71c74dc3cf3cf4dc9274dcc7ae3bc7ac7a9279274dce3b4dc0000007970004974974dc0004dc0000000004b30004b34b30004b300000000078f00078f1d80001d81d80001d878f00078f)) (by decide) (by decide) (by decide +kernel) (verified_append group27_0 (verified_append (show verifiedNodes 0xfffff0f0ccccc0c0 target 6 [nodeState28] from ⟨nodeBound28, True.intro⟩) (verified_append group27_1 (verified_append (show verifiedNodes 0xfffff0f0ccccc0c0 target 6 [nodeState29] from ⟨nodeBound29, True.intro⟩) (verified_append group27_2 (show verifiedNodes 0xfffff0f0ccccc0c0 target 6 [] from True.intro))))))

def group1_3States : List Position := (readCodes 9 0xe52d52c52f42e42d42c42f32e32).map (stepNumber 0xfffff0f0ccccc0c0 nodeState1)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group1_3 : verifiedNodes 0xfffff0f0ccccc0c0 target 7 group1_3States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 5 [67], .cut 10 [100], .cut 1 [100], .cut 1 [100], .cut 1 [100], .cut 1 [100], .cut 5 [67], .cut 12 [133], .cut 13 [133]] (by decide +kernel)

def nodeState31 : Position := ([0xc0c0, 0xccccc0c0, 0xff00f000cc00c0, 0xf0f00000c0c0000, 0x3333303000000000, 0x5500500044004000, 0x5555505044444040], 6124983455294963712, 71777149866737856, 6148909171917209664, 3)

def group31_0States : List Position := (readCodes 11 0x453952552751651551451750650550450).map (stepNumber 0xfffff0f0ccccc0c0 nodeState31)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group31_0 : verifiedNodes 0xfffff0f0ccccc0c0 target 6 group31_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 4 [133], .cut 0 [3075], .cut 4 [133], .cut 0 [3075], .cut 2 [3074], .cut 1 [100, 1061], .cut 2 [3074], .cut 1 [100, 3109], .cut 1 [100, 1059], .cut 12 [133], .cut 10 [100]] (by decide +kernel)

def nodeState32 : Position := ([0xc0c0, 0xccccc0c0, 0xff00f000cc00c0, 0xf0f00000c0c0000, 0x3333303000000000, 0x5555505044444040, 0x5f0f50004c0c4000], 6849781520459907072, 1085086035421691904, 6124983455294963712, 1)

def group32_0States : List Position := (readCodes 3 0x362361061).map (stepNumber 0xfffff0f0ccccc0c0 nodeState32)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group32_0 : verifiedNodes 0xfffff0f0ccccc0c0 target 5 group32_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 11 [133, 102], .cut 2 [], .cut 10 [100, 3107]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound32 : excluded 0xfffff0f0ccccc0c0 target 6 nodeState32 :=
  joinSelected (ps := (group32_0States ++ [])) (codes := (readCodes 29 0x1c73cf69c1c7927c33c339279261c79261c749769c1c769c1c70004dc7977970004b34b30001d878f78f1d8)) (by decide) (by decide) (by decide +kernel) (verified_append group32_0 (show verifiedNodes 0xfffff0f0ccccc0c0 target 5 [] from True.intro))

def group31_1States : List Position := (readCodes 10 0xb65765754654554454763563753653).map (stepNumber 0xfffff0f0ccccc0c0 nodeState31)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group31_1 : verifiedNodes 0xfffff0f0ccccc0c0 target 6 group31_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 10 [100], .cut 18 [100], .cut 17 [1027], .cut 18 [100], .cut 1 [100], .cut 1 [100, 3107], .cut 1 [100], .cut 1 [100, 3107], .cut 5 [67], .cut 1 [100, 35]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound31 : excluded 0xfffff0f0ccccc0c0 target 7 nodeState31 :=
  joinSelected (ps := (group31_0States ++ ([nodeState32] ++ (group31_1States ++ [])))) (codes := (readCodes 90 0x3cfc749269269271c71c7927926926c741c71c7927000927e3b000e3be3b000e3b9270009274d80004984971c71c74970004974d81c71c7497000497bbb000bbbbbb000bbb497000497497c33497c66927c66c66c33c664979274970000007974b30004b36bb0006bb6bb0006bb4b30004b31d80001d878f00078f78f00078f1d80001d8)) (by decide) (by decide) (by decide +kernel) (verified_append group31_0 (verified_append (show verifiedNodes 0xfffff0f0ccccc0c0 target 6 [nodeState32] from ⟨nodeBound32, True.intro⟩) (verified_append group31_1 (show verifiedNodes 0xfffff0f0ccccc0c0 target 6 [] from True.intro))))

def group1_4States : List Position := (readCodes 7 0xe53d53c53f43e43d43c43).map (stepNumber 0xfffff0f0ccccc0c0 nodeState1)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group1_4 : verifiedNodes 0xfffff0f0ccccc0c0 target 7 group1_4States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 1 [100], .cut 1 [100], .cut 1 [100], .cut 1 [100], .cut 14 [100], .cut 17 [], .cut 15 [100]] (by decide +kernel)

def nodeState33 : Position := ([0xc0c0, 0xccccc0c0, 0xff00f000cc00c0, 0xf0f00000c0c0000, 0x3333303000000000, 0x5050505040404040, 0x5555505044444040], 5787213826776645696, 1085086035421691904, 6148909171917209664, 3)

def group33_0States : List Position := (readCodes 10 0x651251951551151451750650550450).map (stepNumber 0xfffff0f0ccccc0c0 nodeState33)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group33_0 : verifiedNodes 0xfffff0f0ccccc0c0 target 6 group33_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 8 [133], .cut 0 [3074], .cut 8 [133], .cut 0 [3074], .cut 2 [3073], .cut 2 [], .cut 2 [], .cut 2 [3073], .cut 26 [], .cut 2 [3073]] (by decide +kernel)

end Rowsfffff0f0ccccc0c0h10

end SixInput128114
