import RowSlice0040

namespace SixInput128114
open SynthesisBounds TableRestriction

namespace Rowsfffff0f0ccccc0c0h10
def group1_1States : List Position := (readCodes 1 0xd30).map (stepNumber 0xfffff0f0ccccc0c0 nodeState1)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group1_1 : verifiedNodes 0xfffff0f0ccccc0c0 target 7 group1_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 0 []] (by decide +kernel)

def nodeState9 : Position := ([0xccccc0c0, 0xff00f000cc00c0, 0xf0f00000c0c0000, 0x333330300000c0c0, 0x5555505044444040], 3689345502463180992, 49344, 3689345502463131648, 1)

def group9_0States : List Position := (readCodes 17 0xc21f40e40d40c40f30e30d30c30f20e20d20c20f10e10d10c10).map (stepNumber 0xfffff0f0ccccc0c0 nodeState9)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group9_0 : verifiedNodes 0xfffff0f0ccccc0c0 target 6 group9_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 1 [100], .cut 1 [100], .cut 2 [], .cut 1 [100], .cut 6 [133, 1088], .cut 2 [], .cut 2 [], .cut 2 [], .cut 1 [100], .cut 1 [100], .cut 2 [], .cut 1 [100], .cut 2 [], .cut 2 [], .cut 8 [133, 1088], .cut 2 [], .cut 5 [67]] (by decide +kernel)

def nodeState10 : Position := ([0xccccc0c0, 0xff00f000cc00c0, 0xf0f00000c0c0000, 0xfff00f00ccc00c0, 0x333330300000c0c0, 0x5555505044444040], 1152641060636983488, 71777149866737856, 1085086035421691904, 1)

def group10_0States : List Position := (readCodes 16 0xb43a43943843b32732a51951b31731b21621730630530430).map (stepNumber 0xfffff0f0ccccc0c0 nodeState10)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group10_0 : verifiedNodes 0xfffff0f0ccccc0c0 target 5 group10_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 2 [1058], .cut 1 [1060, 133], .cut 2 [1058], .cut 1 [3108, 133], .cut 5 [67], .cut 10 [100], .cut 1 [3106, 133], .cut 10 [100], .cut 12 [1091, 166, 1120], .cut 13 [1091, 166, 1120], .cut 1 [2082, 133], .cut 5 [67], .cut 1 [98, 133], .cut 18 [100, 1088], .cut 5 [67], .cut 5 [67]] (by decide +kernel)

def nodeState11 : Position := ([0xccccc0c0, 0xff00f000cc00c0, 0x555005004440040, 0xf0f00000c0c0000, 0x333330300000c0c0, 0x5555505044444040], 384213686878994496, 1152641060636983488, 6148909171917209664, 0)

def group11_0States : List Position := (readCodes 1 0x121).map (stepNumber 0xfffff0f0ccccc0c0 nodeState11)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group11_0 : verifiedNodes 0xfffff0f0ccccc0c0 target 4 group11_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 10 [100]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound11 : excluded 0xfffff0f0ccccc0c0 target 5 nodeState11 :=
  joinSelected (ps := (group11_0States ++ [])) (codes := (readCodes 21 0x3cf78f3cf1d81c792778f92778f4974d84974d87977970004dcb0f907907b0f)) (by decide) (by decide) (by decide +kernel) (verified_append group11_0 (show verifiedNodes 0xfffff0f0ccccc0c0 target 4 [] from True.intro))

def group10_1States : List Position := (readCodes 3 0xb53a53953).map (stepNumber 0xfffff0f0ccccc0c0 nodeState10)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group10_1 : verifiedNodes 0xfffff0f0ccccc0c0 target 5 group10_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 12 [133, 1088], .cut 12 [133, 1088], .cut 18 [100, 1088]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound10 : excluded 0xfffff0f0ccccc0c0 target 6 nodeState10 :=
  joinSelected (ps := (group10_0States ++ ([nodeState11] ++ (group10_1States ++ [])))) (codes := (readCodes 108 0x1d81c71c778f69c78f78f1c71c71d869c1d70001c71c70003cf3cf0001c71c70003cf3cf0001d81d800078f78f0001d81d800078f78f4d869c4984971c71c749769c4974d81c71c7497c33497c6678f78fc66c3348749778f487000000bbb4dc1c71c70003cf3cf0001c71c74dc3cf3cf4dc1d81d8c7a78f78fc7a1d81d84dc78f78f0000007970004974974dc0004dcb0f000b0f907000907907000907b0f000b0f)) (by decide) (by decide) (by decide +kernel) (verified_append group10_0 (verified_append (show verifiedNodes 0xfffff0f0ccccc0c0 target 5 [nodeState11] from ⟨nodeBound11, True.intro⟩) (verified_append group10_1 (show verifiedNodes 0xfffff0f0ccccc0c0 target 5 [] from True.intro))))

def group9_1States : List Position := (readCodes 3 0xc31f21e21).map (stepNumber 0xfffff0f0ccccc0c0 nodeState9)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group9_1 : verifiedNodes 0xfffff0f0ccccc0c0 target 6 group9_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 5 [67], .cut 10 [100], .cut 5 [67]] (by decide +kernel)

def nodeState12 : Position := ([0xccccc0c0, 0xff00f000cc00c0, 0xf0f00000c0c0000, 0x333330300000c0c0, 0x33ff30f000ccc0c0, 0x5555505044444040], 3746767222359244992, 71777149866737856, 3689345502463180992, 1)

def group12_0States : List Position := (readCodes 16 0xb43743742642542442a51951b41741b31631740640540440).map (stepNumber 0xfffff0f0ccccc0c0 nodeState12)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group12_0 : verifiedNodes 0xfffff0f0ccccc0c0 target 5 group12_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 1 [100, 1027], .cut 1 [100], .cut 2 [1091], .cut 1 [100], .cut 5 [67], .cut 19 [], .cut 5 [67], .cut 19 [], .cut 12 [133, 1088, 1029], .cut 13 [133, 1088, 1029], .cut 1 [34, 133], .cut 18 [100, 1088], .cut 1 [3106, 133], .cut 5 [67], .cut 1 [2146, 133], .cut 5 [67]] (by decide +kernel)

def nodeState13 : Position := ([0xccccc0c0, 0xff00f000cc00c0, 0xf0f00000c0c0000, 0x1155105000444040, 0x333330300000c0c0, 0x5555505044444040], 1248922407453081664, 3746767222359244992, 6148909171917209664, 0)

def group13_0States : List Position := (readCodes 1 0x131).map (stepNumber 0xfffff0f0ccccc0c0 nodeState13)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group13_0 : verifiedNodes 0xfffff0f0ccccc0c0 target 4 group13_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 12 [133, 1088, 1029]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound13 : excluded 0xfffff0f0ccccc0c0 target 5 nodeState13 :=
  joinSelected (ps := (group13_0States ++ [])) (codes := (readCodes 17 0x1c778f78f9271d84d84974974d87977970004dc1e69079071e6)) (by decide) (by decide) (by decide +kernel) (verified_append group13_0 (show verifiedNodes 0xfffff0f0ccccc0c0 target 4 [] from True.intro))

def group12_1States : List Position := (readCodes 3 0xb54a54954).map (stepNumber 0xfffff0f0ccccc0c0 nodeState12)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group12_1 : verifiedNodes 0xfffff0f0ccccc0c0 target 5 group12_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 12 [133, 1088], .cut 12 [133, 1088], .cut 18 [100, 1088]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound12 : excluded 0xfffff0f0ccccc0c0 target 6 nodeState12 :=
  joinSelected (ps := (group12_0States ++ ([nodeState13] ++ (group12_1States ++ [])))) (codes := (readCodes 96 0x1c71c700069c69c0001c71c700069c69c1d81c71c792769c69c9271c71c71d869c1d700000078f4d869c4984971c71c749769c4974d81c71c7bbb000bbb497000497497000497bbb000bbb497c33497c661d81d8c66c334874971d8487c7a1c71c70003cf3c70001c71c7c7a3cf1cf0000007970001d81d8c7a000c7a6bb0006bb9070009079070009076bb0006bb)) (by decide) (by decide) (by decide +kernel) (verified_append group12_0 (verified_append (show verifiedNodes 0xfffff0f0ccccc0c0 target 5 [nodeState13] from ⟨nodeBound13, True.intro⟩) (verified_append group12_1 (show verifiedNodes 0xfffff0f0ccccc0c0 target 5 [] from True.intro))))

def group9_2States : List Position := (readCodes 5 0xe41d41c41f31e31).map (stepNumber 0xfffff0f0ccccc0c0 nodeState9)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group9_2 : verifiedNodes 0xfffff0f0ccccc0c0 target 6 group9_2States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 5 [67], .cut 19 [], .cut 5 [67], .cut 12 [133, 1088], .cut 13 [133, 1088]] (by decide +kernel)

def nodeState14 : Position := ([0xccccc0c0, 0xff00f000cc00c0, 0xf0f00000c0c0000, 0x333330300000c0c0, 0x5500500044004000, 0x5555505044444040], 6124983455294963712, 71777149866737856, 6148909171917209664, 3)

def group14_0States : List Position := (readCodes 7 0x442941541740640540440).map (stepNumber 0xfffff0f0ccccc0c0 nodeState14)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group14_0 : verifiedNodes 0xfffff0f0ccccc0c0 target 5 group14_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 2 [3074], .cut 1 [100, 1061], .cut 2 [3074], .cut 1 [100, 3109], .cut 1 [100, 1059], .cut 12 [133, 1088], .cut 10 [100]] (by decide +kernel)

def nodeState15 : Position := ([0xccccc0c0, 0xff00f000cc00c0, 0xf0f00000c0c0000, 0x333330300000c0c0, 0x5555505044444040, 0x5f0f50004c0c4000], 6849781520459907072, 1085086035421691904, 6124983455294963712, 1)

def group15_0States : List Position := (readCodes 1 0x351).map (stepNumber 0xfffff0f0ccccc0c0 nodeState15)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group15_0 : verifiedNodes 0xfffff0f0ccccc0c0 target 4 group15_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 10 [100, 3107]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound15 : excluded 0xfffff0f0ccccc0c0 target 5 nodeState15 :=
  joinSelected (ps := (group15_0States ++ [])) (codes := (readCodes 25 0x1c73cf69c1c71d878f78f1d81c778f1c71d749769c1c769c1c70004dc797797907b0fb0f907)) (by decide) (by decide) (by decide +kernel) (verified_append group15_0 (show verifiedNodes 0xfffff0f0ccccc0c0 target 4 [] from True.intro))

def group14_1States : List Position := (readCodes 5 0x443752552742642).map (stepNumber 0xfffff0f0ccccc0c0 nodeState14)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group14_1 : verifiedNodes 0xfffff0f0ccccc0c0 target 5 group14_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 10 [100], .cut 18 [100, 1088], .cut 17 [1027], .cut 18 [100, 1088], .cut 19 []] (by decide +kernel)

end Rowsfffff0f0ccccc0c0h10

end SixInput128114
