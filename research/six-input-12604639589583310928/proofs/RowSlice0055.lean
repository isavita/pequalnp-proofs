import RowSlice0054

namespace SixInput128114
open SynthesisBounds TableRestriction

namespace Rowsfffff0f0ccccc0c0h10
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group77_1 : verifiedNodes 0xfffff0f0ccccc0c0 target 7 group77_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 1 [1058], .cut 1 [1058], .cut 5 [], .cut 12 [1091], .cut 5 [], .cut 13 [1091], .cut 13 [1091], .cut 5 [], .cut 1 [2082], .cut 5 [], .cut 5 [], .cut 1 [1058], .cut 1 [1058], .cut 1 [1058], .cut 1 [1058], .cut 14 [1058]] (by decide +kernel)

def nodeState78 : Position := ([0xccccc0c0, 0xf0f00000c0c0, 0xff00f000cc00c0, 0xf0f00000c0c0000, 0xfff00f00ccc00c0, 0x3333303000000000, 0x5555505044444040, 0x5f5f50504c4c4040], 6872299862198337600, 1085086035421691904, 6148909171917209664, 1)

def group78_0States : List Position := (readCodes 3 0x54372072).map (stepNumber 0xfffff0f0ccccc0c0 nodeState78)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group78_0 : verifiedNodes 0xfffff0f0ccccc0c0 target 6 group78_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 13 [1091], .cut 10 [3074], .cut 1 [1025]] (by decide +kernel)

def nodeState79 : Position := ([0xccccc0c0, 0xf0f00000c0c0, 0xff00f000cc00c0, 0xccc00c00ccc00c0, 0xf0f00000c0c0000, 0x5555505044444040, 0x5f5f50504c4c4040], 922112848552526016, 1152641060636983488, 3689345502463131648, 2)

def group79_0States : List Position := (readCodes 2 0x363063).map (stepNumber 0xfffff0f0ccccc0c0 nodeState79)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group79_0 : verifiedNodes 0xfffff0f0ccccc0c0 target 5 group79_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 13 [1091, 2112], .cut 10 [3074]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound79 : excluded 0xfffff0f0ccccc0c0 target 6 nodeState79 :=
  joinSelected (ps := (group79_0States ++ [])) (codes := (readCodes 25 0x1c700092792700069c92769cc34497c334979277977974dcc7a78f1d81d878f9079071e8b0f)) (by decide) (by decide) (by decide +kernel) (verified_append group79_0 (show verifiedNodes 0xfffff0f0ccccc0c0 target 5 [] from True.intro))

def group78_1States : List Position := (readCodes 7 0x75374274174074264064).map (stepNumber 0xfffff0f0ccccc0c0 nodeState78)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group78_1 : verifiedNodes 0xfffff0f0ccccc0c0 target 6 group78_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 38 [], .cut 15 [2050], .cut 13 [1091], .cut 10 [1026], .cut 15 [2050], .cut 10 [3074], .cut 1 [1058]] (by decide +kernel)

def nodeState80 : Position := ([0xccccc0c0, 0xf0f00000c0c0, 0xff00f000cc00c0, 0xf0f00000c0c0000, 0xfff00f00ccc00c0, 0x4c4c40404c4c4040, 0x5555505044444040], 5497839890014683200, 3689345502463131648, 6872299862198337600, 3)

def group80_0States : List Position := (readCodes 2 0x254054).map (stepNumber 0xfffff0f0ccccc0c0 nodeState80)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group80_0 : verifiedNodes 0xfffff0f0ccccc0c0 target 5 group80_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 5 [], .cut 15 [2050]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound80 : excluded 0xfffff0f0ccccc0c0 target 6 nodeState80 :=
  joinSelected (ps := (group80_0States ++ [])) (codes := (readCodes 24 0x1c71c769c9269270009270004d84974979279274dc4dcc7a1d878f78f1d8907907b8f1e6)) (by decide) (by decide) (by decide +kernel) (verified_append group80_0 (show verifiedNodes 0xfffff0f0ccccc0c0 target 5 [] from True.intro))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound78 : excluded 0xfffff0f0ccccc0c0 target 7 nodeState78 :=
  joinSelected (ps := (group78_0States ++ ([nodeState79] ++ (group78_1States ++ ([nodeState80] ++ []))))) (codes := (readCodes 36 0x1c7000927927000c3469c92769c00000000000069c00069c0009270009270004d869c4970004dc4dc0001d878f78f1d81e8b8fb8f1e8)) (by decide) (by decide) (by decide +kernel) (verified_append group78_0 (verified_append (show verifiedNodes 0xfffff0f0ccccc0c0 target 6 [nodeState79] from ⟨nodeBound79, True.intro⟩) (verified_append group78_1 (verified_append (show verifiedNodes 0xfffff0f0ccccc0c0 target 6 [nodeState80] from ⟨nodeBound80, True.intro⟩) (show verifiedNodes 0xfffff0f0ccccc0c0 target 6 [] from True.intro)))))

def group77_2States : List Position := (readCodes 8 0xd54954c54854454054f63e63).map (stepNumber 0xfffff0f0ccccc0c0 nodeState77)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group77_2 : verifiedNodes 0xfffff0f0ccccc0c0 target 7 group77_2States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 15 [1058], .cut 18 [], .cut 1 [], .cut 1 [1058], .cut 1 [], .cut 1 [1058], .cut 1 [1058], .cut 1 [1058]] (by decide +kernel)

def nodeState81 : Position := ([0xccccc0c0, 0xf0f00000c0c0, 0xff00f000cc00c0, 0xccc00c00ccc00c0, 0xf0f00000c0c0000, 0x5555505044444040], 922112848552526016, 1152641060636983488, 3689345502463131648, 2)

def group81_0States : List Position := (readCodes 18 0xf43e43d43c43f32e32d32c32f31e31d31c31f30730e30d30530c30).map (stepNumber 0xfffff0f0ccccc0c0 nodeState81)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group81_0 : verifiedNodes 0xfffff0f0ccccc0c0 target 6 group81_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 25 [2082], .cut 1 [1060], .cut 2 [1058], .cut 11 [1091, 2112], .cut 1 [3108], .cut 2 [1058], .cut 5 [], .cut 7 [2113], .cut 5 [], .cut 5 [], .cut 1 [1058], .cut 1 [1058], .cut 1 [1058], .cut 10 [], .cut 1 [1058], .cut 1 [1058], .cut 5 [], .cut 1 [1058]] (by decide +kernel)

def nodeState82 : Position := ([0xccccc0c0, 0xf0f00000c0c0, 0xff00f000cc00c0, 0x444004004440040, 0xccc00c00ccc00c0, 0xf0f00000c0c0000, 0x5555505044444040], 307370949517508672, 922112848552526016, 6148909171917209664, 0)

def group82_0States : List Position := (readCodes 4 0x232132231131).map (stepNumber 0xfffff0f0ccccc0c0 nodeState82)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group82_0 : verifiedNodes 0xfffff0f0ccccc0c0 target 5 group82_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 30 [3137], .cut 5 [], .cut 10 [], .cut 1 [2050, 1091]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound82 : excluded 0xfffff0f0ccccc0c0 target 6 nodeState82 :=
  joinSelected (ps := (group82_0States ++ [])) (codes := (readCodes 25 0x4d83cf4973cfc743cf9281c74974d84974d89274dc0000004dc78f00000078fb0f4b34b3b0f)) (by decide) (by decide) (by decide +kernel) (verified_append group82_0 (show verifiedNodes 0xfffff0f0ccccc0c0 target 5 [] from True.intro))

def nodeState83 : Position := ([0xccccc0c0, 0xf0f00000c0c0, 0xff00f000cc00c0, 0xccc00c00ccc00c0, 0xf0f00000c0c0000, 0x5555505044444040, 0x5ddd50d04ccc40c0], 6763651070952227008, 922112848552526016, 6148909171917209664, 1)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound83 : excluded 0xfffff0f0ccccc0c0 target 6 nodeState83 :=
  joinSelected (ps := []) (codes := (readCodes 24 0x3cfc76497497c764981c74971c7c741c7927c7a4dc4dcc7a3e078f78f3e03eeb0fb0f3ee)) (by decide) (by decide) (by decide +kernel) (show verifiedNodes 0xfffff0f0ccccc0c0 target 5 [] from True.intro)

def group81_1States : List Position := (readCodes 1 0xe53).map (stepNumber 0xfffff0f0ccccc0c0 nodeState81)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group81_1 : verifiedNodes 0xfffff0f0ccccc0c0 target 6 group81_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 38 [2082]] (by decide +kernel)

def nodeState84 : Position := ([0xccccc0c0, 0xf0f00000c0c0, 0xff00f000cc00c0, 0xccc00c00ccc00c0, 0xf0f00000c0c0000, 0x5111501040004000, 0x5555505044444040], 5841538222399700992, 922112848552526016, 6148909171917209664, 3)

def group84_0States : List Position := (readCodes 4 0x254154252152).map (stepNumber 0xfffff0f0ccccc0c0 nodeState84)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group84_0 : verifiedNodes 0xfffff0f0ccccc0c0 target 5 group84_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 10 [1026], .cut 1 [1058], .cut 5 [1025], .cut 1 [1058]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound84 : excluded 0xfffff0f0ccccc0c0 target 6 nodeState84 :=
  joinSelected (ps := (group84_0States ++ [])) (codes := (readCodes 22 0x3cf4981c74971c74970000004979274dc0000004dc1d878f78f1d81e8b0fb0f1e8)) (by decide) (by decide) (by decide +kernel) (verified_append group84_0 (show verifiedNodes 0xfffff0f0ccccc0c0 target 5 [] from True.intro))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound81 : excluded 0xfffff0f0ccccc0c0 target 7 nodeState81 :=
  joinSelected (ps := (group81_0States ++ ([nodeState82] ++ ([nodeState83] ++ (group81_1States ++ ([nodeState84] ++ [])))))) (codes := (readCodes 80 0xc741c71c70009273cf3cf0009271c71c7000c743cf3cf000927497497000c33c76c33000c33497497000927c76927000c7a9277970004dce3b7970004dc9274dc000c7ae3bc7a00078f92778f0001d8c331d80001d89271d800078fc3378f000b0f0009070001e89279070001e80001e8000b0f927b0f)) (by decide) (by decide) (by decide +kernel) (verified_append group81_0 (verified_append (show verifiedNodes 0xfffff0f0ccccc0c0 target 6 [nodeState82] from ⟨nodeBound82, True.intro⟩) (verified_append (show verifiedNodes 0xfffff0f0ccccc0c0 target 6 [nodeState83] from ⟨nodeBound83, True.intro⟩) (verified_append group81_1 (verified_append (show verifiedNodes 0xfffff0f0ccccc0c0 target 6 [nodeState84] from ⟨nodeBound84, True.intro⟩) (show verifiedNodes 0xfffff0f0ccccc0c0 target 6 [] from True.intro))))))

def group77_3States : List Position := (readCodes 5 0xf54b54e54a54654).map (stepNumber 0xfffff0f0ccccc0c0 nodeState77)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group77_3 : verifiedNodes 0xfffff0f0ccccc0c0 target 7 group77_3States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 18 [], .cut 1 [1058], .cut 1 [1058], .cut 1 [], .cut 1 [1058]] (by decide +kernel)

end Rowsfffff0f0ccccc0c0h10

end SixInput128114
