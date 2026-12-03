import ElevenBranch2

namespace SixInput128114.RootEleven
open SynthesisBounds TableRestriction

def group2_6States : List Position := (readCodes 4 0xe64a64d64964).map (stepNumber 0xffffffffffffffff nodeState2)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group2_6 : verifiedNodes 0xffffffffffffffff target 7 group2_6States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 29 [], .cut 40 [], .cut 29 [], .cut 40 []] (by decide +kernel)

def nodeState14 : Position := ([0xffffffff, 0xffff0000ffff, 0xff00ff00ff00ff, 0xf0f0f0f0f0f0f0f, 0x3333333333333333, 0x5050505050500000, 0x5555555555555555], 5787213827046113280, 1085102592571211775, 6148914691236517205, 3)

def group14_0States : List Position := (readCodes 23 0xb65765754654554454953553752652552452751a51651251951551451750650550450).map (stepNumber 0xffffffffffffffff nodeState14)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group14_0 : verifiedNodes 0xffffffffffffffff target 6 group14_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 19 [], .cut 18 [], .cut 19 [], .cut 18 [], .cut 18 [], .cut 19 [], .cut 31 [], .cut 18 [], .cut 18 [], .cut 31 [], .cut 19 [], .cut 26 [], .cut 34 [], .cut 26 [], .cut 34 [], .cut 44 [], .cut 31 [], .cut 43 [], .cut 22 [], .cut 43 [], .cut 22 [], .cut 31 [], .cut 31 []] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound14 : excluded 0xffffffffffffffff target 7 nodeState14 :=
  joinSelected (ps := (group14_0States ++ [])) (codes := (readCodes 66 0x71e8641451458231c71c58231451458641c714782300082392700092792700092782300082300000041545a00045a71500071571500071545a00045a15600015600000000000000070d15600070d0a30000a3d15000d15d150009050a3000905)) (by decide) (by decide) (by decide +kernel) (verified_append group14_0 (show verifiedNodes 0xffffffffffffffff target 6 [] from True.intro))

def nodeState15 : Position := ([0xffffffff, 0xffff0000ffff, 0xff00ff00ff00ff, 0xf0f0f0f0f0f0f0f, 0xf0f0f0f0f0fffff, 0x3333333333333333, 0x5050505050500000, 0x5555555555555555], 5787213827046113280, 1085102592571211775, 6148914691236517205, 3)

def group15_0States : List Position := (readCodes 4 0x164163261161).map (stepNumber 0xffffffffffffffff nodeState15)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group15_0 : verifiedNodes 0xffffffffffffffff target 6 group15_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 13 [], .cut 14 [], .cut 44 [], .cut 29 []] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound15 : excluded 0xffffffffffffffff target 7 nodeState15 :=
  joinSelected (ps := (group15_0States ++ [])) (codes := (readCodes 23 0x71e1451c514514782392792782300000045a71571545a25a00000025a0a3d15d150a3)) (by decide) (by decide) (by decide +kernel) (verified_append group15_0 (show verifiedNodes 0xffffffffffffffff target 6 [] from True.intro))

def group2_7States : List Position := (readCodes 4 0xf65e65d65c65).map (stepNumber 0xffffffffffffffff nodeState2)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group2_7 : verifiedNodes 0xffffffffffffffff target 7 group2_7States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 32 [], .cut 14 [], .cut 32 [], .cut 14 []] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound2 : excluded 0xffffffffffffffff target 8 nodeState2 :=
  joinSelected (ps := (group2_0States ++ ([nodeState3] ++ (group2_1States ++ ([nodeState5] ++ (group2_2States ++ (group2_3States ++ (group2_4States ++ ([nodeState9] ++ ([nodeState11] ++ (group2_5States ++ ([nodeState12] ++ ([nodeState13] ++ (group2_6States ++ ([nodeState14] ++ ([nodeState15] ++ (group2_7States ++ []))))))))))))))))) (codes := (readCodes 324 0x8641451450008231c71c50008231451450008641c714700000014514500000071e71e00000014514500000071e71e00000082382300000092792700000082382300000092792700000061a61a00000514500500000561a00500000014504500008782300700000592700500000582300500008792708500000000041500045a14514500071534d34500071514514500045a34d14d000797823795000715a2b715000715823715000797a2b71700071500071500045a00045a00045a00045a00071500071500071500500500045a20d00d00045a00500500071520d20500025a14514500000061a21a00000014514500025a61a25a0002dc82325c00025ac3325a00025a82325a0002dcc332da00000000070d00025a00070d00025a00025a00000000000000000000500500025a00025a00025a00500500000000040500025aba705a000000715715000000ba7ba700025a7157150000e4145145000d15926d15000d151451450000e4926d160000a3000023000d15823d15000d15000d150000a3823d17000d150009050000a30009050000a30000a3000d15000d15000d150050050000a30000a30000a3005005000d150008050002ab715715000d15ba7d15000d157157150002abba7c5a000d1525ad150000a3a7a0a30000a325a915000d15a7a915)) (by decide) (by decide) (by decide +kernel) (verified_append group2_0 (verified_append (show verifiedNodes 0xffffffffffffffff target 7 [nodeState3] from ⟨nodeBound3, True.intro⟩) (verified_append group2_1 (verified_append (show verifiedNodes 0xffffffffffffffff target 7 [nodeState5] from ⟨nodeBound5, True.intro⟩) (verified_append group2_2 (verified_append group2_3 (verified_append group2_4 (verified_append (show verifiedNodes 0xffffffffffffffff target 7 [nodeState9] from ⟨nodeBound9, True.intro⟩) (verified_append (show verifiedNodes 0xffffffffffffffff target 7 [nodeState11] from ⟨nodeBound11, True.intro⟩) (verified_append group2_5 (verified_append (show verifiedNodes 0xffffffffffffffff target 7 [nodeState12] from ⟨nodeBound12, True.intro⟩) (verified_append (show verifiedNodes 0xffffffffffffffff target 7 [nodeState13] from ⟨nodeBound13, True.intro⟩) (verified_append group2_6 (verified_append (show verifiedNodes 0xffffffffffffffff target 7 [nodeState14] from ⟨nodeBound14, True.intro⟩) (verified_append (show verifiedNodes 0xffffffffffffffff target 7 [nodeState15] from ⟨nodeBound15, True.intro⟩) (verified_append group2_7 (show verifiedNodes 0xffffffffffffffff target 7 [] from True.intro)))))))))))))))))

def group1_1States : List Position := (readCodes 23 0xe60a60d60960c60860f50b50750350e50a50d50950550150c50850f40b40e40a40d40).map (stepNumber 0xffffffffffffffff nodeState1)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group1_1 : verifiedNodes 0xffffffffffffffff target 8 group1_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 6 [], .cut 38 [], .cut 4 [], .cut 12 [], .cut 6 [], .cut 45 [], .cut 4 [], .cut 46 [], .cut 6 [], .cut 47 [], .cut 48 [], .cut 47 [], .cut 4 [], .cut 49 [], .cut 6 [], .cut 45 [], .cut 48 [], .cut 50 [], .cut 4 [], .cut 51 [], .cut 40 [], .cut 52 [], .cut 4 []] (by decide +kernel)

def nodeState16 : Position := ([0xffffffff, 0xffff0000ffff, 0xff00ff00ff00ff, 0xf0f0f0f0f0f0f0f, 0x3333333333333333, 0x5555555555550000, 0x5555555555555555], 6148914691236495360, 65535, 6148914691236517205, 3)

def group16_0States : List Position := (readCodes 13 0xc40f30e30d30c30f20e20d20c20f10e10d10c10).map (stepNumber 0xffffffffffffffff nodeState16)


end SixInput128114.RootEleven
