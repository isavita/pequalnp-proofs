import ElevenBranch52

namespace SixInput128114.RootEleven
open SynthesisBounds TableRestriction

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group158_0 : verifiedNodes 0xffffffffffffffff target 7 group158_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 13 [], .cut 13 [], .cut 14 [], .cut 13 [], .cut 4 [], .cut 13 [], .cut 13 [], .cut 13 [], .cut 13 [], .cut 19 [], .cut 13 [], .cut 19 [], .cut 13 [], .cut 19 [], .cut 13 [], .cut 19 [], .cut 13 [], .cut 19 [], .cut 13 [], .cut 19 [], .cut 20 [], .cut 13 [], .cut 29 [], .cut 13 [], .cut 19 [], .cut 12 [], .cut 13 [], .cut 13 [], .cut 13 [], .cut 19 [], .cut 19 [], .cut 13 []] (by decide +kernel)

def group158_1States : List Position := (readCodes 32 0x453f43e43d43c43f62e62d62c62f52752e52652d52552c52452f42e42d42c42f32e32d32c32f61e61a61661d61961c61).map (stepNumber 0xffffffffffffffff nodeState158)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group158_1 : verifiedNodes 0xffffffffffffffff target 7 group158_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 19 [], .cut 13 [], .cut 19 [], .cut 13 [], .cut 40 [], .cut 19 [], .cut 19 [], .cut 13 [], .cut 13 [], .cut 13 [], .cut 13 [], .cut 56 [], .cut 31 [], .cut 31 [], .cut 56 [], .cut 26 [], .cut 13 [], .cut 27 [], .cut 13 [], .cut 26 [], .cut 13 [], .cut 34 [], .cut 13 [], .cut 31 [], .cut 19 [], .cut 19 [], .cut 31 [], .cut 13 [], .cut 13 [], .cut 13 [], .cut 13 [], .cut 20 []] (by decide +kernel)

def group158_2States : List Position := (readCodes 28 0xf65b65765f64e64d64c64f54754e54654d54554c54454f63763e63d63563c63f53753e53653d53553c53).map (stepNumber 0xffffffffffffffff nodeState158)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group158_2 : verifiedNodes 0xffffffffffffffff target 7 group158_2States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 13 [], .cut 13 [], .cut 13 [], .cut 29 [], .cut 19 [], .cut 19 [], .cut 19 [], .cut 13 [], .cut 13 [], .cut 19 [], .cut 19 [], .cut 13 [], .cut 13 [], .cut 43 [], .cut 13 [], .cut 22 [], .cut 13 [], .cut 43 [], .cut 13 [], .cut 22 [], .cut 13 [], .cut 31 [], .cut 19 [], .cut 19 [], .cut 31 [], .cut 13 [], .cut 2 [], .cut 13 []] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound158 : excluded 0xffffffffffffffff target 8 nodeState158 :=
  joinSelected (ps := (group158_0States ++ (group158_1States ++ (group158_2States ++ [])))) (codes := (readCodes 244 0x61a0008641451450008231c71c50008231451450008641c714700086400086400082300082300082300082300086400086400045600045600041514514500041500004500045614504500045600000500041500000500041500041500045600045600049782341700041592741500041582341500049792749500045a14514500071534d34500071514514500045a34d14d00045a00045a00071500071500071500071500045a00045a000797823795000715a2b715000715823715000797a2b71700071541541500045aa6e45a00045a415415000715a6e61500015614514500000000093600000014514500015600015600015600015600000000000000000000070d00015600070d0001d8823158000156c331560001568231560001d8c331d600015686601500025a41501500025a86625a00015641541500025aba705a000156715715000156ba715600025a715715000905000905000d15000d15000d15000d15000905000905)) (by decide) (by decide) (by decide +kernel) (verified_append group158_0 (verified_append group158_1 (verified_append group158_2 (show verifiedNodes 0xffffffffffffffff target 7 [] from True.intro))))

def group156_2States : List Position := (readCodes 32 0xd64c64f54e54d54c54f63e63d63c63f53e53d53c53f43e43d43c43f62e62a62d62962c62f52e52d52c52f42b42742f61).map (stepNumber 0xffffffffffffffff nodeState156)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group156_2 : verifiedNodes 0xffffffffffffffff target 8 group156_2States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 13 [], .cut 62 [], .cut 12 [], .cut 13 [], .cut 32 [], .cut 13 [], .cut 32 [], .cut 13 [], .cut 2 [], .cut 25 [2116], .cut 13 [], .cut 36 [], .cut 2 [], .cut 13 [], .cut 13 [], .cut 15 [], .cut 15 [], .cut 13 [], .cut 32 [], .cut 15 [], .cut 11 [], .cut 32 [], .cut 11 [], .cut 15 [], .cut 11 [], .cut 15 [], .cut 13 [], .cut 32 [], .cut 13 [], .cut 32 [], .cut 13 [], .cut 40 []] (by decide +kernel)

def group156_3States : List Position := (readCodes 1 0xe64).map (stepNumber 0xffffffffffffffff nodeState156)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group156_3 : verifiedNodes 0xffffffffffffffff target 8 group156_3States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 13 []] (by decide +kernel)

def nodeState159 : Position := ([0xffffffff, 0xf0f00000f0f0, 0xffff0000ffff, 0xff00ff00ff00ff, 0xf0f0f0f0f0f0f0f, 0x3333333333333333, 0x5050505050505050, 0x5555555555555555], 5787213827046133840, 1085102592571150095, 6148914691236517205, 3)

def group159_0States : List Position := (readCodes 32 0x565465964564763663563463762a62662262962562162462b61761361a61661261961561161861461061760660560460).map (stepNumber 0xffffffffffffffff nodeState159)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group159_0 : verifiedNodes 0xffffffffffffffff target 7 group159_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 80 [], .cut 14 [], .cut 80 [], .cut 14 [], .cut 2 [], .cut 13 [], .cut 31 [], .cut 13 [], .cut 13 [], .cut 13 [], .cut 29 [], .cut 19 [], .cut 29 [], .cut 19 [], .cut 19 [], .cut 19 [], .cut 13 [], .cut 13 [], .cut 19 [], .cut 13 [], .cut 2 [], .cut 13 [], .cut 69 [], .cut 19 [], .cut 71 [], .cut 82 [], .cut 71 [], .cut 82 [], .cut 19 [], .cut 19 [], .cut 33 [], .cut 22 []] (by decide +kernel)

def group159_1States : List Position := (readCodes 4 0xb76776765665).map (stepNumber 0xffffffffffffffff nodeState159)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group159_1 : verifiedNodes 0xffffffffffffffff target 7 group159_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 33 [], .cut 22 [], .cut 20 [], .cut 20 []] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound159 : excluded 0xffffffffffffffff target 8 nodeState159 :=
  joinSelected (ps := (group159_0States ++ (group159_1States ++ []))) (codes := (readCodes 78 0x14586461a61a82369c61c82361a61a86469c69a82300082392700092792700092782300082300000041545a00045a71500071571500071545a00045a25a00025a00000000000000000025a00025a0000000000000000000000000000000000000a30000a39050009059050009050a30000a3)) (by decide) (by decide) (by decide +kernel) (verified_append group159_0 (verified_append group159_1 (show verifiedNodes 0xffffffffffffffff target 7 [] from True.intro)))

def group156_4States : List Position := (readCodes 4 0xf65e65d65c65).map (stepNumber 0xffffffffffffffff nodeState156)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group156_4 : verifiedNodes 0xffffffffffffffff target 8 group156_4States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 32 [], .cut 12 [], .cut 32 [], .cut 12 []] (by decide +kernel)


end SixInput128114.RootEleven
