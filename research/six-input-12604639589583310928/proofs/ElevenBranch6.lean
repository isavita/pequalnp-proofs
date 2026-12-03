import ElevenBranch5

namespace SixInput128114.RootEleven
open SynthesisBounds TableRestriction

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound16 : excluded 0xffffffffffffffff target 8 nodeState16 :=
  joinSelected (ps := (group16_0States ++ ([nodeState17] ++ (group16_1States ++ ([nodeState18] ++ (group16_2States ++ (group16_3States ++ (group16_4States ++ ([nodeState21] ++ (group16_5States ++ ([nodeState22] ++ (group16_6States ++ [])))))))))))) (codes := (readCodes 324 0x61a0008641451450008231c71c50008231451450008641c714700086400086400082300082300082300082300086400086400045600045600000514500500000500000500045614504500000500000500041500041500041500041500000500000500008782300700000592700500000582300500008792708500045a14514500071534d34500071514514500045a34d14d00045a00045a00071500071500071500071500045a00045a000797823795000715a2b715000715823715000797a2b71700071500500500045a20d00d00045a00500500071520d20500015614514500000000021a00000014514500015600015600015600015600000000000000000000070d00015600070d0001d8823158000156c331560001568231560001d8c331d600015600500500025a41541500025a00500500015641541500025aba705a000156715715000156ba715600025a7157150000e4145145000d15000d15000d151451450000e40000e40000e40000e4000d15000d15000d150009050000e40009050000e4000064000d15823d15000d15000d150000e4823d17000d150050050000e48660e40000e4005005000d15866c150002ec715715000d15ba7d15000d157157150002ecba7c5a000d15156d150000e4a7a0e40000e4156915000d15a7a915)) (by decide) (by decide) (by decide +kernel) (verified_append group16_0 (verified_append (show verifiedNodes 0xffffffffffffffff target 7 [nodeState17] from ⟨nodeBound17, True.intro⟩) (verified_append group16_1 (verified_append (show verifiedNodes 0xffffffffffffffff target 7 [nodeState18] from ⟨nodeBound18, True.intro⟩) (verified_append group16_2 (verified_append group16_3 (verified_append group16_4 (verified_append (show verifiedNodes 0xffffffffffffffff target 7 [nodeState21] from ⟨nodeBound21, True.intro⟩) (verified_append group16_5 (verified_append (show verifiedNodes 0xffffffffffffffff target 7 [nodeState22] from ⟨nodeBound22, True.intro⟩) (verified_append group16_6 (show verifiedNodes 0xffffffffffffffff target 7 [] from True.intro))))))))))))

def group1_2States : List Position := (readCodes 17 0xc51f41e41d41c41f31e31d31c31f21721e21a21d21921521f60).map (stepNumber 0xffffffffffffffff nodeState1)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group1_2 : verifiedNodes 0xffffffffffffffff target 8 group1_2States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 40 [], .cut 55 [], .cut 62 [], .cut 62 [], .cut 0 [], .cut 0 [], .cut 1 [], .cut 2 [], .cut 4 [], .cut 8 [], .cut 4 [], .cut 11 [], .cut 4 [], .cut 55 [], .cut 4 [], .cut 55 [], .cut 4 []] (by decide +kernel)

def nodeState23 : Position := ([0xffff, 0xffffffff, 0xffff0000ffff, 0xff00ff00ff00ff, 0xf0f0f0f0f0f0f0f, 0x33333333ffffffff, 0x5555555555555555], 3689348818177884159, 4294967295, 3689348814741910323, 1)

def group23_0States : List Position := (readCodes 32 0xc62f52b52e52d52c52852f42b42e42d42c42842f32e32a32d32932c32f61b61e61d61c61861f51b51751f50b50750350).map (stepNumber 0xffffffffffffffff nodeState23)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group23_0 : verifiedNodes 0xffffffffffffffff target 7 group23_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 63 [3109], .cut 4 [], .cut 55 [], .cut 23 [], .cut 4 [], .cut 48 [], .cut 24 [], .cut 4 [], .cut 28 [], .cut 24 [], .cut 28 [], .cut 55 [], .cut 24 [], .cut 58 [], .cut 35 [133, 1094], .cut 58 [], .cut 2 [], .cut 58 [], .cut 58 [], .cut 14 [], .cut 14 [], .cut 58 [], .cut 23 [], .cut 14 [], .cut 14 [], .cut 2 [], .cut 58 [], .cut 24 [], .cut 24 [], .cut 55 [], .cut 58 [], .cut 23 []] (by decide +kernel)

def group23_1States : List Position := (readCodes 24 0xe64d64c64f54e54d54c54f63e63d63c63f53e53d53c53f43e43d43c43f62e62a62d62962).map (stepNumber 0xffffffffffffffff nodeState23)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group23_1 : verifiedNodes 0xffffffffffffffff target 7 group23_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 25 [133, 1094], .cut 58 [], .cut 2 [], .cut 23 [], .cut 58 [], .cut 14 [], .cut 58 [], .cut 64 [], .cut 14 [], .cut 58 [], .cut 24 [], .cut 24 [], .cut 58 [], .cut 64 [], .cut 58 [], .cut 64 [], .cut 58 [], .cut 14 [], .cut 24 [], .cut 24 [], .cut 14 [], .cut 14 [], .cut 40 [1027], .cut 14 []] (by decide +kernel)

def nodeState24 : Position := ([0xffff, 0xffffffff, 0xffff0000ffff, 0xff00ff00ff00ff, 0xf0f0f0f0f0f0f0f, 0x33333333ffffffff, 0x5050505050505050, 0x5555555555555555], 5787213827046133840, 1085102592571150095, 6148914691236517205, 3)

def group24_0States : List Position := (readCodes 1 0x60).map (stepNumber 0xffffffffffffffff nodeState24)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group24_0 : verifiedNodes 0xffffffffffffffff target 6 group24_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 28 []] (by decide +kernel)

def nodeState25 : Position := ([0xffffffff, 0xffff0000ffff, 0xff00ff00ff00ff, 0xf0f0f0f0f0f0f0f, 0x33333333ffffffff, 0x505050505050ffff, 0x5555555555555555], 5787213827046178815, 65535, 5787213827046133840, 1)

def group25_0States : List Position := (readCodes 1 0x50).map (stepNumber 0xffffffffffffffff nodeState25)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group25_0 : verifiedNodes 0xffffffffffffffff target 5 group25_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 19 [1027]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound25 : excluded 0xffffffffffffffff target 6 nodeState25 :=
  joinSelected (ps := (group25_0States ++ [])) (codes := (readCodes 81 0x14561a14561a14582314586382392792782341600500504545600500541582300500592714534514514d45a71571545a823715715a2300500d00520514570d14515515670d70da7a82370d70dc2300501500570d705705ba770d145905145e1a166905905000b8d005866005905b0590590590dd05905905915)) (by decide) (by decide) (by decide +kernel) (verified_append group25_0 (show verifiedNodes 0xffffffffffffffff target 5 [] from True.intro))

def group24_1States : List Position := (readCodes 6 0x262162361061360260).map (stepNumber 0xffffffffffffffff nodeState24)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group24_1 : verifiedNodes 0xffffffffffffffff target 6 group24_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 28 [], .cut 31 [], .cut 28 [], .cut 24 [], .cut 58 [], .cut 23 []] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound24 : excluded 0xffffffffffffffff target 7 nodeState24 :=
  joinSelected (ps := (group24_0States ++ ([nodeState25] ++ (group24_1States ++ [])))) (codes := (readCodes 26 0x14561a82361a86382392792782300545a71571545aa7a000000a7a000d15d15000000000000000)) (by decide) (by decide) (by decide +kernel) (verified_append group24_0 (verified_append (show verifiedNodes 0xffffffffffffffff target 6 [nodeState25] from ⟨nodeBound25, True.intro⟩) (verified_append group24_1 (show verifiedNodes 0xffffffffffffffff target 6 [] from True.intro))))


end SixInput128114.RootEleven
