import ElevenBranch55

namespace SixInput128114.RootEleven
open SynthesisBounds TableRestriction

def group160_2States : List Position := (readCodes 32 0xc63f53e53d53c53f43e43d43c43f62762e62a62d62962562f61b61761f51b51e51a51d51951c51851f41b41e41a41d41).map (stepNumber 0xffffffffffffffff nodeState160)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group160_2 : verifiedNodes 0xffffffffffffffff target 8 group160_2States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 19 [], .cut 38 [], .cut 2 [], .cut 12 [], .cut 19 [], .cut 45 [], .cut 56 [], .cut 47 [], .cut 19 [], .cut 115 [], .cut 56 [], .cut 45 [], .cut 19 [], .cut 59 [], .cut 59 [], .cut 19 [], .cut 62 [], .cut 51 [], .cut 19 [], .cut 52 [], .cut 19 [], .cut 59 [], .cut 19 [], .cut 53 [], .cut 8 [], .cut 53 [], .cut 8 [], .cut 56 [], .cut 8 [], .cut 53 [], .cut 56 [], .cut 53 []] (by decide +kernel)

def group160_3States : List Position := (readCodes 10 0xe64d64c64f54e54d54c54f63e63d63).map (stepNumber 0xffffffffffffffff nodeState160)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group160_3 : verifiedNodes 0xffffffffffffffff target 8 group160_3States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 19 [], .cut 19 [], .cut 53 [], .cut 56 [], .cut 93 [4], .cut 126 [4], .cut 56 [], .cut 39 [4], .cut 19 [], .cut 19 []] (by decide +kernel)

def nodeState164 : Position := ([0xffffffff, 0x555500005555, 0xffff0000ffff, 0xff00ff00ff00ff, 0xf0f0f0f0f0f0f0f, 0x3333333333333333, 0x5050505050505050, 0x5555555555555555], 5787213827046133840, 1085102592571150095, 6148914691236517205, 3)

def group164_0States : List Position := (readCodes 32 0x565465964564763663563463762a62662262962562162462b61761361a61661261961561161861461061760660560460).map (stepNumber 0xffffffffffffffff nodeState164)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group164_0 : verifiedNodes 0xffffffffffffffff target 7 group164_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 31 [], .cut 55 [3], .cut 80 [], .cut 31 [], .cut 2 [], .cut 19 [], .cut 31 [], .cut 19 [], .cut 19 [], .cut 19 [], .cut 20 [], .cut 19 [], .cut 20 [], .cut 19 [], .cut 19 [], .cut 19 [], .cut 19 [], .cut 19 [], .cut 19 [], .cut 19 [], .cut 2 [], .cut 19 [], .cut 31 [], .cut 19 [], .cut 84 [], .cut 58 [], .cut 84 [], .cut 31 [], .cut 29 [], .cut 29 [], .cut 43 [], .cut 31 []] (by decide +kernel)

def group164_1States : List Position := (readCodes 4 0xb76776765665).map (stepNumber 0xffffffffffffffff nodeState164)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group164_1 : verifiedNodes 0xffffffffffffffff target 7 group164_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 43 [], .cut 31 [], .cut 13 [], .cut 19 []] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound164 : excluded 0xffffffffffffffff target 8 nodeState164 :=
  joinSelected (ps := (group164_0States ++ (group164_1States ++ []))) (codes := (readCodes 78 0x71e86461a61a82369c61c82361a61a86469c69a82300082392700092792700092782300082300000000545a00045a71500071571500071545a00045a1560001560000000000000000001560001560000000000000000000000000000000000000a30000a39050009059050009050a30000a3)) (by decide) (by decide) (by decide +kernel) (verified_append group164_0 (verified_append group164_1 (show verifiedNodes 0xffffffffffffffff target 7 [] from True.intro)))

def group160_4States : List Position := (readCodes 4 0xf65e65d65c65).map (stepNumber 0xffffffffffffffff nodeState160)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group160_4 : verifiedNodes 0xffffffffffffffff target 8 group160_4States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 56 [], .cut 19 [], .cut 19 [], .cut 56 []] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound160 : excluded 0xffffffffffffffff target 9 nodeState160 :=
  joinSelected (ps := (group160_0States ++ ([nodeState161] ++ (group160_1States ++ ([nodeState163] ++ (group160_2States ++ (group160_3States ++ ([nodeState164] ++ (group160_4States ++ []))))))))) (codes := (readCodes 180 0x86461a61a00082369c61c00082361a61a00086469c69a00045661a41600000571e00500000561a00500045671e45500008782300700000592700500000582300500008792708500045ad3641a00071561a715000715d3671500045a61a716000797823795000715a2b715000715823715000797a2b71700071500500500045a20d00d00045a00500500071520d20500015600015600000061a61a000000000155000000000145000000823823000000864864000000823823000000864864000000005005000000415415000000005005000000415415000000ba7ba7000000715715000000ba7ba700000071571500000000070d000d15000d15000905000905000905000905000d15000d15)) (by decide) (by decide) (by decide +kernel) (verified_append group160_0 (verified_append (show verifiedNodes 0xffffffffffffffff target 8 [nodeState161] from ⟨nodeBound161, True.intro⟩) (verified_append group160_1 (verified_append (show verifiedNodes 0xffffffffffffffff target 8 [nodeState163] from ⟨nodeBound163, True.intro⟩) (verified_append group160_2 (verified_append group160_3 (verified_append (show verifiedNodes 0xffffffffffffffff target 8 [nodeState164] from ⟨nodeBound164, True.intro⟩) (verified_append group160_4 (show verifiedNodes 0xffffffffffffffff target 8 [] from True.intro)))))))))

def group0_7States : List Position := (readCodes 1 0xd51).map (stepNumber 0xffffffffffffffff nodeState0)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group0_7 : verifiedNodes 0xffffffffffffffff target 9 group0_7States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 25 []] (by decide +kernel)

def nodeState165 : Position := ([0xffffffff, 0xaaaa0000aaaa, 0xffff0000ffff, 0xff00ff00ff00ff, 0xf0f0f0f0f0f0f0f, 0x3333333333333333, 0x5555555555555555], 187647121205930, 281470681808895, 6148914691236517205, 2)

def group165_0States : List Position := (readCodes 4 0xd10510c10410).map (stepNumber 0xffffffffffffffff nodeState165)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group165_0 : verifiedNodes 0xffffffffffffffff target 8 group165_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 52 [], .cut 29 [], .cut 55 [], .cut 2 []] (by decide +kernel)

def nodeState166 : Position := ([0xffff5555, 0xffffffff, 0xffff0000ffff, 0xff00ff00ff00ff, 0xf0f0f0f0f0f0f0f, 0x3333333333333333, 0x5555555555555555], 4294923605, 4294967295, 187647121205930, 2)

def group166_0States : List Position := (readCodes 21 0xc40840f30b30e30a30d30930c30830f20b20e20a20d20920c20820f10b10710).map (stepNumber 0xffffffffffffffff nodeState166)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group166_0 : verifiedNodes 0xffffffffffffffff target 7 group166_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 29 [], .cut 29 [], .cut 29 [], .cut 60 [], .cut 28 [], .cut 19 [], .cut 19 [], .cut 19 [], .cut 19 [], .cut 2 [], .cut 94 [], .cut 26 [], .cut 84 [], .cut 27 [], .cut 104 [], .cut 27 [], .cut 28 [], .cut 26 [], .cut 84 [], .cut 20 [], .cut 28 []] (by decide +kernel)


end SixInput128114.RootEleven
