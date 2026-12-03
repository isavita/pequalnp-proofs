import ElevenBranch53

namespace SixInput128114.RootEleven
open SynthesisBounds TableRestriction

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound156 : excluded 0xffffffffffffffff target 9 nodeState156 :=
  joinSelected (ps := (group156_0States ++ ([nodeState157] ++ (group156_1States ++ ([nodeState158] ++ (group156_2States ++ (group156_3States ++ ([nodeState159] ++ (group156_4States ++ []))))))))) (codes := (readCodes 204 0x8641451450008231c71c50008231451450008641c714700045661a41600041514514500041561a41500045614514500049782341700041592741500041582341500049792749500045a14514500071534d34500071514514500045a34d14d000797823795000715a2b715000715823715000797a2b71700071541541500045afbb45a00045a415415000715fbb61500025a14514500000061a21a00000014514500025a61a25a0002dc82325c00025ac3325a00025a82325a0002dcc332da00000000001500000014514500000061a61a00000014514500000061a61a000000927927000000823823000000927927000000823823000000000005000000ba7ba7000000715715000000ba7ba700000071571500000000070d000d15000d15000905000905000905000905000d15000d15)) (by decide) (by decide) (by decide +kernel) (verified_append group156_0 (verified_append (show verifiedNodes 0xffffffffffffffff target 8 [nodeState157] from ⟨nodeBound157, True.intro⟩) (verified_append group156_1 (verified_append (show verifiedNodes 0xffffffffffffffff target 8 [nodeState158] from ⟨nodeBound158, True.intro⟩) (verified_append group156_2 (verified_append group156_3 (verified_append (show verifiedNodes 0xffffffffffffffff target 8 [nodeState159] from ⟨nodeBound159, True.intro⟩) (verified_append group156_4 (show verifiedNodes 0xffffffffffffffff target 8 [] from True.intro)))))))))

def group0_6States : List Position := (readCodes 5 0xf41e41d41c41f31).map (stepNumber 0xffffffffffffffff nodeState0)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group0_6 : verifiedNodes 0xffffffffffffffff target 9 group0_6States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 67 [], .cut 49 [], .cut 124 [], .cut 46 [], .cut 125 []] (by decide +kernel)

def nodeState160 : Position := ([0xffffffff, 0x555500005555, 0xffff0000ffff, 0xff00ff00ff00ff, 0xf0f0f0f0f0f0f0f, 0x3333333333333333, 0x5555555555555555], 93823560602965, 281470681808895, 6148914691236517205, 0)

def group160_0States : List Position := (readCodes 4 0xd10510c10410).map (stepNumber 0xffffffffffffffff nodeState160)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group160_0 : verifiedNodes 0xffffffffffffffff target 8 group160_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 50 [], .cut 2 [], .cut 55 [], .cut 19 []] (by decide +kernel)

def nodeState161 : Position := ([0xffffaaaa, 0xffffffff, 0xffff0000ffff, 0xff00ff00ff00ff, 0xf0f0f0f0f0f0f0f, 0x3333333333333333, 0x5555555555555555], 4294945450, 4294967295, 93823560602965, 2)

def group161_0States : List Position := (readCodes 21 0xc40840f30b30e30a30d30930c30830f20b20e20a20d20920c20820f10b10710).map (stepNumber 0xffffffffffffffff nodeState161)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group161_0 : verifiedNodes 0xffffffffffffffff target 7 group161_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 19 [], .cut 60 [], .cut 19 [], .cut 29 [], .cut 19 [], .cut 19 [], .cut 19 [], .cut 19 [], .cut 19 [], .cut 19 [], .cut 19 [], .cut 26 [], .cut 19 [], .cut 27 [], .cut 19 [], .cut 27 [], .cut 19 [], .cut 26 [], .cut 19 [], .cut 20 [], .cut 19 []] (by decide +kernel)

def nodeState162 : Position := ([0xffffffff, 0xffff0000ffff, 0xff00ff00ff00ff, 0xf0f0f0f0f0f0f0f, 0xf0f0f0fffffafaf, 0x3333333333333333, 0x5555555555555555], 1085102596613451695, 4294945450, 1085102592571150095, 1)

def group162_0States : List Position := (readCodes 32 0x864b54a54954854b43743742642542442632432a61961b41741341641541841441731531750550740640540440630430).map (stepNumber 0xffffffffffffffff nodeState162)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group162_0 : verifiedNodes 0xffffffffffffffff target 6 group162_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 28 [], .cut 28 [], .cut 28 [], .cut 18 [], .cut 41 [], .cut 18 [], .cut 4 [], .cut 56 [], .cut 19 [], .cut 19 [], .cut 19 [], .cut 2 [], .cut 18 [], .cut 19 [], .cut 18 [], .cut 18 [], .cut 19 [], .cut 19 [], .cut 19 [], .cut 53 [], .cut 53 [], .cut 26 [], .cut 27 [], .cut 26 [], .cut 27 [], .cut 19 [], .cut 19 [], .cut 43 [], .cut 22 [], .cut 22 [], .cut 43 [], .cut 19 []] (by decide +kernel)

def group162_1States : List Position := (readCodes 3 0xb64a64964).map (stepNumber 0xffffffffffffffff nodeState162)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group162_1 : verifiedNodes 0xffffffffffffffff target 6 group162_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 18 [], .cut 18 [], .cut 19 []] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound162 : excluded 0xffffffffffffffff target 7 nodeState162 :=
  joinSelected (ps := (group162_0States ++ (group162_1States ++ []))) (codes := (readCodes 243 0x86461a61a82369c61c82361a61a86469c69a00061a61a00092692600061a14500092614500082382300092792700082382300092792745661a41641571e41541561a41545671e45549782341741592741541582341549792749500000000545a92641a71561a71571592671545a61a716797823795715a2b715715823715797a2b717ba7000ba7715000715715000715ba7000ba771541541545a00045a45a41541571500061515692615600061a21a00092615515661a1551d8823158156c331561568231561d8c331d600000000015600015615600070d00000070d15600001525a41501525a00025a15641541525aba705a156715715156ba715625a7157150e461a61a90592690590561a9050e4926e1ab8f000b8d905823905905000905b8f8239079050009050a3000d150a30000a39050009059054159050a30000a30a3415415905000905b0d715b05905ba7905905715905b0dba790d4b3156d05905a7a9059051569054b3a7aa5a)) (by decide) (by decide) (by decide +kernel) (verified_append group162_0 (verified_append group162_1 (show verifiedNodes 0xffffffffffffffff target 6 [] from True.intro)))

def group161_1States : List Position := (readCodes 32 0xc31f21b21e21d21c21821f60b60e60a60d60960c60860f50b50750350e50a50d50950550150c50850f40b40e40a40d40).map (stepNumber 0xffffffffffffffff nodeState161)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group161_1 : verifiedNodes 0xffffffffffffffff target 7 group161_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 19 [], .cut 19 [], .cut 19 [], .cut 20 [], .cut 19 [], .cut 43 [], .cut 19 [], .cut 47 [], .cut 19 [], .cut 22 [], .cut 19 [], .cut 22 [], .cut 19 [], .cut 45 [], .cut 19 [], .cut 43 [], .cut 19 [], .cut 19 [], .cut 19 [], .cut 29 [], .cut 19 [], .cut 29 [], .cut 19 [], .cut 19 [], .cut 19 [], .cut 19 [], .cut 19 [], .cut 19 [], .cut 19 [], .cut 19 [], .cut 19 [], .cut 28 []] (by decide +kernel)

def group161_2States : List Position := (readCodes 32 0xc62f52e52d52c52f42e42d42c42f32e32d32c32f61b61e61d61c61861f51751e51d51551c51f41e41d41c41f31e31d31).map (stepNumber 0xffffffffffffffff nodeState161)


end SixInput128114.RootEleven
