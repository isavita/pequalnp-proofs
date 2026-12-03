import ElevenBranch57

namespace SixInput128114.RootEleven
open SynthesisBounds TableRestriction

def group168_0States : List Position := (readCodes 3 0x540c40440).map (stepNumber 0xffffffffffffffff nodeState168)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group168_0 : verifiedNodes 0xffffffffffffffff target 7 group168_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 4 [], .cut 69 [], .cut 18 []] (by decide +kernel)

def nodeState169 : Position := ([0xffffffff, 0xffff0000ffff, 0xff00ff00ff00ff, 0xf0f0f0f0f0f0f0f, 0xf0fafaf0f0fafaf, 0xf0fafafffffffff, 0x3333333333333333, 0x5555555555555555], 1085279205668683775, 4294967295, 1085279201626402735, 1)

def group169_0States : List Position := (readCodes 5 0x354353351051340).map (stepNumber 0xffffffffffffffff nodeState169)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group169_0 : verifiedNodes 0xffffffffffffffff target 6 group169_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 18 [], .cut 2 [], .cut 19 [], .cut 80 [], .cut 28 []] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound169 : excluded 0xffffffffffffffff target 7 nodeState169 :=
  joinSelected (ps := (group169_0States ++ [])) (codes := (readCodes 86 0x61a61c61a69a61ad3661ad3682392782392761a71e14514582392782392700061a71e61a71e82386682392700000541a715715716795715715717ba7715715ba771545a45a71571545a45a71521a70d70d25a78d70d70d70f00070d70d00070d15625a70d70d25a25a70d705705ba770d61a0a361ae1a0230231660a39050000a3)) (by decide) (by decide) (by decide +kernel) (verified_append group169_0 (show verifiedNodes 0xffffffffffffffff target 6 [] from True.intro))

def group168_1States : List Position := (readCodes 32 0xe61d61561c61f51e51d51c51f41741e41641d41541c41441f31e31631d31c31431f21e21a21d21921c21f40740e40640).map (stepNumber 0xffffffffffffffff nodeState168)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group168_1 : verifiedNodes 0xffffffffffffffff target 7 group168_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 16 [], .cut 2 [], .cut 14 [], .cut 69 [], .cut 84 [], .cut 35 [2052, 1120], .cut 19 [], .cut 36 [], .cut 53 [], .cut 84 [], .cut 2 [], .cut 13 [], .cut 19 [], .cut 2 [], .cut 13 [], .cut 19 [], .cut 2 [], .cut 69 [], .cut 19 [], .cut 19 [], .cut 2 [], .cut 2 [], .cut 20 [], .cut 19 [], .cut 43 [], .cut 19 [], .cut 56 [], .cut 43 [], .cut 19 [], .cut 13 [], .cut 29 [], .cut 29 []] (by decide +kernel)

def group168_2States : List Position := (readCodes 32 0xc63f53b53e53d53c53853f43b43743f62e62d62c62f52e52d52c52f42742e42642d42542c42442f32e32d32c32f61761).map (stepNumber 0xffffffffffffffff nodeState168)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group168_2 : verifiedNodes 0xffffffffffffffff target 7 group168_2States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 13 [], .cut 19 [], .cut 84 [], .cut 15 [], .cut 84 [], .cut 13 [], .cut 26 [], .cut 84 [], .cut 27 [], .cut 15 [], .cut 26 [], .cut 84 [], .cut 27 [], .cut 69 [], .cut 43 [], .cut 105 [], .cut 84 [], .cut 43 [], .cut 84 [], .cut 29 [], .cut 29 [], .cut 84 [], .cut 29 [], .cut 29 [], .cut 29 [], .cut 43 [], .cut 43 [], .cut 32 [], .cut 13 [], .cut 43 [], .cut 43 [], .cut 13 []] (by decide +kernel)

def group168_3States : List Position := (readCodes 25 0xf65e65d65c65f64b64e64a64d64964c64864f54b54e54a54d54954c54854f63e63a63d63963).map (stepNumber 0xffffffffffffffff nodeState168)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group168_3 : verifiedNodes 0xffffffffffffffff target 7 group168_3States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 29 [], .cut 29 [], .cut 29 [], .cut 29 [], .cut 69 [], .cut 43 [], .cut 43 [], .cut 22 [], .cut 12 [2050], .cut 22 [], .cut 69 [], .cut 43 [], .cut 43 [], .cut 20 [], .cut 13 [], .cut 29 [], .cut 29 [], .cut 29 [], .cut 29 [], .cut 12 [], .cut 69 [], .cut 43 [], .cut 29 [], .cut 29 [], .cut 43 []] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound168 : excluded 0xffffffffffffffff target 8 nodeState168 :=
  joinSelected (ps := (group168_0States ++ ([nodeState169] ++ (group168_1States ++ (group168_2States ++ (group168_3States ++ [])))))) (codes := (readCodes 244 0x86461a61a00082369c61c00082361a61a00086469c69a00000061a61a00000071e71e00000061a14500000071e14500000082382300000092792700000082382300000092792700086661a61a00000071e71e00000061a61a00086671e71e00000082382300086692786600086682382300000092792700000000000500045ad3641a00071561a715000715d3671500045a61a716000797823795000715a2b715000715823715000797a2b71700071500071500045a00045a00045a00045a00071500071500071586671500045aa6e45a00045a86645a000715a6e71500025a00021a00070d61a70d00070d00070d00025a61a25a00078f82378d00070dc3370d00070d82370d00078fc3370f00070d00070d00025a00015600025a00025a00070d00070d00070d86670d00025a00025a00025a86625a00070d00070d00070dba7705000000715705000000ba7ba700070d71570d0009050009050000a30000a30000a30000a3000905000905)) (by decide) (by decide) (by decide +kernel) (verified_append group168_0 (verified_append (show verifiedNodes 0xffffffffffffffff target 7 [nodeState169] from ⟨nodeBound169, True.intro⟩) (verified_append group168_1 (verified_append group168_2 (verified_append group168_3 (show verifiedNodes 0xffffffffffffffff target 7 [] from True.intro))))))

def group165_2States : List Position := (readCodes 32 0xc54f63e63d63c63f53e53d53c53f43e43d43c43f62b62762d61961561f51b51e51a51d51951c51851f41b41e41a41d41).map (stepNumber 0xffffffffffffffff nodeState165)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group165_2 : verifiedNodes 0xffffffffffffffff target 8 group165_2States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 52 [], .cut 38 [], .cut 29 [], .cut 12 [], .cut 52 [], .cut 45 [], .cut 29 [], .cut 47 [], .cut 43 [], .cut 47 [], .cut 29 [], .cut 45 [], .cut 43 [], .cut 120 [], .cut 120 [], .cut 29 [], .cut 62 [], .cut 51 [], .cut 19 [], .cut 84 [], .cut 8 [], .cut 84 [], .cut 8 [], .cut 43 [], .cut 105 [], .cut 84 [], .cut 43 [], .cut 84 [], .cut 29 [], .cut 29 [], .cut 84 [], .cut 43 []] (by decide +kernel)

def group165_3States : List Position := (readCodes 11 0xf65e65d65c65f64e64d64c64f54e54d54).map (stepNumber 0xffffffffffffffff nodeState165)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group165_3 : verifiedNodes 0xffffffffffffffff target 8 group165_3States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 93 [2052], .cut 126 [2052], .cut 43 [], .cut 51 [], .cut 29 [], .cut 29 [], .cut 51 [], .cut 43 [], .cut 29 [], .cut 29 [], .cut 43 []] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound165 : excluded 0xffffffffffffffff target 9 nodeState165 :=
  joinSelected (ps := (group165_0States ++ ([nodeState166] ++ (group165_1States ++ ([nodeState168] ++ (group165_2States ++ (group165_3States ++ []))))))) (codes := (readCodes 172 0x86461a61a00082369c61c00082361a61a00086469c69a00045661a41600000571e00500000561a00500045671e45500008782300700000592700500000582300500008792708500045ad3641a00071561a715000715d3671500045a61a716000797823795000715a2b715000715823715000797a2b71700071500500500045a20d00d00045a00500500071520d20500000000021a0000000001450000008648640000008238230000008648640000008238230000008668660000000050050000008668660000000050050000000000000000007157150000000000000000007157150000000001560009050009050000e40000e40000e40000e4000905000905)) (by decide) (by decide) (by decide +kernel) (verified_append group165_0 (verified_append (show verifiedNodes 0xffffffffffffffff target 8 [nodeState166] from ⟨nodeBound166, True.intro⟩) (verified_append group165_1 (verified_append (show verifiedNodes 0xffffffffffffffff target 8 [nodeState168] from ⟨nodeBound168, True.intro⟩) (verified_append group165_2 (verified_append group165_3 (show verifiedNodes 0xffffffffffffffff target 8 [] from True.intro)))))))


end SixInput128114.RootEleven
