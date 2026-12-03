import ElevenBranch56

namespace SixInput128114.RootEleven
open SynthesisBounds TableRestriction

def nodeState167 : Position := ([0xffffffff, 0xffff0000ffff, 0xff00ff00ff00ff, 0xf0f0f0f0f0f0f0f, 0xf0f0f0fffff5f5f, 0x3333333333333333, 0x5555555555555555], 1085102596613431135, 4294923605, 1085102592571150095, 1)

def group167_0States : List Position := (readCodes 31 0xb64a64964864b54a54954854b43743742642542442b41741341641541841441a21921750550740640540440630430).map (stepNumber 0xffffffffffffffff nodeState167)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group167_0 : verifiedNodes 0xffffffffffffffff target 6 group167_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 28 [], .cut 28 [], .cut 29 [], .cut 18 [], .cut 29 [], .cut 18 [], .cut 4 [], .cut 4 [], .cut 35 [2052, 2054, 1152], .cut 2 [], .cut 41 [], .cut 2 [], .cut 18 [], .cut 41 [], .cut 18 [], .cut 18 [], .cut 70 [4, 1120], .cut 26 [], .cut 27 [], .cut 26 [], .cut 27 [], .cut 28 [], .cut 28 [], .cut 43 [], .cut 22 [], .cut 22 [], .cut 43 [], .cut 18 [], .cut 29 [], .cut 29 [], .cut 18 []] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound167 : excluded 0xffffffffffffffff target 7 nodeState167 :=
  joinSelected (ps := (group167_0States ++ [])) (codes := (readCodes 243 0x86461a61a82369c61c82361a61a86469c69a00061a14500092614500061a61a00092692600082382300092792700082382300092792745661a41600571e00500561a00545671e04508782300700592700500582300508792708500000086645a92641a71561a71571592671545a61a716797823795715a2b715715823715797a2b717ba7000ba7715000715715000715ba7000ba771500500545a20d00d45a00500571520d20525a92621a70d61a70d70d92670d25a61a25a78f82378d70dc3370d70d82370d78fc3370f00000000070d00070d70d00070d00000015670d00500525a41501525a00500570d41540570dba7705000715705000ba7ba770d71570d0e461a61a0a39260a30a361a61a0e4926e1a0a30000231668230231660001660a38230a31660009050a30009050a30000a31660001661660050050a30000a30a30050051660008052ab7157150a3ba70a30a37157152abba7c5a4b370d70d0a3a7a0a30a370d70d4b3a7aa5a)) (by decide) (by decide) (by decide +kernel) (verified_append group167_0 (show verifiedNodes 0xffffffffffffffff target 6 [] from True.intro))

def group166_1States : List Position := (readCodes 32 0xc31f21b21e21d21c21821f60b60e60a60d60960c60860f50b50750350e50a50d50950550150c50850f40b40e40a40d40).map (stepNumber 0xffffffffffffffff nodeState166)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group166_1 : verifiedNodes 0xffffffffffffffff target 7 group166_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 4 [], .cut 16 [], .cut 28 [], .cut 20 [], .cut 4 [], .cut 43 [], .cut 43 [], .cut 47 [], .cut 4 [], .cut 22 [], .cut 4 [], .cut 22 [], .cut 28 [], .cut 45 [], .cut 4 [], .cut 43 [], .cut 43 [], .cut 60 [], .cut 28 [], .cut 29 [], .cut 29 [], .cut 29 [], .cut 29 [], .cut 14 [], .cut 4 [], .cut 4 [], .cut 28 [], .cut 19 [], .cut 19 [], .cut 2 [], .cut 94 [], .cut 84 []] (by decide +kernel)

def group166_2States : List Position := (readCodes 32 0xe52d52c52f42e42d42c42f32e32a32d32932c32f61e61a61d61961c61f51751e51d51551c51f41e41d41c41f31e31d31).map (stepNumber 0xffffffffffffffff nodeState166)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group166_2 : verifiedNodes 0xffffffffffffffff target 7 group166_2States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 104 [], .cut 28 [], .cut 84 [], .cut 28 [], .cut 4 [], .cut 28 [], .cut 4 [], .cut 43 [], .cut 4 [], .cut 4 [], .cut 28 [], .cut 4 [], .cut 43 [], .cut 28 [], .cut 29 [], .cut 29 [], .cut 29 [], .cut 29 [], .cut 4 [], .cut 84 [], .cut 35 [2052, 2054], .cut 19 [], .cut 2 [], .cut 53 [], .cut 84 [], .cut 80 [], .cut 19 [], .cut 80 [], .cut 19 [], .cut 43 [], .cut 19 [], .cut 56 []] (by decide +kernel)

def group166_3States : List Position := (readCodes 29 0xf65e65d65c65f64e64d64c64f54e54d54c54f63e63d63c63f53e53d53c53f43e43d43c43f62e62d62c62f52).map (stepNumber 0xffffffffffffffff nodeState166)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group166_3 : verifiedNodes 0xffffffffffffffff target 7 group166_3States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 43 [], .cut 19 [], .cut 29 [], .cut 29 [], .cut 19 [], .cut 84 [], .cut 8 [3], .cut 84 [], .cut 8 [3], .cut 43 [], .cut 105 [], .cut 84 [], .cut 43 [], .cut 84 [], .cut 29 [], .cut 29 [], .cut 84 [], .cut 43 [], .cut 55 [2051], .cut 55 [2051], .cut 43 [], .cut 51 [], .cut 29 [], .cut 29 [], .cut 51 [], .cut 43 [], .cut 29 [], .cut 29 [], .cut 43 []] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound166 : excluded 0xffffffffffffffff target 8 nodeState166 :=
  joinSelected (ps := (group166_0States ++ ([nodeState167] ++ (group166_1States ++ (group166_2States ++ (group166_3States ++ [])))))) (codes := (readCodes 324 0x86461a61a00082369c61c00082361a61a00086469c69a00045661a41600000571e00500000561a00500045671e45500008782300700000592700500000582300500008792708500045a92641a00071561a71500071592671500045a61a716000797823795000715a2b715000715823715000797a2b71700071500500500045a20d00d00045a00500500071520d205000a7a92621a00070d61a70d00070d92670d000a7a61a61a00078f82378d00070dc3370d00070d82370d00078fc3370f00070d005005000a7a415015000a7a00500500070d41540500070dba7705000000715705000000ba7ba700070d71570d0000e461a61a00000092692600000061a61a0000e49260e30000e40000640001668238230001660001660000e48238230001660050050000e48660e40000e40050050001668661e40002ec7157150000e4ba70e40000e47157150002ecba72e400000070d70d0000e4a7a0e40000e470d70d000000a7aa7a00000061a14500000092614500000061a61a000000926926000000000000000000823823000000000000000000823823000000005005000000866866000000005005000000866866000000715715000000ba7ba7000000715715000000ba7ba700000070d70d000000a7aa7a00000070d70d000000a7a156000000000905)) (by decide) (by decide) (by decide +kernel) (verified_append group166_0 (verified_append (show verifiedNodes 0xffffffffffffffff target 7 [nodeState167] from ⟨nodeBound167, True.intro⟩) (verified_append group166_1 (verified_append group166_2 (verified_append group166_3 (show verifiedNodes 0xffffffffffffffff target 7 [] from True.intro))))))

def group165_1States : List Position := (readCodes 20 0xc41841f31b31731331e31a31d31931531131c31831f21b21721f10710e10).map (stepNumber 0xffffffffffffffff nodeState165)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group165_1 : verifiedNodes 0xffffffffffffffff target 8 group165_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 2 [], .cut 91 [], .cut 29 [], .cut 52 [], .cut 50 [], .cut 19 [], .cut 3 [], .cut 29 [], .cut 5 [], .cut 52 [], .cut 7 [], .cut 84 [], .cut 121 [], .cut 29 [], .cut 100 [], .cut 52 [], .cut 3 [], .cut 84 [], .cut 12 [], .cut 29 []] (by decide +kernel)

def nodeState168 : Position := ([0xffffffff, 0xffff0000ffff, 0xff00ff00ff00ff, 0xf0f0f0f0f0f0f0f, 0xf0fafaf0f0fafaf, 0x3333333333333333, 0x5555555555555555], 1085279201626402735, 187647121205930, 1085102592571150095, 1)


end SixInput128114.RootEleven
