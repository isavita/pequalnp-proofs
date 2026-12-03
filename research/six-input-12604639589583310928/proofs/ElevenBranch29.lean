import ElevenBranch28

namespace SixInput128114.RootEleven
open SynthesisBounds TableRestriction

def nodeState89 : Position := ([0xffffffff, 0xffff0000ffff, 0xff00ff00ff00ff, 0xf0f0f0f0f0f0f0f, 0xf0fafaf0f0fafaf, 0x33333333ffffffff, 0x5555555555555555], 1085279201626402735, 187647121205930, 1085102592571150095, 1)

def group89_0States : List Position := (readCodes 32 0x964864b54a54954854a63963b53853b43743742642542442761561b51851741641541441631431a21921740640540440).map (stepNumber 0xffffffffffffffff nodeState89)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group89_0 : verifiedNodes 0xffffffffffffffff target 6 group89_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 28 [], .cut 18 [1061], .cut 28 [], .cut 24 [], .cut 21 [2049], .cut 21 [2049], .cut 23 [], .cut 23 [], .cut 23 [], .cut 22 [], .cut 31 [], .cut 20 [1060], .cut 12 [2050], .cut 12 [2050], .cut 13 [1059], .cut 13 [1059], .cut 26 [], .cut 27 [1060], .cut 26 [], .cut 27 [1060], .cut 29 [1028], .cut 29 [1028], .cut 12 [2050], .cut 12 [2050], .cut 29 [1028], .cut 29 [1028], .cut 12 [2050], .cut 18 [1061], .cut 22 [], .cut 12 [2050], .cut 20 [1060], .cut 29 [1028]] (by decide +kernel)

def group89_1States : List Position := (readCodes 2 0xb64a64).map (stepNumber 0xffffffffffffffff nodeState89)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group89_1 : verifiedNodes 0xffffffffffffffff target 6 group89_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 29 [1028], .cut 22 []] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound89 : excluded 0xffffffffffffffff target 7 nodeState89 :=
  joinSelected (ps := (group89_0States ++ (group89_1States ++ []))) (codes := (readCodes 183 0x86461a61a823fc082382361a61a864fc086300061a61a00071e71e00061a14500071e14500082382300092792700082382300092792786661a61a00071e71e00061a61a86671e71e00082382386692786686682382300092792700000000545ad3641a71561a715715d3671545a61a716ba7823823715a2b715715823715ba7a2ba2371500071545a00045a45a00045a71500071571586671545aa6e45a45a86645a715a6e71525a00021a70d61a70d70d00070d25a61a25a00082382370dc3370d70d82370d000c33c2370d00070d25a00015625a00025a70d00070d70d86670d25a00025a25a86625a70d00070d70dba7705000715705000ba7ba770d71570d905000905166000166166000166905000905)) (by decide) (by decide) (by decide +kernel) (verified_append group89_0 (verified_append group89_1 (show verifiedNodes 0xffffffffffffffff target 6 [] from True.intro)))

def group88_1States : List Position := (readCodes 32 0xc54f63e63d63c63f53e53d53c53f43e43d43c43f62b62762d61961561f51b51e51a51d51951c51851f41b41e41a41d41).map (stepNumber 0xffffffffffffffff nodeState88)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group88_1 : verifiedNodes 0xffffffffffffffff target 7 group88_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 2 [], .cut 2 [], .cut 29 [1028], .cut 22 [], .cut 12 [2050], .cut 2 [], .cut 29 [1028], .cut 22 [], .cut 58 [], .cut 22 [], .cut 29 [1028], .cut 106 [2051], .cut 23 [], .cut 58 [], .cut 58 [], .cut 29 [1028], .cut 58 [], .cut 51 [1028], .cut 19 [1027], .cut 84 [1027], .cut 58 [], .cut 84 [1027], .cut 58 [], .cut 84 [1027], .cut 58 [], .cut 84 [1027], .cut 58 [], .cut 84 [1027], .cut 29 [1028], .cut 29 [1028], .cut 84 [1027], .cut 12 [2050]] (by decide +kernel)

def group88_2States : List Position := (readCodes 11 0xf65e65d65c65f64e64d64c64f54e54d54).map (stepNumber 0xffffffffffffffff nodeState88)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group88_2 : verifiedNodes 0xffffffffffffffff target 7 group88_2States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 58 [], .cut 58 [], .cut 12 [2050], .cut 12 [2050], .cut 29 [1028], .cut 29 [1028], .cut 51 [1028], .cut 106 [2051], .cut 29 [1028], .cut 29 [1028], .cut 58 []] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound88 : excluded 0xffffffffffffffff target 8 nodeState88 :=
  joinSelected (ps := (group88_0States ++ ([nodeState89] ++ (group88_1States ++ (group88_2States ++ []))))) (codes := (readCodes 172 0x86461a61a000823fc082300082361a61a000864fc086400045661a41600000571e00500000561a00500045671e455000bab823823000005927005000005823005000bab92792300045ad3641a00071561a715000715d3671500045a61a716000ba7823823000715a2b715000715823715000ba7a2ba2300071500500500045a20d00d00045a00500500071520d20500000000021a000000000145000000864864000000823823000000864864000000823823000000866866000000005005000000866866000000005005000000000000000000715715000000000000000000715715000000000156000905000905000166000166000166000166000905000905)) (by decide) (by decide) (by decide +kernel) (verified_append group88_0 (verified_append (show verifiedNodes 0xffffffffffffffff target 7 [nodeState89] from ⟨nodeBound89, True.intro⟩) (verified_append group88_1 (verified_append group88_2 (show verifiedNodes 0xffffffffffffffff target 7 [] from True.intro)))))

def group71_5States : List Position := (readCodes 2 0xc32f51).map (stepNumber 0xffffffffffffffff nodeState71)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group71_5 : verifiedNodes 0xffffffffffffffff target 8 group71_5States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 81 [1061], .cut 3 []] (by decide +kernel)

def nodeState90 : Position := ([0xffffffff, 0xffff0000ffff, 0xff00ff00ff00ff, 0xf0f0f0f0f0f0f0f, 0xfff0fff0fff0fff, 0x33333333ffffffff, 0x5555555555555555], 1152657617789587455, 71777214294589695, 1085102592571150095, 1)

def group90_0States : List Position := (readCodes 32 0xd62962c62f52b52e52d52c52852f42b42742f32b32e32632f41741e41641d41541c41441f40740e40640d40540c40440).map (stepNumber 0xffffffffffffffff nodeState90)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group90_0 : verifiedNodes 0xffffffffffffffff target 7 group90_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 85 [], .cut 79 [], .cut 79 [], .cut 27 [1060], .cut 79 [], .cut 27 [1060], .cut 24 [], .cut 79 [], .cut 58 [], .cut 79 [], .cut 79 [], .cut 27 [1060], .cut 79 [], .cut 27 [1060], .cut 58 [], .cut 79 [], .cut 79 [], .cut 79 [], .cut 22 [], .cut 27 [1060], .cut 22 [], .cut 22 [], .cut 27 [1060], .cut 79 [], .cut 79 [], .cut 27 [1060], .cut 22 [], .cut 79 [], .cut 27 [1060], .cut 79 [], .cut 79 [], .cut 27 [1060]] (by decide +kernel)

def group90_1States : List Position := (readCodes 16 0xf63e63d63c63f53b53e53d53c53853f43b43743f62e62a62).map (stepNumber 0xffffffffffffffff nodeState90)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group90_1 : verifiedNodes 0xffffffffffffffff target 7 group90_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 85 [], .cut 79 [], .cut 27 [1060], .cut 26 [], .cut 79 [], .cut 79 [], .cut 79 [], .cut 22 [], .cut 22 [], .cut 22 [], .cut 79 [], .cut 22 [], .cut 22 [], .cut 21 [], .cut 22 [], .cut 21 []] (by decide +kernel)


end SixInput128114.RootEleven
