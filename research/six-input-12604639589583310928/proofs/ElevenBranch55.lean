import ElevenBranch54

namespace SixInput128114.RootEleven
open SynthesisBounds TableRestriction

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group161_2 : verifiedNodes 0xffffffffffffffff target 7 group161_2States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 53 [], .cut 28 [], .cut 53 [], .cut 28 [], .cut 4 [], .cut 28 [], .cut 4 [], .cut 28 [], .cut 4 [], .cut 56 [], .cut 28 [], .cut 56 [], .cut 56 [], .cut 19 [], .cut 19 [], .cut 19 [], .cut 19 [], .cut 19 [], .cut 19 [], .cut 19 [], .cut 19 [], .cut 19 [], .cut 19 [], .cut 19 [], .cut 19 [], .cut 19 [], .cut 19 [], .cut 19 [], .cut 19 [], .cut 19 [], .cut 19 [], .cut 19 []] (by decide +kernel)

def group161_3States : List Position := (readCodes 29 0xf65e65d65c65f64e64d64c64f54e54d54c54f63e63d63c63f53e53d53c53f43e43d43c43f62e62a62d62962).map (stepNumber 0xffffffffffffffff nodeState161)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group161_3 : verifiedNodes 0xffffffffffffffff target 7 group161_3States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 19 [], .cut 19 [], .cut 19 [], .cut 19 [], .cut 19 [], .cut 53 [], .cut 53 [], .cut 53 [], .cut 53 [], .cut 56 [], .cut 56 [], .cut 56 [], .cut 56 [], .cut 19 [], .cut 19 [], .cut 19 [], .cut 19 [], .cut 56 [], .cut 56 [], .cut 56 [], .cut 56 [], .cut 19 [], .cut 19 [], .cut 19 [], .cut 19 [], .cut 19 [], .cut 19 [], .cut 19 [], .cut 19 []] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound161 : excluded 0xffffffffffffffff target 8 nodeState161 :=
  joinSelected (ps := (group161_0States ++ ([nodeState162] ++ (group161_1States ++ (group161_2States ++ (group161_3States ++ [])))))) (codes := (readCodes 324 0x86461a61a00082369c61c00082361a61a00086469c69a00045661a41600000571e00500000561a00500045671e45500008782300700000592700500000582300500008792708500045a92641a00071561a71500071592671500045a61a716000797823795000715a2b715000715823715000797a2b71700071500500500045a20d00d00045a00500500071520d20500015692615600000061a61a00000092615500015661a1550001d8823158000156c331560001568231560001d8c331d600015600500500025a41541500025a00500500015641541500025aba705a000156715715000156ba715600025a71571500000061a61a00090592690500090561a905000000926926000b8f000b8d000905823905000905000905000b8f8239070009050050050000a38660a30000a3005005000905866805000b0d715b05000905ba7905000905715905000b0dba790d000000156d05000905a7a905000905156905000000a7aa7a00000061a61a00000092692600000061a145000000926145000000000000000000823823000000000000000000823823000000415415000000005005000000415415000000005005000000715715000000ba7ba7000000715715000000ba7ba7000000156156000000a7aa7a00000015670d000000a7a70d000000000d15)) (by decide) (by decide) (by decide +kernel) (verified_append group161_0 (verified_append (show verifiedNodes 0xffffffffffffffff target 7 [nodeState162] from ⟨nodeBound162, True.intro⟩) (verified_append group161_1 (verified_append group161_2 (verified_append group161_3 (show verifiedNodes 0xffffffffffffffff target 7 [] from True.intro))))))

def group160_1States : List Position := (readCodes 16 0xc41841f31b31e31a31d31931c31831f21b21721f10710e10).map (stepNumber 0xffffffffffffffff nodeState160)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group160_1 : verifiedNodes 0xffffffffffffffff target 8 group160_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 19 [], .cut 61 [], .cut 2 [], .cut 52 [], .cut 52 [], .cut 19 [], .cut 3 [], .cut 53 [], .cut 7 [], .cut 19 [], .cut 111 [], .cut 53 [], .cut 3 [], .cut 19 [], .cut 12 [], .cut 2 []] (by decide +kernel)

def nodeState163 : Position := ([0xffffffff, 0xffff0000ffff, 0xff00ff00ff00ff, 0xf0f0f0f0f0f0f0f, 0xf0f5f5f0f0f5f5f, 0x3333333333333333, 0x5555555555555555], 1085190897098776415, 93823560602965, 1085102592571150095, 1)

def group163_0States : List Position := (readCodes 32 0x561c61f51e51d51c51f41741e41641d41541c41441f31e31631d31c31431f21e21d21c21f40740e40640d40540c40440).map (stepNumber 0xffffffffffffffff nodeState163)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group163_0 : verifiedNodes 0xffffffffffffffff target 7 group163_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 4 [], .cut 19 [], .cut 18 [], .cut 19 [], .cut 19 [], .cut 19 [], .cut 14 [], .cut 19 [], .cut 19 [], .cut 19 [], .cut 19 [], .cut 19 [], .cut 19 [], .cut 19 [], .cut 19 [], .cut 19 [], .cut 19 [], .cut 19 [], .cut 19 [], .cut 19 [], .cut 19 [], .cut 19 [], .cut 29 [], .cut 19 [], .cut 20 [], .cut 19 [], .cut 19 [], .cut 19 [], .cut 19 [], .cut 19 [], .cut 19 [], .cut 19 []] (by decide +kernel)

def group163_1States : List Position := (readCodes 32 0xe53d53c53f43b43743f62e62d62c62f52e52d52c52f42742e42642d42542c42442f32e32d32c32f61761e61a61d61961).map (stepNumber 0xffffffffffffffff nodeState163)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group163_1 : verifiedNodes 0xffffffffffffffff target 7 group163_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 19 [], .cut 19 [], .cut 19 [], .cut 19 [], .cut 19 [], .cut 19 [], .cut 13 [], .cut 53 [], .cut 53 [], .cut 13 [], .cut 26 [], .cut 19 [], .cut 27 [], .cut 19 [], .cut 26 [], .cut 19 [], .cut 27 [], .cut 19 [], .cut 56 [], .cut 56 [], .cut 56 [], .cut 56 [], .cut 19 [], .cut 19 [], .cut 19 [], .cut 19 [], .cut 2 [], .cut 19 [], .cut 19 [], .cut 13 [], .cut 56 [], .cut 13 []] (by decide +kernel)

def group163_2States : List Position := (readCodes 27 0xf65e65d65c65f64b64e64a64d64964c64864f54b54e54a54d54954c54854f63b63e63d63c63863f53).map (stepNumber 0xffffffffffffffff nodeState163)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group163_2 : verifiedNodes 0xffffffffffffffff target 7 group163_2States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 56 [], .cut 19 [], .cut 19 [], .cut 19 [], .cut 19 [], .cut 19 [], .cut 19 [], .cut 43 [], .cut 19 [], .cut 22 [], .cut 19 [], .cut 22 [], .cut 19 [], .cut 43 [], .cut 19 [], .cut 19 [], .cut 19 [], .cut 29 [], .cut 19 [], .cut 29 [], .cut 19 [], .cut 19 [], .cut 19 [], .cut 19 [], .cut 19 [], .cut 19 [], .cut 19 []] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound163 : excluded 0xffffffffffffffff target 8 nodeState163 :=
  joinSelected (ps := (group163_0States ++ (group163_1States ++ (group163_2States ++ [])))) (codes := (readCodes 244 0x86461a61a00082369c61c00082361a61a00086469c69a00000061a14500000071e14500000061a61a00000071e71e000000823823000000d37d37000000823823000000d37d3700000061a61a00000571e00500000561a00500000071e04500008782300700000592700500000582300500008792708500000000041500045ad3641a00071561a715000715d3671500045a61a716000797823795000715a2b715000715823715000797a2b71700071500071500045a00045a00045a00045a00071500071500071500500500045a20d00d00045a00500500071520d20500015600015600000061a21a00000000015500015661a1550001d8823158000156c331560001568231560001d8c331d600015600070d00025a00070d00025a00025a00015600015600015600500500025a00025a00025a00500500015600040500025aba705a000156715715000156ba715600025a715715000d15000d15000905000905000905000905000d15000d15)) (by decide) (by decide) (by decide +kernel) (verified_append group163_0 (verified_append group163_1 (verified_append group163_2 (show verifiedNodes 0xffffffffffffffff target 7 [] from True.intro))))


end SixInput128114.RootEleven
