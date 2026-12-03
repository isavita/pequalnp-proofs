import ElevenBranch51

namespace SixInput128114.RootEleven
open SynthesisBounds TableRestriction

def group0_5States : List Position := (readCodes 6 0xd31c31f21e21d21c21).map (stepNumber 0xffffffffffffffff nodeState0)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group0_5 : verifiedNodes 0xffffffffffffffff target 9 group0_5States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 10 [], .cut 35 [], .cut 5 [], .cut 97 [], .cut 108 [], .cut 42 []] (by decide +kernel)

def nodeState156 : Position := ([0xffffffff, 0xf0f00000f0f0, 0xffff0000ffff, 0xff00ff00ff00ff, 0xf0f0f0f0f0f0f0f, 0x3333333333333333, 0x5555555555555555], 264913582878960, 281470681808895, 1085102592571150095, 2)

def group156_0States : List Position := (readCodes 4 0xd10510c10410).map (stepNumber 0xffffffffffffffff nodeState156)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group156_0 : verifiedNodes 0xffffffffffffffff target 8 group156_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 38 [], .cut 2 [], .cut 55 [], .cut 13 []] (by decide +kernel)

def nodeState157 : Position := ([0xffff0f0f, 0xffffffff, 0xffff0000ffff, 0xff00ff00ff00ff, 0xf0f0f0f0f0f0f0f, 0x3333333333333333, 0x5555555555555555], 4294905615, 4294967295, 264913582878960, 2)

def group157_0States : List Position := (readCodes 32 0x950550150c50850f40b40e40a40d40940c40840f30b30e30a30d30930c30830f20b20e20a20d20920c20820f10b10710).map (stepNumber 0xffffffffffffffff nodeState157)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group157_0 : verifiedNodes 0xffffffffffffffff target 7 group157_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 13 [], .cut 16 [], .cut 13 [], .cut 20 [], .cut 13 [], .cut 19 [], .cut 13 [], .cut 19 [], .cut 13 [], .cut 13 [], .cut 13 [], .cut 26 [], .cut 13 [], .cut 27 [], .cut 13 [], .cut 27 [], .cut 13 [], .cut 26 [], .cut 13 [], .cut 20 [], .cut 13 [], .cut 13 [], .cut 13 [], .cut 19 [], .cut 13 [], .cut 20 [], .cut 13 [], .cut 43 [], .cut 13 [], .cut 47 [], .cut 13 [], .cut 22 []] (by decide +kernel)

def group157_1States : List Position := (readCodes 32 0xc51f41e41a41d41941c41f31e31d31c31f21b21e21d21c21821f60b60e60a60d60960c60860f50b50750350e50a50d50).map (stepNumber 0xffffffffffffffff nodeState157)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group157_1 : verifiedNodes 0xffffffffffffffff target 7 group157_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 13 [], .cut 22 [], .cut 13 [], .cut 45 [], .cut 13 [], .cut 43 [], .cut 13 [], .cut 13 [], .cut 13 [], .cut 29 [], .cut 13 [], .cut 29 [], .cut 13 [], .cut 89 [], .cut 13 [], .cut 13 [], .cut 13 [], .cut 13 [], .cut 13 [], .cut 13 [], .cut 13 [], .cut 28 [], .cut 14 [], .cut 28 [], .cut 14 [], .cut 13 [], .cut 13 [], .cut 13 [], .cut 13 [], .cut 13 [], .cut 13 [], .cut 28 []] (by decide +kernel)

def group157_2States : List Position := (readCodes 32 0xc43f62e62a62d62962c62f52e52d52c52f42b42e42d42c42842f32e32a32d32932c32f61e61d61c61f51751e51d51551).map (stepNumber 0xffffffffffffffff nodeState157)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group157_2 : verifiedNodes 0xffffffffffffffff target 7 group157_2States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 4 [], .cut 14 [], .cut 28 [], .cut 32 [], .cut 14 [], .cut 28 [], .cut 14 [], .cut 28 [], .cut 14 [], .cut 13 [], .cut 13 [], .cut 13 [], .cut 15 [], .cut 13 [], .cut 13 [], .cut 13 [], .cut 13 [], .cut 13 [], .cut 13 [], .cut 13 [], .cut 13 [], .cut 13 [], .cut 13 [], .cut 13 [], .cut 13 [], .cut 13 [], .cut 13 [], .cut 13 [], .cut 2 [], .cut 13 [], .cut 13 [], .cut 13 []] (by decide +kernel)

def group157_3States : List Position := (readCodes 23 0xf65e65d65c65f64e64d64c64f54e54d54c54f63e63d63c63f53e53d53c53f43e43d43).map (stepNumber 0xffffffffffffffff nodeState157)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group157_3 : verifiedNodes 0xffffffffffffffff target 7 group157_3States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 13 [], .cut 13 [], .cut 13 [], .cut 32 [], .cut 14 [], .cut 14 [], .cut 32 [], .cut 15 [], .cut 15 [], .cut 15 [], .cut 15 [], .cut 13 [], .cut 13 [], .cut 13 [], .cut 13 [], .cut 13 [], .cut 13 [], .cut 13 [], .cut 13 [], .cut 32 [], .cut 14 [], .cut 32 [], .cut 14 []] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound157 : excluded 0xffffffffffffffff target 8 nodeState157 :=
  joinSelected (ps := (group157_0States ++ (group157_1States ++ (group157_2States ++ (group157_3States ++ []))))) (codes := (readCodes 324 0x8641451450008231c71c50008231451450008641c714700045661a41600041514514500041561a41500045614514500049782341700041592741500041582341500049792749500045a14514500071534d34500071514514500045a34d14d000797823795000715a2b715000715823715000797a2b71700071541541500045abab45a00045a415415000715bab61500025a14514500000061a21a00000014514500025a61a25a0002dc82325c00025ac3325a00025a82325a0002dcc332da00000086601500025a41501500025a86625a00000041541500025aba705a000000715715000000ba7ba700025a715715000166145145000905926905000905145145000166926166000b8f000b8d000905823905000905000905000b8f823907000905415905000000866866000000415805000905866805000b0d715b05000905ba7905000905715905000b0dba790d00000025ad05000905a7a90500090525a905000000a7aa7a00000061a61a00000014514500000061a61a000000145145000000000000000000823823000000000000000000823823000000415005000000866005000000415415000000866866000000715715000000ba7ba7000000715715000000ba7ba700000025a25a000000a7aa7a00000025a70d000000a7a70d000000000d15)) (by decide) (by decide) (by decide +kernel) (verified_append group157_0 (verified_append group157_1 (verified_append group157_2 (verified_append group157_3 (show verifiedNodes 0xffffffffffffffff target 7 [] from True.intro)))))

def group156_1States : List Position := (readCodes 31 0xe61a61d61961c61861f51b51e51a51d51951c51851d41941541f31b31e31a31d31931c31831f21b21721f10710e10).map (stepNumber 0xffffffffffffffff nodeState156)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group156_1 : verifiedNodes 0xffffffffffffffff target 8 group156_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 13 [], .cut 37 [], .cut 2 [], .cut 12 [], .cut 12 [], .cut 13 [], .cut 3 [], .cut 15 [], .cut 7 [], .cut 13 [], .cut 92 [], .cut 15 [], .cut 3 [], .cut 13 [], .cut 17 [], .cut 17 [], .cut 13 [], .cut 45 [], .cut 32 [], .cut 47 [], .cut 13 [], .cut 90 [], .cut 32 [], .cut 45 [], .cut 13 [], .cut 38 [], .cut 2 [], .cut 51 [], .cut 13 [], .cut 38 [], .cut 2 []] (by decide +kernel)

def nodeState158 : Position := ([0xffffffff, 0xffff0000ffff, 0xff00ff00ff00ff, 0xf0f0f0f0f0f0f0f, 0x3333333333333333, 0x5555050555550505, 0x5555555555555555], 6148826386708890885, 264913582878960, 6148914691236517205, 3)

def group158_0States : List Position := (readCodes 32 0x461f51751e51a51651251d51951551c51451f41e41d41c41f31e31d31c31f21e21d21c21f50750e50650d50550c50450).map (stepNumber 0xffffffffffffffff nodeState158)


end SixInput128114.RootEleven
