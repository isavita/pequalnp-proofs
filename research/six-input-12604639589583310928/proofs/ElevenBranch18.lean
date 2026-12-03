import ElevenBranch17

namespace SixInput128114.RootEleven
open SynthesisBounds TableRestriction

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group59_0 : verifiedNodes 0xffffffffffffffff target 8 group59_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 12 [], .cut 12 [], .cut 14 [], .cut 38 [], .cut 16 [], .cut 62 [], .cut 14 [], .cut 17 [], .cut 16 [], .cut 36 [], .cut 14 [], .cut 3 [], .cut 16 [], .cut 7 [], .cut 14 [], .cut 92 [], .cut 16 [], .cut 3 [], .cut 14 [], .cut 37 [], .cut 37 [], .cut 14 [], .cut 45 [], .cut 14 [], .cut 93 []] (by decide +kernel)

def nodeState60 : Position := ([0xf0f0f0f0, 0xffffffff, 0xffff0000ffff, 0xff00ff00ff00ff, 0xf0f0f0f0f0f0f0f, 0x33333333f3f3f3f3, 0x5555555555555555], 3689348817975768051, 4042322160, 3689348814741910323, 1)

def group60_0States : List Position := (readCodes 32 0xd51951551151c51f41b41741d41541c41841f31e31d31c31f21e21d21c21f60b60e60a60d60960c60860f50b50750350).map (stepNumber 0xffffffffffffffff nodeState60)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group60_0 : verifiedNodes 0xffffffffffffffff target 7 group60_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 45 [], .cut 14 [], .cut 14 [], .cut 14 [], .cut 16 [], .cut 28 [], .cut 14 [], .cut 14 [], .cut 16 [], .cut 28 [], .cut 14 [], .cut 14 [], .cut 28 [], .cut 14 [], .cut 28 [], .cut 14 [], .cut 28 [], .cut 21 [], .cut 28 [], .cut 14 [], .cut 22 [], .cut 22 [], .cut 14 [], .cut 14 [], .cut 14 [], .cut 22 [], .cut 22 [], .cut 28 [], .cut 12 [], .cut 14 [], .cut 22 [], .cut 22 []] (by decide +kernel)

def group60_1States : List Position := (readCodes 32 0xf53e53d53c53f43e43d43c43f62e62d62c62f52e52d52c52f42e42d42c42f32e32d32c32f61e61d61c61f51751e51a51).map (stepNumber 0xffffffffffffffff nodeState60)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group60_1 : verifiedNodes 0xffffffffffffffff target 7 group60_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 22 [], .cut 22 [], .cut 14 [], .cut 14 [], .cut 28 [], .cut 14 [], .cut 28 [], .cut 14 [], .cut 65 [], .cut 21 [], .cut 21 [], .cut 65 [], .cut 22 [], .cut 14 [], .cut 14 [], .cut 22 [], .cut 14 [], .cut 22 [], .cut 22 [], .cut 14 [], .cut 80 [], .cut 94 [], .cut 80 [], .cut 94 [], .cut 22 [], .cut 21 [], .cut 21 [], .cut 22 [], .cut 21 [], .cut 22 [], .cut 22 [], .cut 21 []] (by decide +kernel)

def group60_2States : List Position := (readCodes 16 0xf65e65d65c65f64e64d64c64f54e54d54c54f63e63d63c63).map (stepNumber 0xffffffffffffffff nodeState60)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group60_2 : verifiedNodes 0xffffffffffffffff target 7 group60_2States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 65 [], .cut 21 [], .cut 65 [], .cut 21 [], .cut 22 [], .cut 22 [], .cut 22 [], .cut 22 [], .cut 22 [], .cut 14 [], .cut 22 [], .cut 14 [], .cut 14 [], .cut 22 [], .cut 14 [], .cut 22 []] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound60 : excluded 0xffffffffffffffff target 8 nodeState60 :=
  joinSelected (ps := (group60_0States ++ (group60_1States ++ (group60_2States ++ [])))) (codes := (readCodes 256 0x86414514500082369c61c00082314514500086469c69a00086661a61a000bab145145000bab61a61a000866145145000bab823823000866927866000866823823000bab92792300045a14514500071534d34500071514514500045a34d14d0004dc82345c000715a2b7150007158237150004dca2b4da00071586671500045abab45a00045a86645a000715bab71500015614514500070d61a70d00070d14514500015661a1550002dc82325c00070dc3370d00070d82370d0002dcc332da00070d86670d00025ac7625a00025a86625a00070dc7670d00070dba7705000156715705000156ba715600070d71570d0000e41451450000a39260a30000a31451450000e4926e1a0000a30000230000008230230000000000000000a38230a30000000000660000a30000a30000008668660002ab7157150000a3ba70a30000a37157150002abba7c5a0004b370d70d0000a3a7a0a30000a370d70d0004b3a7aa5a00000014514500000061a61a00000014514500000061a61a000000000000)) (by decide) (by decide) (by decide +kernel) (verified_append group60_0 (verified_append group60_1 (verified_append group60_2 (show verifiedNodes 0xffffffffffffffff target 7 [] from True.intro))))

def group59_1States : List Position := (readCodes 5 0x350e50a50d50950).map (stepNumber 0xffffffffffffffff nodeState59)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group59_1 : verifiedNodes 0xffffffffffffffff target 8 group59_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 47 [], .cut 14 [], .cut 90 [], .cut 14 [], .cut 95 []] (by decide +kernel)

def nodeState61 : Position := ([0xf0f0f0f0, 0xffffffff, 0xffff0000ffff, 0xff00ff00ff00ff, 0xf0f0f0f0f0f0f0f, 0x3333333303030303, 0x5555555555555555], 3689348813933445891, 4042322160, 3689348814741910323, 3)

def group61_0States : List Position := (readCodes 32 0xd51951551151c51f41b41741d41541c41841f31e31d31c31f21e21d21c21f60b60e60a60d60960c60860d50950550150).map (stepNumber 0xffffffffffffffff nodeState61)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group61_0 : verifiedNodes 0xffffffffffffffff target 7 group61_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 90 [], .cut 14 [], .cut 14 [], .cut 14 [], .cut 16 [], .cut 28 [], .cut 43 [], .cut 14 [], .cut 43 [], .cut 28 [], .cut 14 [], .cut 14 [], .cut 28 [], .cut 14 [], .cut 28 [], .cut 14 [], .cut 28 [], .cut 14 [], .cut 28 [], .cut 14 [], .cut 33 [], .cut 33 [], .cut 14 [], .cut 14 [], .cut 14 [], .cut 33 [], .cut 33 [], .cut 33 [], .cut 12 [], .cut 14 [], .cut 14 [], .cut 14 []] (by decide +kernel)

def group61_1States : List Position := (readCodes 32 0xf53e53d53c53f43e43d43c43f62e62d62c62f52e52d52c52f42e42d42c42f32e32d32c32f61e61d61c61f51751e51a51).map (stepNumber 0xffffffffffffffff nodeState61)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group61_1 : verifiedNodes 0xffffffffffffffff target 7 group61_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 14 [], .cut 28 [], .cut 14 [], .cut 33 [], .cut 28 [], .cut 14 [], .cut 28 [], .cut 14 [], .cut 96 [], .cut 32 [], .cut 80 [], .cut 32 [], .cut 33 [], .cut 14 [], .cut 14 [], .cut 33 [], .cut 33 [], .cut 14 [], .cut 14 [], .cut 33 [], .cut 80 [], .cut 32 [], .cut 80 [], .cut 32 [], .cut 33 [], .cut 14 [], .cut 14 [], .cut 33 [], .cut 33 [], .cut 14 [], .cut 14 [], .cut 33 []] (by decide +kernel)

def group61_2States : List Position := (readCodes 16 0xf65e65d65c65f64e64d64c64f54e54d54c54f63e63d63c63).map (stepNumber 0xffffffffffffffff nodeState61)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group61_2 : verifiedNodes 0xffffffffffffffff target 7 group61_2States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 96 [], .cut 66 [2083], .cut 96 [], .cut 66 [2083], .cut 33 [], .cut 33 [], .cut 33 [], .cut 33 [], .cut 33 [], .cut 14 [], .cut 33 [], .cut 14 [], .cut 33 [], .cut 14 [], .cut 33 [], .cut 14 []] (by decide +kernel)


end SixInput128114.RootEleven
