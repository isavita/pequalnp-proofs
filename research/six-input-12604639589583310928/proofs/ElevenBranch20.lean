import ElevenBranch19

namespace SixInput128114.RootEleven
open SynthesisBounds TableRestriction

def group63_0States : List Position := (readCodes 32 0xe52d52c52f42e42d42c42f32e32d32c32f51e51d51c51f41b41e41d41c41841f31e31d31c31f21e21d21c21f40b40740).map (stepNumber 0xffffffffffffffff nodeState63)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group63_0 : verifiedNodes 0xffffffffffffffff target 7 group63_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 78 [3109], .cut 12 [], .cut 14 [], .cut 85 [], .cut 21 [], .cut 21 [], .cut 85 [], .cut 22 [], .cut 12 [], .cut 12 [], .cut 22 [], .cut 12 [], .cut 12 [], .cut 22 [], .cut 22 [], .cut 12 [], .cut 12 [], .cut 2 [], .cut 25 [2117, 1094], .cut 2 [], .cut 81 [2117, 1094], .cut 22 [], .cut 21 [], .cut 21 [], .cut 22 [], .cut 21 [], .cut 22 [], .cut 22 [], .cut 21 [], .cut 85 [], .cut 21 [], .cut 85 []] (by decide +kernel)

def group63_1States : List Position := (readCodes 13 0xf54e54d54c54f53e53d53c53f43e43d43c43f52).map (stepNumber 0xffffffffffffffff nodeState63)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group63_1 : verifiedNodes 0xffffffffffffffff target 7 group63_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 21 [], .cut 22 [], .cut 22 [], .cut 22 [], .cut 22 [], .cut 22 [], .cut 12 [], .cut 22 [], .cut 12 [], .cut 12 [], .cut 22 [], .cut 12 [], .cut 22 []] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound63 : excluded 0xffffffffffffffff target 8 nodeState63 :=
  joinSelected (ps := (group63_0States ++ (group63_1States ++ []))) (codes := (readCodes 164 0x64145145000023bb0023000023145145000064bb006300006661a61a000bab145145000bab61a61a000066145145000bab023023000066927066000066023023000bab92792300045a14514500071534d34500071514514500045a34d14d000ba702302300071522b715000715023715000ba722b22300071506671500045abab45a00045a06645a000715bab71500015614514500070d61a70d00070d14514500015661a15500000002302300070d43370d00070d02370d00000043342300070d06670d00025a47625a00025a06625a00070d47670d00070dba7705000156715705000156ba715600070d71570d000000000b8d)) (by decide) (by decide) (by decide +kernel) (verified_append group63_0 (verified_append group63_1 (show verifiedNodes 0xffffffffffffffff target 7 [] from True.intro)))

def nodeState64 : Position := ([0xf0f0f0f0, 0xffffffff, 0xffff0000ffff, 0xff00ff00ff00ff, 0xf0f0f0f0f0f0f0f, 0x33333333ffffffff, 0x5555555555555555], 3689348818177884159, 4294967295, 3689348814741910323, 1)

def group64_0States : List Position := (readCodes 32 0xe62d62c62f52b52e52d52c52852f42e42d42c42f32e32d32c32f61b61e61a61d61961c61861f51b51751f50b50750350).map (stepNumber 0xffffffffffffffff nodeState64)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group64_0 : verifiedNodes 0xffffffffffffffff target 7 group64_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 78 [3109], .cut 14 [], .cut 14 [], .cut 14 [], .cut 14 [], .cut 14 [], .cut 24 [], .cut 4 [], .cut 28 [], .cut 14 [], .cut 24 [], .cut 4 [], .cut 28 [], .cut 14 [], .cut 24 [], .cut 65 [], .cut 21 [], .cut 21 [], .cut 65 [], .cut 22 [], .cut 14 [], .cut 14 [], .cut 22 [], .cut 14 [], .cut 14 [], .cut 22 [], .cut 22 [], .cut 14 [], .cut 14 [], .cut 80 [], .cut 94 [], .cut 80 []] (by decide +kernel)

def group64_1States : List Position := (readCodes 25 0xf65e65d65c65f64e64d64c64f54e54d54c54f63e63d63c63f53e53d53c53f43e43d43c43f62).map (stepNumber 0xffffffffffffffff nodeState64)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group64_1 : verifiedNodes 0xffffffffffffffff target 7 group64_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 94 [], .cut 22 [], .cut 21 [], .cut 21 [], .cut 22 [], .cut 21 [], .cut 22 [], .cut 22 [], .cut 21 [], .cut 65 [], .cut 21 [], .cut 65 [], .cut 21 [], .cut 22 [], .cut 22 [], .cut 22 [], .cut 22 [], .cut 22 [], .cut 14 [], .cut 22 [], .cut 14 [], .cut 14 [], .cut 22 [], .cut 14 [], .cut 22 []] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound64 : excluded 0xffffffffffffffff target 8 nodeState64 :=
  joinSelected (ps := (group64_0States ++ (group64_1States ++ []))) (codes := (readCodes 184 0x864145145000823bb0823000823145145000864bb086300086661a61a000bab145145000bab61a61a000866145145000bab823823000866927866000866823823000bab92792300045a14514500071534d34500071514514500045a34d14d000ba7823823000715a2b715000715823715000ba7a2ba2300071586671500045abab45a00045a86645a000715bab71500015614514500070d61a70d00070d14514500015661a15500000082382300070dc3370d00070d82370d000000c33c2300070d86670d00025ac7625a00025a86625a00070dc7670d00070dba7705000156715705000156ba715600070d71570d000000145145000000926926000000145145000000926e1a000000000023000000000000)) (by decide) (by decide) (by decide +kernel) (verified_append group64_0 (verified_append group64_1 (show verifiedNodes 0xffffffffffffffff target 7 [] from True.intro)))

def group59_4States : List Position := (readCodes 4 0xe51a51d51951).map (stepNumber 0xffffffffffffffff nodeState59)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group59_4 : verifiedNodes 0xffffffffffffffff target 8 group59_4States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 12 [], .cut 14 [], .cut 12 [], .cut 14 []] (by decide +kernel)

def nodeState65 : Position := ([0xf0f0f0f0, 0xffffffff, 0xffff0000ffff, 0xff00ff00ff00ff, 0xf0f0f0f0f0f0f0f, 0x3333333300000000, 0x5555555555555555], 3689348813882916864, 4294967295, 3689348814741910323, 3)

def group65_0States : List Position := (readCodes 32 0xf43e43d43c43f62e62d62c62f52e52d52c52f42e42d42c42f32e32d32c32f61e61d61c61d51951551151d50950550150).map (stepNumber 0xffffffffffffffff nodeState65)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group65_0 : verifiedNodes 0xffffffffffffffff target 7 group65_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 12 [], .cut 14 [], .cut 14 [], .cut 14 [], .cut 12 [], .cut 14 [], .cut 14 [], .cut 24 [], .cut 28 [], .cut 24 [], .cut 28 [], .cut 24 [], .cut 65 [], .cut 32 [], .cut 80 [], .cut 65 [], .cut 33 [], .cut 14 [], .cut 14 [], .cut 33 [], .cut 33 [], .cut 14 [], .cut 14 [], .cut 33 [], .cut 80 [], .cut 32 [], .cut 80 [], .cut 32 [], .cut 33 [], .cut 14 [], .cut 14 [], .cut 33 []] (by decide +kernel)

def group65_1States : List Position := (readCodes 20 0xf65e65d65c65f64e64d64c64f54e54d54c54f63e63d63c63f53e53d53c53).map (stepNumber 0xffffffffffffffff nodeState65)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group65_1 : verifiedNodes 0xffffffffffffffff target 7 group65_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 33 [], .cut 14 [], .cut 14 [], .cut 33 [], .cut 65 [], .cut 66 [2083], .cut 65 [], .cut 66 [2083], .cut 33 [], .cut 33 [], .cut 33 [], .cut 33 [], .cut 33 [], .cut 14 [], .cut 33 [], .cut 14 [], .cut 33 [], .cut 14 [], .cut 33 [], .cut 14 []] (by decide +kernel)


end SixInput128114.RootEleven
