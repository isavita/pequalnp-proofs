import ElevenBranch18

namespace SixInput128114.RootEleven
open SynthesisBounds TableRestriction

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound61 : excluded 0xffffffffffffffff target 8 nodeState61 :=
  joinSelected (ps := (group61_0States ++ (group61_1States ++ (group61_2States ++ [])))) (codes := (readCodes 256 0x86461a61a00082314514500082361a61a00086414514500086661a61a000bab145145000bab61a61a000866145145000bab823823000866927866000866823823000bab92792300045a14514500071534d34500071514514500045a34d14d00071582371500045aa2b45a00045a82345a000715a2b71500071586671500045abab45a00045a86645a000715bab71500015614514500070d61a70d00070d14514500015661a15500070d82370d00025ac3325a00025a82325a00070dc3370d00070d86670d00025ac7625a00025a86625a00070dc7670d00070dba7705000156715705000156ba715600070d71570d0000e41451450000a39260a30000a31451450000e4926e1a0000a30000230000008230230000000000000000a38230a30000000000660000a30000a30000008668660002ab7157150000a3ba70a30000a37157150002abba7c5a0004b370d70d0000a3a7a0a30000a370d70d0004b3a7aa5a00000014514500000061a61a00000014514500000061a61a000000000000)) (by decide) (by decide) (by decide +kernel) (verified_append group61_0 (verified_append group61_1 (verified_append group61_2 (show verifiedNodes 0xffffffffffffffff target 7 [] from True.intro))))

def group59_2States : List Position := (readCodes 8 0xe60a60d60960c60860f50b50).map (stepNumber 0xffffffffffffffff nodeState59)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group59_2 : verifiedNodes 0xffffffffffffffff target 8 group59_2States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 45 [], .cut 14 [], .cut 89 [], .cut 16 [], .cut 51 [], .cut 14 [], .cut 88 [], .cut 16 []] (by decide +kernel)

def nodeState62 : Position := ([0xffffffff, 0xffff0000ffff, 0xff00ff00ff00ff, 0xf0f0f0f0f0f0f0f, 0x3333333333333333, 0x5555555505050505, 0x5555555555555555], 6148914689889076485, 4042322160, 6148914691236517205, 3)

def group62_0States : List Position := (readCodes 32 0xf60e60660d60c60460f50750e50650d50550c50450f40740e40d40540c40f30e30d30c30f20e20d20c20f10e10d10c10).map (stepNumber 0xffffffffffffffff nodeState62)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group62_0 : verifiedNodes 0xffffffffffffffff target 7 group62_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 14 [], .cut 14 [], .cut 14 [], .cut 14 [], .cut 14 [], .cut 14 [], .cut 14 [], .cut 14 [], .cut 14 [], .cut 14 [], .cut 14 [], .cut 14 [], .cut 14 [], .cut 14 [], .cut 31 [], .cut 31 [], .cut 14 [], .cut 14 [], .cut 20 [], .cut 31 [], .cut 29 [], .cut 14 [], .cut 14 [], .cut 14 [], .cut 14 [], .cut 31 [], .cut 14 [], .cut 31 [], .cut 14 [], .cut 14 [], .cut 14 [], .cut 31 []] (by decide +kernel)

def group62_1States : List Position := (readCodes 32 0xf32e32d32c32f61e61d61c61f51751e51a51651251d51951551151c51451f41e41d41c41f31e31d31c31f21e21d21c21).map (stepNumber 0xffffffffffffffff nodeState62)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group62_1 : verifiedNodes 0xffffffffffffffff target 7 group62_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 2 [], .cut 54 [], .cut 54 [], .cut 97 [2117, 3104], .cut 14 [], .cut 14 [], .cut 14 [], .cut 14 [], .cut 14 [], .cut 31 [], .cut 31 [], .cut 14 [], .cut 14 [], .cut 31 [], .cut 59 [], .cut 19 [], .cut 14 [], .cut 14 [], .cut 50 [], .cut 2 [], .cut 14 [], .cut 14 [], .cut 19 [], .cut 31 [], .cut 31 [], .cut 51 [2084], .cut 2 [], .cut 31 [], .cut 14 [], .cut 14 [], .cut 14 [], .cut 14 []] (by decide +kernel)

def group62_2States : List Position := (readCodes 32 0xe63d63563c63f53753e53653d53553c53453f43e43d43c43f62e62d62c62f52752e52652d52552c52452f42e42d42c42).map (stepNumber 0xffffffffffffffff nodeState62)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group62_2 : verifiedNodes 0xffffffffffffffff target 7 group62_2States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 14 [], .cut 31 [], .cut 31 [], .cut 14 [], .cut 26 [], .cut 31 [], .cut 27 [], .cut 14 [], .cut 26 [], .cut 14 [], .cut 34 [], .cut 31 [], .cut 31 [], .cut 54 [], .cut 54 [], .cut 31 [], .cut 14 [], .cut 31 [], .cut 31 [], .cut 14 [], .cut 20 [], .cut 31 [], .cut 14 [], .cut 14 [], .cut 29 [], .cut 14 [], .cut 18 [], .cut 31 [], .cut 31 [], .cut 14 [], .cut 14 [], .cut 14 []] (by decide +kernel)

def group62_3States : List Position := (readCodes 17 0xf65b65765f64e64d64c64f54754e54654d54554c54454f63763).map (stepNumber 0xffffffffffffffff nodeState62)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group62_3 : verifiedNodes 0xffffffffffffffff target 7 group62_3States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 14 [], .cut 31 [], .cut 43 [], .cut 31 [], .cut 22 [], .cut 31 [], .cut 43 [], .cut 31 [], .cut 22 [], .cut 31 [], .cut 31 [], .cut 31 [], .cut 31 [], .cut 31 [], .cut 14 [], .cut 16 [], .cut 31 []] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound62 : excluded 0xffffffffffffffff target 8 nodeState62 :=
  joinSelected (ps := (group62_0States ++ (group62_1States ++ (group62_2States ++ (group62_3States ++ []))))) (codes := (readCodes 324 0x61a0008641451450008231c71c50008231451450008641c7147000864000864000823000823000823000823000864000864000456000456000bab145145000bab000045000456145045000456000005000bab000005000bab000bab0004560004560004d88234580004569274560004568234560004d89274d600045a14514500071534d34500071514514500045a34d14d000715000715000ba7000ba7000ba7000ba7000715000715000797823795000715a2b715000715823715000797a2b71700071545671500045abab45a00045a456456000715bab71500015614514500070d71e70d00070d14514500015671e15500070d00070d00000000000000000000000000070d00070d00078f82378d00070dc3370d00070d82370d00078fc3370f00070d86670d00025a45605600025a86625a00070d45670d00070dba7705000156715705000156ba715600070d71570d0000e41451450000a30000a30000a31451450000e40000e40000e40000e40000a30000a30000a30009050000e40009050000a30000230001668230230001660001660000a38230a30001664564560000a38660a30000a3456456000166866c560002ab7157150000a3ba70a30000a37157150002abba7c5a0004b370d70d0000a3a7a0a30000a370d70d0004b3a7aa5a)) (by decide) (by decide) (by decide +kernel) (verified_append group62_0 (verified_append group62_1 (verified_append group62_2 (verified_append group62_3 (show verifiedNodes 0xffffffffffffffff target 7 [] from True.intro)))))

def group59_3States : List Position := (readCodes 5 0xc51f41b41741f60).map (stepNumber 0xffffffffffffffff nodeState59)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group59_3 : verifiedNodes 0xffffffffffffffff target 8 group59_3States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 14 [], .cut 55 [], .cut 12 [], .cut 14 [], .cut 14 []] (by decide +kernel)

def nodeState63 : Position := ([0xf0f0f0f0, 0xffff0000ffff, 0xff00ff00ff00ff, 0xf0f0f0f0f0f0f0f, 0x33333333ffffffff, 0x5555555555555555], 3689348818177884159, 4294967295, 3689348814741910323, 1)


end SixInput128114.RootEleven
