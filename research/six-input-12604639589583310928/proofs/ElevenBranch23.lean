import ElevenBranch22

namespace SixInput128114.RootEleven
open SynthesisBounds TableRestriction

def group0_1States : List Position := (readCodes 2 0xc40f30).map (stepNumber 0xffffffffffffffff nodeState0)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group0_1 : verifiedNodes 0xffffffffffffffff target 9 group0_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 101 [], .cut 102 []] (by decide +kernel)

def nodeState71 : Position := ([0xffffffff, 0xffff0000ffff, 0xff00ff00ff00ff, 0xf0f0f0f0f0f0f0f, 0x33333333ffffffff, 0x5555555555555555], 3689348818177884159, 4294967295, 3689348814741910323, 1)

def group71_0States : List Position := (readCodes 3 0xf40b40740).map (stepNumber 0xffffffffffffffff nodeState71)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group71_0 : verifiedNodes 0xffffffffffffffff target 8 group71_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 102 [], .cut 103 [], .cut 55 []] (by decide +kernel)

def nodeState72 : Position := ([0x55555555, 0xffffffff, 0xffff0000ffff, 0xff00ff00ff00ff, 0xf0f0f0f0f0f0f0f, 0x33333333ffffffff, 0x5555555555555555], 1431655765, 4294967295, 6148914691236517205, 0)

def group72_0States : List Position := (readCodes 21 0xc40840f30b30e30a30d30930c30830f20b20e20a20d20920c20820f10b10710).map (stepNumber 0xffffffffffffffff nodeState72)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group72_0 : verifiedNodes 0xffffffffffffffff target 7 group72_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 4 [], .cut 4 [], .cut 28 [], .cut 4 [], .cut 28 [], .cut 58 [], .cut 94 [], .cut 58 [], .cut 28 [], .cut 2 [], .cut 94 [], .cut 26 [], .cut 28 [], .cut 79 [], .cut 104 [], .cut 79 [], .cut 28 [], .cut 26 [], .cut 65 [], .cut 22 [], .cut 28 []] (by decide +kernel)

def nodeState73 : Position := ([0xffffffff, 0xffff0000ffff, 0xff00ff00ff00ff, 0xf0f0f0f0f0f0f0f, 0xf0f0f0f5f5f5f5f, 0x33333333ffffffff, 0x5555555555555555], 1085102593918590815, 1431655765, 1085102592571150095, 1)

def group73_0States : List Position := (readCodes 32 0xb53853b43743742642542442b51851741641541441a60960b50750740a40640940540140440a30630230930430b10810).map (stepNumber 0xffffffffffffffff nodeState73)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group73_0 : verifiedNodes 0xffffffffffffffff target 6 group73_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 4 [], .cut 14 [], .cut 28 [], .cut 14 [], .cut 16 [1061], .cut 28 [], .cut 14 [], .cut 28 [], .cut 18 [1061], .cut 18 [1061], .cut 14 [], .cut 29 [1028], .cut 16 [1061], .cut 20 [1060], .cut 14 [], .cut 14 [], .cut 14 [], .cut 4 [], .cut 23 [], .cut 19 [1027], .cut 23 [], .cut 19 [1027], .cut 14 [], .cut 14 [], .cut 26 [], .cut 27 [1060], .cut 26 [], .cut 27 [1060], .cut 28 [], .cut 28 [], .cut 14 [], .cut 14 []] (by decide +kernel)

def group73_1States : List Position := (readCodes 10 0xb64a64964864b54a54954854b63863).map (stepNumber 0xffffffffffffffff nodeState73)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group73_1 : verifiedNodes 0xffffffffffffffff target 6 group73_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 31 [], .cut 31 [], .cut 14 [], .cut 18 [1061], .cut 20 [1060], .cut 43 [], .cut 24 [], .cut 29 [1028], .cut 29 [1028], .cut 18 [1061]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound73 : excluded 0xffffffffffffffff target 7 nodeState73 :=
  joinSelected (ps := (group73_0States ++ (group73_1States ++ []))) (codes := (readCodes 234 0x86461a61a823bb082382361a61a864bb086300061a14500092614500061a61a00092692600082382300092792700082382300092792700061a61a00592600500561a00500092604500082382300592700500582300500092792700000045645a92641a71561a71571592671545a61a45aba7823823715a2b715715823715ba7a2ba23ba7000ba7715000715715000715ba7000ba771500500545a20d00d45a00500571520d20515692615670d61a70d70d92670d15661a15600082382370dc3370d70d82370d000c33c2315600015670d00070d70d00070d15600015670d00500525a41501525a00500570d41540570dba7705156715705156ba715670d71570d16661a61a00092692600061ad16166926d1600000002316600090500000090500000000016600016616600500500000000000000500516600080536e715715166ba716616671571536eba7c5a00070d70d166a7a16616670d70d000a7aa5a)) (by decide) (by decide) (by decide +kernel) (verified_append group73_0 (verified_append group73_1 (show verifiedNodes 0xffffffffffffffff target 6 [] from True.intro)))

def group72_1States : List Position := (readCodes 5 0xf40b40e40a40d40).map (stepNumber 0xffffffffffffffff nodeState72)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group72_1 : verifiedNodes 0xffffffffffffffff target 7 group72_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 4 [], .cut 4 [], .cut 28 [], .cut 22 [], .cut 14 []] (by decide +kernel)

def nodeState74 : Position := ([0xffffffff, 0xffff0000ffff, 0xff00ff00ff00ff, 0xf0f0f0f0f0f0f0f, 0x33333333aaaaaaaa, 0x5555555555555555], 3689348816746228394, 1431655765, 3689348818177884159, 3)

def group74_0States : List Position := (readCodes 32 0xf31e31d31c31f21e21d21c21f50750e50d50550c50f40740e40d40540c40f30e30d30c30f20e20d20c20f10e10d10c10).map (stepNumber 0xffffffffffffffff nodeState74)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group74_0 : verifiedNodes 0xffffffffffffffff target 6 group74_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 28 [], .cut 19 [3075], .cut 19 [3075], .cut 24 [], .cut 84 [3075], .cut 24 [], .cut 28 [], .cut 84 [3075], .cut 28 [], .cut 24 [], .cut 28 [], .cut 24 [], .cut 29 [3076], .cut 22 [], .cut 43 [], .cut 43 [], .cut 43 [], .cut 43 [], .cut 43 [], .cut 43 [], .cut 29 [3076], .cut 29 [3076], .cut 24 [], .cut 43 [], .cut 84 [3075], .cut 19 [3075], .cut 105 [], .cut 84 [3075], .cut 14 [], .cut 19 [3075], .cut 56 [], .cut 19 [3075]] (by decide +kernel)

def group74_1States : List Position := (readCodes 32 0xf54e54d54c54f53e53d53c53f43e43d43c43f52e52d52c52f42e42d42c42f32e32d32c32f51e51d51c51f41e41d41c41).map (stepNumber 0xffffffffffffffff nodeState74)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group74_1 : verifiedNodes 0xffffffffffffffff target 6 group74_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 43 [], .cut 43 [], .cut 43 [], .cut 43 [], .cut 43 [], .cut 29 [3076], .cut 29 [3076], .cut 43 [], .cut 84 [3075], .cut 105 [], .cut 84 [3075], .cut 14 [], .cut 43 [], .cut 43 [], .cut 43 [], .cut 43 [], .cut 43 [], .cut 29 [3076], .cut 29 [3076], .cut 43 [], .cut 43 [], .cut 43 [], .cut 43 [], .cut 43 [], .cut 43 [], .cut 29 [3076], .cut 29 [3076], .cut 43 [], .cut 43 [], .cut 29 [3076], .cut 29 [3076], .cut 43 []] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound74 : excluded 0xffffffffffffffff target 7 nodeState74 :=
  joinSelected (ps := (group74_0States ++ (group74_1States ++ []))) (codes := (readCodes 240 0x864926824000823bb0823000823926145000864bb0145000456e3a456000005926005000005e3a00500045692645600000582300500045692745600045682345600000592700500045a92645a000715b2e71500071592671500045ab2e45a00071582371500045aa2b45a00045a82345a000715a2b71500071500500500045a20d00d00045a00500500071520d20500015692615600070dd3670d00070d92670d000156d3615600070d82370d000156c3315600015682315600070dc3370d00070d00500500025a41501500025a00500500070d41540500070dba7705000156715705000156ba715600070d71570d000166000024000b8d926b8d000b8d000b8d000166926d16000b8d000b8d000166823823000166000905000b8d823905000b8d005005000023866023000023005005000b8d866b8d000b8d715b85000023ba7b85000023715715000b8dba7b8d00043370d70d000b8da7ab8d000b8d70d70d000433a7aa5a)) (by decide) (by decide) (by decide +kernel) (verified_append group74_0 (verified_append group74_1 (show verifiedNodes 0xffffffffffffffff target 6 [] from True.intro)))


end SixInput128114.RootEleven
