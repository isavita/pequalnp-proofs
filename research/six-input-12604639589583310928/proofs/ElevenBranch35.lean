import ElevenBranch34

namespace SixInput128114.RootEleven
open SynthesisBounds TableRestriction

def group99_1States : List Position := (readCodes 1 0xd50).map (stepNumber 0xffffffffffffffff nodeState99)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group99_1 : verifiedNodes 0xffffffffffffffff target 8 group99_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 55 []] (by decide +kernel)

def nodeState107 : Position := ([0xaaaaaaaa, 0xffffffff, 0xffff0000ffff, 0xff00ff00ff00ff, 0xf0f0f0f0f0f0f0f, 0x3333333300000000, 0x5555555555555555], 2863311530, 4294967295, 6148914691236517205, 2)

def group107_0States : List Position := (readCodes 21 0xc40840f30b30e30a30d30930c30830f20b20e20a20d20920c20820f10b10710).map (stepNumber 0xffffffffffffffff nodeState107)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group107_0 : verifiedNodes 0xffffffffffffffff target 7 group107_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 43 [], .cut 4 [], .cut 43 [], .cut 43 [], .cut 29 [3076], .cut 30 [], .cut 43 [], .cut 43 [], .cut 29 [3076], .cut 56 [], .cut 43 [], .cut 43 [], .cut 29 [3076], .cut 105 [], .cut 43 [], .cut 43 [], .cut 29 [3076], .cut 65 [], .cut 43 [], .cut 43 [], .cut 29 [3076]] (by decide +kernel)

def nodeState108 : Position := ([0xffffffff, 0xffff0000ffff, 0xff00ff00ff00ff, 0xf0f0f0f0f0f0f0f, 0xf0f0f0fafafafaf, 0x3333333300000000, 0x5555555555555555], 1085102595266031535, 2863311530, 1085102592571150095, 1)

def group108_0States : List Position := (readCodes 32 0x964864b54a54954854a63963a53953b43743742642542442632432741641541441731531950550740640540440630430).map (stepNumber 0xffffffffffffffff nodeState108)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group108_0 : verifiedNodes 0xffffffffffffffff target 6 group108_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 28 [], .cut 28 [], .cut 28 [], .cut 18 [3109], .cut 28 [], .cut 20 [3108], .cut 14 [], .cut 43 [], .cut 19 [3075], .cut 19 [3075], .cut 56 [], .cut 19 [3075], .cut 56 [], .cut 19 [3075], .cut 84 [3075], .cut 84 [3075], .cut 26 [], .cut 27 [3108], .cut 26 [], .cut 27 [3108], .cut 29 [3076], .cut 29 [3076], .cut 43 [], .cut 43 [], .cut 29 [3076], .cut 29 [3076], .cut 20 [3108], .cut 43 [], .cut 43 [], .cut 18 [3109], .cut 20 [3108], .cut 18 [3109]] (by decide +kernel)

def group108_1States : List Position := (readCodes 2 0xb64a64).map (stepNumber 0xffffffffffffffff nodeState108)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group108_1 : verifiedNodes 0xffffffffffffffff target 6 group108_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 29 [3076], .cut 43 []] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound108 : excluded 0xffffffffffffffff target 7 nodeState108 :=
  joinSelected (ps := (group108_0States ++ (group108_1States ++ []))) (codes := (readCodes 234 0x86492682482361a61a82392682386461a61a00061a61a00092692600061a14500092614500082382300092792700082382300092792745661a41600092641600061a61a45692645645682345600092792700082382345692745600000000545a92641a71561a71571592671545a61a45a715823715c7aa2b82bc7a823823715a2b71571500071545a00045a45a00045a71500071571545671545a00045a45a45645671500071515692615670d61a70d70d92670d15661a15670d82370da7ac33833a7a82382370dc3370d70d00070d15600015615600015670d00070d70d00070d25a45605625a00025a70d45670d70dba7705156715705156ba715670d71570d06461a61ab8d926b8db8d61ab8d064926063000000905b8d000b8d023000023023000023b8d000b8db8d456b8d023000023023456456b8d000b8db8d715b85023ba7b85023715715b8dba7b8d43370d70db8da7ab8db8d70d70d433a7a423)) (by decide) (by decide) (by decide +kernel) (verified_append group108_0 (verified_append group108_1 (show verifiedNodes 0xffffffffffffffff target 6 [] from True.intro)))

def group107_1States : List Position := (readCodes 5 0xf40b40e40a40d40).map (stepNumber 0xffffffffffffffff nodeState107)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group107_1 : verifiedNodes 0xffffffffffffffff target 7 group107_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 43 [], .cut 43 [], .cut 29 [3076], .cut 33 [], .cut 43 []] (by decide +kernel)

def nodeState109 : Position := ([0xffffffff, 0xffff0000ffff, 0xff00ff00ff00ff, 0xf0f0f0f0f0f0f0f, 0x33333333aaaaaaaa, 0x5555555555555555], 3689348816746228394, 2863311530, 3689348813882916864, 1)

def group109_0States : List Position := (readCodes 32 0xf31e31d31c31f21e21d21c21f50750e50d50550c50f40740e40d40540c40f30e30d30c30f20e20d20c20f10e10d10c10).map (stepNumber 0xffffffffffffffff nodeState109)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group109_0 : verifiedNodes 0xffffffffffffffff target 6 group109_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 28 [], .cut 19 [3075], .cut 19 [3075], .cut 24 [], .cut 84 [3075], .cut 24 [], .cut 28 [], .cut 84 [3075], .cut 28 [], .cut 24 [], .cut 28 [], .cut 24 [], .cut 29 [3076], .cut 22 [], .cut 43 [], .cut 43 [], .cut 43 [], .cut 43 [], .cut 43 [], .cut 43 [], .cut 29 [3076], .cut 29 [3076], .cut 24 [], .cut 43 [], .cut 84 [3075], .cut 19 [3075], .cut 105 [], .cut 84 [3075], .cut 14 [], .cut 19 [3075], .cut 56 [], .cut 19 [3075]] (by decide +kernel)

def group109_1States : List Position := (readCodes 32 0xf54e54d54c54f53e53d53c53f43e43d43c43f52e52d52c52f42e42d42c42f32e32d32c32f51e51d51c51f41e41d41c41).map (stepNumber 0xffffffffffffffff nodeState109)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group109_1 : verifiedNodes 0xffffffffffffffff target 6 group109_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 43 [], .cut 43 [], .cut 43 [], .cut 43 [], .cut 43 [], .cut 29 [3076], .cut 29 [3076], .cut 43 [], .cut 84 [3075], .cut 105 [], .cut 84 [3075], .cut 14 [], .cut 43 [], .cut 43 [], .cut 43 [], .cut 43 [], .cut 43 [], .cut 29 [3076], .cut 29 [3076], .cut 43 [], .cut 43 [], .cut 43 [], .cut 43 [], .cut 43 [], .cut 43 [], .cut 29 [3076], .cut 29 [3076], .cut 43 [], .cut 43 [], .cut 29 [3076], .cut 29 [3076], .cut 43 []] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound109 : excluded 0xffffffffffffffff target 7 nodeState109 :=
  joinSelected (ps := (group109_0States ++ (group109_1States ++ []))) (codes := (readCodes 240 0x864926824000823bb0823000823926145000864bb0145000456e3a456000005926005000005e3a00500045692645600000582300500045692745600045682345600000592700500045a92645a000715b2e71500071592671500045ab2e45a00071582371500045aa2b45a00045a82345a000715a2b71500071500500500045a20d00d00045a00500500071520d20500015692615600070dd3670d00070d92670d000156d3615600070d82370d000156c3315600015682315600070dc3370d00070d00500500025a41501500025a00500500070d41540500070dba7705000156715705000156ba715600070d71570d000166000024000b8d926b8d000b8d000b8d000166926d16000b8d000b8d000166823823000166000905000b8d823905000b8d005005000023866023000023005005000b8d866b8d000b8d715b85000023ba7b85000023715715000b8dba7b8d00043370d70d000b8da7ab8d000b8d70d70d000433a7aa5a)) (by decide) (by decide) (by decide +kernel) (verified_append group109_0 (verified_append group109_1 (show verifiedNodes 0xffffffffffffffff target 6 [] from True.intro)))


end SixInput128114.RootEleven
