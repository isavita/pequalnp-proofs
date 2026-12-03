import ElevenBranch45

namespace SixInput128114.RootEleven
open SynthesisBounds TableRestriction

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound140 : excluded 0xffffffffffffffff target 7 nodeState140 :=
  joinSelected (ps := (group140_0States ++ [])) (codes := (readCodes 186 0x86461a61a823bb082382361a61a864bb086300061a61a00092692600061a14500092614500082382300092792700082382300092792745661a41600092641600061a61a45692645600082382345692745645682345600092792700000000545a92641a71561a71571592671545a61a45aba7823823715a2b715715823715ba7a2ba2371500071545a00045a45a00045a71500071571545671545a00045a45a45645671500071515692615670d61a70d70d92670d15661a15600082382370dc3370d70d82370d000c33c2370d00070d15600015615600015670d00070d70d00070d25a45605625a00025a70d45670d70dba7705156715705156ba715670d71570d00061a61a90592690590561a905000926e1a000000b8d)) (by decide) (by decide) (by decide +kernel) (verified_append group140_0 (show verifiedNodes 0xffffffffffffffff target 6 [] from True.intro))

def group139_1States : List Position := (readCodes 2 0xe50d50).map (stepNumber 0xffffffffffffffff nodeState139)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group139_1 : verifiedNodes 0xffffffffffffffff target 7 group139_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 14 [], .cut 14 []] (by decide +kernel)

def nodeState141 : Position := ([0xffffffff, 0xffff0000ffff, 0xff00ff00ff00ff, 0xf0f0f0f0f0f0f0f, 0xf0f0f0fafafafaf, 0x3333333300000000, 0x5555555555555555], 3689348813882916864, 4294967295, 3689348814741910323, 3)

def group141_0States : List Position := (readCodes 28 0xb64a64964864b54a54954854a63963a53953b43743742642542442632432741641541441731531950550).map (stepNumber 0xffffffffffffffff nodeState141)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group141_0 : verifiedNodes 0xffffffffffffffff target 6 group141_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 14 [], .cut 43 [], .cut 19 [3075], .cut 19 [3075], .cut 56 [], .cut 19 [3075], .cut 56 [], .cut 19 [3075], .cut 84 [3075], .cut 84 [3075], .cut 26 [], .cut 27 [3108], .cut 26 [], .cut 27 [3108], .cut 29 [3076], .cut 29 [3076], .cut 43 [], .cut 43 [], .cut 29 [3076], .cut 29 [3076], .cut 20 [3108], .cut 43 [], .cut 43 [], .cut 18 [3109], .cut 20 [3108], .cut 18 [3109], .cut 29 [3076], .cut 43 []] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound141 : excluded 0xffffffffffffffff target 7 nodeState141 :=
  joinSelected (ps := (group141_0States ++ [])) (codes := (readCodes 186 0x86492682482361a61a82392682386461a61a00061a61a00092692600061a14500092614500082382300092792700082382300092792745661a41600092641600061a61a45692645645682345600092792700082382345692745600000000545a92641a71561a71571592671545a61a45a715823715c7aa2b82bc7a823823715a2b71571500071545a00045a45a00045a71500071571545671545a00045a45a45645671500071515692615670d61a70d70d92670d15661a15670d82370da7ac33833a7a82382370dc3370d70d00070d15600015615600015670d00070d70d00070d25a45605625a00025a70d45670d70dba7705156715705156ba715670d71570d06461a61ab8d926b8db8d61ab8d064926063000000905)) (by decide) (by decide) (by decide +kernel) (verified_append group141_0 (show verifiedNodes 0xffffffffffffffff target 6 [] from True.intro))

def group139_2States : List Position := (readCodes 32 0x432f61e61d61c61f51e51d51c51f41741e41641d41541c41441f31731e31d31531c31f21e21d21c21f60e60d60c60f50).map (stepNumber 0xffffffffffffffff nodeState139)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group139_2 : verifiedNodes 0xffffffffffffffff target 7 group139_2States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 43 [], .cut 4 [], .cut 29 [], .cut 29 [], .cut 14 [], .cut 84 [], .cut 19 [], .cut 53 [], .cut 84 [], .cut 14 [], .cut 19 [], .cut 19 [], .cut 2 [], .cut 19 [], .cut 19 [], .cut 2 [], .cut 69 [], .cut 19 [], .cut 19 [], .cut 2 [], .cut 2 [], .cut 19 [], .cut 19 [], .cut 43 [], .cut 19 [], .cut 14 [], .cut 43 [], .cut 19 [], .cut 29 [], .cut 29 [], .cut 19 [], .cut 84 []] (by decide +kernel)

def group139_3States : List Position := (readCodes 1 0xc32).map (stepNumber 0xffffffffffffffff nodeState139)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group139_3 : verifiedNodes 0xffffffffffffffff target 7 group139_3States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 84 []] (by decide +kernel)

def nodeState142 : Position := ([0xffffffff, 0xffff0000ffff, 0xff00ff00ff00ff, 0xf0f0f0f0f0f0f0f, 0xf0f0f0fafafafaf, 0xfff0fff0fff0fff, 0x3333333333333333, 0x5555555555555555], 1152657617789587455, 71777214294589695, 1085102592571150095, 1)

def group142_0States : List Position := (readCodes 9 0x265065354254154054353342042).map (stepNumber 0xffffffffffffffff nodeState142)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group142_0 : verifiedNodes 0xffffffffffffffff target 6 group142_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 26 [], .cut 27 [], .cut 84 [], .cut 29 [], .cut 27 [], .cut 29 [], .cut 26 [], .cut 43 [], .cut 14 []] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound142 : excluded 0xffffffffffffffff target 7 nodeState142 :=
  joinSelected (ps := (group142_0States ++ [])) (codes := (readCodes 57 0x61a61c61a69a61ab2e61ab2e82300082300061a92614514582392782392700000000000041641661a4564584564564d600000541a41a92645a45c45a45a4da71500045a45a00045645a70d15615670db0d905905b0d)) (by decide) (by decide) (by decide +kernel) (verified_append group142_0 (show verifiedNodes 0xffffffffffffffff target 6 [] from True.intro))

def group139_4States : List Position := (readCodes 6 0x542c42442f32e32632).map (stepNumber 0xffffffffffffffff nodeState139)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group139_4 : verifiedNodes 0xffffffffffffffff target 7 group139_4States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 84 [], .cut 84 [], .cut 14 [], .cut 26 [], .cut 84 [], .cut 27 []] (by decide +kernel)

def nodeState143 : Position := ([0xffffffff, 0xffff0000ffff, 0xff00ff00ff00ff, 0xf0f0f0f0f0f0f0f, 0xf0f0f0fafafafaf, 0xfff0fffafffafff, 0x3333333333333333, 0x5555555555555555], 1152657620473982975, 71777214294589695, 1085102595266031535, 1)

def group143_0States : List Position := (readCodes 5 0x265065354353342).map (stepNumber 0xffffffffffffffff nodeState143)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group143_0 : verifiedNodes 0xffffffffffffffff target 6 group143_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 27 [], .cut 84 [], .cut 26 [], .cut 43 [], .cut 14 []] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound143 : excluded 0xffffffffffffffff target 7 nodeState143 :=
  joinSelected (ps := (group143_0States ++ [])) (codes := (readCodes 50 0x61a61c61a69a61ab2e61ab2e82300082300061a92614514582392782392700041641661a4564584564564d600000541a41a92645a45c45a45a4da71500045a70d15615670db0d905905b0d)) (by decide) (by decide) (by decide +kernel) (verified_append group143_0 (show verifiedNodes 0xffffffffffffffff target 6 [] from True.intro))


end SixInput128114.RootEleven
