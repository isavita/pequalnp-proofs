import ElevenBranch24

namespace SixInput128114.RootEleven
open SynthesisBounds TableRestriction

def nodeState78 : Position := ([0xffffffff, 0xffff0000ffff, 0xff00ff00ff00ff, 0xf0f0f0f0f0f0f0f, 0xf0f0f0fafafafaf, 0x33333333ffffffff, 0x5555555555555555], 1085102595266031535, 2863311530, 1085102592571150095, 1)

def group78_0States : List Position := (readCodes 32 0xb43743742642542442632432b51851741641541441731531b60860b50750740a40640940540140440a30630230930430).map (stepNumber 0xffffffffffffffff nodeState78)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group78_0 : verifiedNodes 0xffffffffffffffff target 6 group78_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 28 [], .cut 14 [], .cut 16 [1061], .cut 28 [], .cut 14 [], .cut 28 [], .cut 18 [1061], .cut 18 [1061], .cut 14 [], .cut 28 [], .cut 16 [1061], .cut 20 [1060], .cut 43 [], .cut 43 [], .cut 4 [], .cut 14 [], .cut 19 [1027], .cut 19 [1027], .cut 23 [], .cut 19 [1027], .cut 23 [], .cut 19 [1027], .cut 14 [], .cut 14 [], .cut 84 [1027], .cut 84 [1027], .cut 26 [], .cut 27 [1060], .cut 26 [], .cut 27 [1060], .cut 29 [1028], .cut 29 [1028]] (by decide +kernel)

def group78_1States : List Position := (readCodes 12 0xb64a64964864b54a54954854a63963b53853).map (stepNumber 0xffffffffffffffff nodeState78)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group78_1 : verifiedNodes 0xffffffffffffffff target 6 group78_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 14 [], .cut 14 [], .cut 29 [1028], .cut 29 [1028], .cut 14 [], .cut 18 [1061], .cut 20 [1060], .cut 14 [], .cut 20 [1060], .cut 18 [1061], .cut 29 [1028], .cut 22 []] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound78 : excluded 0xffffffffffffffff target 7 nodeState78 :=
  joinSelected (ps := (group78_0States ++ (group78_1States ++ []))) (codes := (readCodes 234 0x86461a61a823bb082382361a61a864bb086300061a61a00092692600061a14500092614500082382300092792700082382300092792745661a41600092641600061a61a45692645600082382345692745645682345600092792700000000545a92641a71561a71571592671545a61a45aba7823823715a2b715715823715ba7a2ba2371500071545a00045a45a00045a71500071571545671545a00045a45a45645671500071515692615670d61a70d70d92670d15661a15600082382370dc3370d70d82370d000c33c2370d00070d15600015615600015670d00070d70d00070d25a45605625a00025a70d45670d70dba7705156715705156ba715670d71570d00061a61a90592690590561a905000926e1a000000b8d905000905000000166000000000905000905905456905000000000000456456905000905b0d715b05905ba7905905715905b0dba790dd1570dd05905a7a90590570d905d15a7a915)) (by decide) (by decide) (by decide +kernel) (verified_append group78_0 (verified_append group78_1 (show verifiedNodes 0xffffffffffffffff target 6 [] from True.intro)))

def group77_1States : List Position := (readCodes 5 0xf40b40e40a40d40).map (stepNumber 0xffffffffffffffff nodeState77)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group77_1 : verifiedNodes 0xffffffffffffffff target 7 group77_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 4 [], .cut 4 [], .cut 29 [1028], .cut 22 [], .cut 14 []] (by decide +kernel)

def nodeState79 : Position := ([0xffffffff, 0xffff0000ffff, 0xff00ff00ff00ff, 0xf0f0f0f0f0f0f0f, 0x3333333355555555, 0x5555555555555555], 3689348815314572629, 2863311530, 3689348818177884159, 3)

def group79_0States : List Position := (readCodes 32 0xf31e31d31c31f21e21d21c21f50750e50d50550c50f40740e40d40540c40f30e30d30c30f20e20d20c20f10e10d10c10).map (stepNumber 0xffffffffffffffff nodeState79)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group79_0 : verifiedNodes 0xffffffffffffffff target 6 group79_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 28 [], .cut 19 [1027], .cut 19 [1027], .cut 24 [], .cut 84 [1027], .cut 24 [], .cut 28 [], .cut 84 [1027], .cut 28 [], .cut 24 [], .cut 28 [], .cut 24 [], .cut 28 [], .cut 22 [], .cut 24 [], .cut 29 [1028], .cut 43 [], .cut 43 [], .cut 28 [], .cut 24 [], .cut 29 [1028], .cut 29 [1028], .cut 24 [], .cut 24 [], .cut 84 [1027], .cut 19 [1027], .cut 53 [1026], .cut 84 [1027], .cut 14 [], .cut 19 [1027], .cut 80 [], .cut 19 [1027]] (by decide +kernel)

def group79_1States : List Position := (readCodes 21 0xc43f52e52d52c52f42e42d42c42f32e32d32c32f51e51d51c51f41e41d41c41).map (stepNumber 0xffffffffffffffff nodeState79)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group79_1 : verifiedNodes 0xffffffffffffffff target 6 group79_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 80 [], .cut 19 [1027], .cut 80 [], .cut 19 [1027], .cut 19 [1027], .cut 29 [1028], .cut 29 [1028], .cut 19 [1027], .cut 84 [1027], .cut 66 [3], .cut 84 [1027], .cut 14 [], .cut 84 [1027], .cut 66 [3], .cut 84 [1027], .cut 66 [3], .cut 84 [1027], .cut 29 [1028], .cut 29 [1028], .cut 84 [1027], .cut 14 []] (by decide +kernel)

def nodeState80 : Position := ([0xffffffff, 0xffff0000ffff, 0xff00ff00ff00ff, 0xf0f0f0f0f0f0f0f, 0x3333333355555555, 0x3f3f3f3f5f5f5f5f, 0x5555555555555555], 4557430889337806687, 1085102592571150095, 3689348815314572629, 1)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound80 : excluded 0xffffffffffffffff target 6 nodeState80 :=
  joinSelected (ps := []) (codes := (readCodes 28 0x926bb0926bb061a61a823863927826005005866456823005ba7715715ba715670d70d156168905905168)) (by decide) (by decide) (by decide +kernel) (show verifiedNodes 0xffffffffffffffff target 5 [] from True.intro)

def group79_2States : List Position := (readCodes 1 0xe43).map (stepNumber 0xffffffffffffffff nodeState79)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group79_2 : verifiedNodes 0xffffffffffffffff target 6 group79_2States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 14 []] (by decide +kernel)

def nodeState81 : Position := ([0xffffffff, 0xffff0000ffff, 0xff00ff00ff00ff, 0xf0f0f0f0f0f0f0f, 0x3030303050505050, 0x3333333355555555, 0x5555555555555555], 3472328296766656592, 1085102592571150095, 3689348815314572629, 3)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound81 : excluded 0xffffffffffffffff target 6 nodeState81 :=
  joinSelected (ps := []) (codes := (readCodes 26 0x61a61a823863926bb0926bb0927456926bab45600545a71571545a15670d70d156064905905064)) (by decide) (by decide) (by decide +kernel) (show verifiedNodes 0xffffffffffffffff target 5 [] from True.intro)

def group79_3States : List Position := (readCodes 8 0xf54e54d54c54f53e53d53c53).map (stepNumber 0xffffffffffffffff nodeState79)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group79_3 : verifiedNodes 0xffffffffffffffff target 6 group79_3States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 14 [], .cut 29 [1028], .cut 29 [1028], .cut 51 [1028], .cut 55 [], .cut 29 [1028], .cut 29 [1028], .cut 24 []] (by decide +kernel)


end SixInput128114.RootEleven
