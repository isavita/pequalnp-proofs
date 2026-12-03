import ElevenBranch44

namespace SixInput128114.RootEleven
open SynthesisBounds TableRestriction

def group137_0States : List Position := (readCodes 32 0x565465964564763663563463762662562462761a61661261961561161461b60760360a60660260960560160860460060).map (stepNumber 0xffffffffffffffff nodeState137)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group137_0 : verifiedNodes 0xffffffffffffffff target 7 group137_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 16 [], .cut 28 [], .cut 31 [], .cut 12 [], .cut 31 [], .cut 31 [], .cut 20 [], .cut 28 [], .cut 20 [], .cut 18 [], .cut 31 [], .cut 31 [], .cut 28 [], .cut 61 [], .cut 14 [], .cut 31 [], .cut 60 [], .cut 28 [], .cut 31 [], .cut 31 [], .cut 31 [], .cut 19 [], .cut 80 [], .cut 19 [], .cut 84 [], .cut 54 [], .cut 84 [], .cut 31 [], .cut 29 [], .cut 29 [], .cut 43 [], .cut 31 []] (by decide +kernel)

def group137_1States : List Position := (readCodes 6 0xb76776675475765665).map (stepNumber 0xffffffffffffffff nodeState137)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group137_1 : verifiedNodes 0xffffffffffffffff target 7 group137_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 43 [], .cut 31 [], .cut 31 [], .cut 31 [], .cut 31 [], .cut 31 []] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound137 : excluded 0xffffffffffffffff target 8 nodeState137 :=
  joinSelected (ps := (group137_0States ++ (group137_1States ++ []))) (codes := (readCodes 78 0x926864e3a824823000823823e3a82386400086382300082392700092792700092782300082300000000545a00045a71500071571500071545a00045a15600015670d00070d70d00070d1560001560e40000e40000000000000000000e40000e4000000000000000000000000000000000000)) (by decide) (by decide) (by decide +kernel) (verified_append group137_0 (verified_append group137_1 (show verifiedNodes 0xffffffffffffffff target 7 [] from True.intro)))

def group123_5States : List Position := (readCodes 4 0xf65e65d65c65).map (stepNumber 0xffffffffffffffff nodeState123)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group123_5 : verifiedNodes 0xffffffffffffffff target 8 group123_5States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 68 [], .cut 55 [], .cut 68 [], .cut 55 []] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound123 : excluded 0xffffffffffffffff target 9 nodeState123 :=
  joinSelected (ps := (group123_0States ++ ([nodeState124] ++ (group123_1States ++ (group123_2States ++ ([nodeState135] ++ (group123_3States ++ ([nodeState136] ++ (group123_4States ++ ([nodeState137] ++ (group123_5States ++ []))))))))))) (codes := (readCodes 244 0x864926824000823bb0823000823926823000864bb0863000456e3a456000005926005000005e3a00500045692645600008782300700000592700500000582300500008792708500045a92645a000715b2e71500071592671500045ab2e45a000797823795000715a2b715000715823715000797a2b71700071500500500045a20d00d00045a00500500071520d20500015692615600070dd3670d00070d92670d000156d3615600078f82378d00070dc3370d00070d82370d00078fc3370f00070d00500500025a41501500025a00500500070d41540500070dba7705000156715705000156ba715600070d71570d0000e40000e4000000926926000000000d1600000000014500000000000000000082382300000000000000000082382300000000500500000045645600000000500500000045645600000071571500000045a45a00000071571500000045a45a00000070d70d00000015615600000070d70d000000156156000000000905)) (by decide) (by decide) (by decide +kernel) (verified_append group123_0 (verified_append (show verifiedNodes 0xffffffffffffffff target 8 [nodeState124] from ⟨nodeBound124, True.intro⟩) (verified_append group123_1 (verified_append group123_2 (verified_append (show verifiedNodes 0xffffffffffffffff target 8 [nodeState135] from ⟨nodeBound135, True.intro⟩) (verified_append group123_3 (verified_append (show verifiedNodes 0xffffffffffffffff target 8 [nodeState136] from ⟨nodeBound136, True.intro⟩) (verified_append group123_4 (verified_append (show verifiedNodes 0xffffffffffffffff target 8 [nodeState137] from ⟨nodeBound137, True.intro⟩) (verified_append group123_5 (show verifiedNodes 0xffffffffffffffff target 8 [] from True.intro)))))))))))

def group0_4States : List Position := (readCodes 1 0xd50).map (stepNumber 0xffffffffffffffff nodeState0)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group0_4 : verifiedNodes 0xffffffffffffffff target 9 group0_4States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 119 []] (by decide +kernel)

def nodeState138 : Position := ([0xaaaaaaaa, 0xffffffff, 0xffff0000ffff, 0xff00ff00ff00ff, 0xf0f0f0f0f0f0f0f, 0x3333333333333333, 0x5555555555555555], 2863311530, 4294967295, 6148914691236517205, 2)

def group138_0States : List Position := (readCodes 21 0xc40840f30b30e30a30d30930c30830f20b20e20a20d20920c20820f10b10710).map (stepNumber 0xffffffffffffffff nodeState138)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group138_0 : verifiedNodes 0xffffffffffffffff target 8 group138_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 112 [], .cut 89 [], .cut 4 [], .cut 52 [], .cut 29 [], .cut 62 [], .cut 19 [], .cut 120 [], .cut 29 [], .cut 36 [], .cut 19 [], .cut 3 [], .cut 29 [], .cut 7 [], .cut 84 [], .cut 121 [], .cut 29 [], .cut 3 [], .cut 84 [], .cut 12 [], .cut 29 []] (by decide +kernel)

def nodeState139 : Position := ([0xffffffff, 0xffff0000ffff, 0xff00ff00ff00ff, 0xf0f0f0f0f0f0f0f, 0xf0f0f0fafafafaf, 0x3333333333333333, 0x5555555555555555], 1085102595266031535, 2863311530, 1085102592571150095, 1)

def group139_0States : List Position := (readCodes 23 0xc50f40740e40640d40540c40440f30e30630d30c30430f20e20d20c20f10e10d10c10).map (stepNumber 0xffffffffffffffff nodeState139)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group139_0 : verifiedNodes 0xffffffffffffffff target 7 group139_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 4 [], .cut 19 [], .cut 19 [], .cut 14 [], .cut 84 [], .cut 14 [], .cut 4 [], .cut 84 [], .cut 4 [], .cut 14 [], .cut 14 [], .cut 16 [], .cut 14 [], .cut 14 [], .cut 4 [], .cut 69 [], .cut 18 [], .cut 14 [], .cut 16 [], .cut 16 [], .cut 20 [], .cut 14 [], .cut 43 []] (by decide +kernel)

def nodeState140 : Position := ([0xffffffff, 0xffff0000ffff, 0xff00ff00ff00ff, 0xf0f0f0f0f0f0f0f, 0xf0f0f0fafafafaf, 0x33333333ffffffff, 0x5555555555555555], 3689348818177884159, 4294967295, 3689348814741910323, 1)

def group140_0States : List Position := (readCodes 32 0xb64a64964864b54a54954854a63963b53853b43743742642542442632432b51851741641541441731531b60860b50750).map (stepNumber 0xffffffffffffffff nodeState140)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group140_0 : verifiedNodes 0xffffffffffffffff target 6 group140_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 43 [], .cut 43 [], .cut 4 [], .cut 14 [], .cut 19 [1027], .cut 19 [1027], .cut 23 [], .cut 19 [1027], .cut 23 [], .cut 19 [1027], .cut 14 [], .cut 14 [], .cut 84 [1027], .cut 84 [1027], .cut 26 [], .cut 27 [1060], .cut 26 [], .cut 27 [1060], .cut 29 [1028], .cut 29 [1028], .cut 14 [], .cut 14 [], .cut 29 [1028], .cut 29 [1028], .cut 14 [], .cut 18 [1061], .cut 20 [1060], .cut 14 [], .cut 20 [1060], .cut 18 [1061], .cut 29 [1028], .cut 22 []] (by decide +kernel)


end SixInput128114.RootEleven
