import ElevenBranch36

namespace SixInput128114.RootEleven
open SynthesisBounds TableRestriction

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group99_3 : verifiedNodes 0xffffffffffffffff target 8 group99_3States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 67 [3109], .cut 45 [], .cut 103 [], .cut 103 [], .cut 45 []] (by decide +kernel)

def nodeState111 : Position := ([0xffffffff, 0x555500005555, 0xffff0000ffff, 0xff00ff00ff00ff, 0xf0f0f0f0f0f0f0f, 0x3333333300000000, 0x5555555555555555], 93823560602965, 281470681808895, 6148914691236517205, 0)

def group111_0States : List Position := (readCodes 32 0xa51d51951c51851f41b41e41a41d41941c41841f31b31e31a31d31931c31831f21b21721f10710e10610d10510c10410).map (stepNumber 0xffffffffffffffff nodeState111)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group111_0 : verifiedNodes 0xffffffffffffffff target 7 group111_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 4 [], .cut 56 [], .cut 24 [], .cut 19 [3075], .cut 56 [], .cut 19 [3075], .cut 24 [], .cut 56 [], .cut 43 [], .cut 43 [], .cut 43 [], .cut 65 [], .cut 105 [], .cut 56 [], .cut 19 [3075], .cut 2 [], .cut 56 [], .cut 65 [], .cut 19 [3075], .cut 33 [], .cut 56 [], .cut 56 [], .cut 19 [3075], .cut 2 [], .cut 56 [], .cut 33 [], .cut 19 [3075], .cut 43 [], .cut 43 [], .cut 56 [], .cut 19 [3075], .cut 56 []] (by decide +kernel)

def group111_1States : List Position := (readCodes 32 0xe64d64c64f54e54d54c54f63e63d63c63f53e53d53c53f43e43d43c43f62762e62a62d62962562f61b61761f51b51e51).map (stepNumber 0xffffffffffffffff nodeState111)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group111_1 : verifiedNodes 0xffffffffffffffff target 7 group111_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 56 [], .cut 43 [], .cut 43 [], .cut 30 [], .cut 30 [], .cut 19 [3075], .cut 30 [], .cut 43 [], .cut 43 [], .cut 43 [], .cut 43 [], .cut 30 [], .cut 19 [3075], .cut 105 [], .cut 8 [3107], .cut 105 [], .cut 32 [], .cut 43 [], .cut 105 [], .cut 105 [], .cut 43 [], .cut 105 [], .cut 43 [], .cut 43 [], .cut 105 [], .cut 43 [], .cut 56 [], .cut 56 [], .cut 43 [], .cut 56 [], .cut 43 [], .cut 43 []] (by decide +kernel)

def group111_2States : List Position := (readCodes 5 0xf65e65d65c65f64).map (stepNumber 0xffffffffffffffff nodeState111)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group111_2 : verifiedNodes 0xffffffffffffffff target 7 group111_2States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 56 [], .cut 43 [], .cut 43 [], .cut 43 [], .cut 43 []] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound111 : excluded 0xffffffffffffffff target 8 nodeState111 :=
  joinSelected (ps := (group111_0States ++ (group111_1States ++ (group111_2States ++ [])))) (codes := (readCodes 180 0x864d3686400082361a61a000823d3682300086461a61a00045661a41600000571e00500000561a00500045671e45500000582300500086692786600086682382300000592700500045ad3641a00071561a715000715d3671500045a61a716000715823715000c7aa2b82b000c7a823823000715a2b71500071500500500045a20d00d00045a00500500071520d20500015600015600000061a61a000000000155000000000145000000823823000000864864000000823823000000864864000000005005000000415415000000005005000000415415000000ba7ba7000000715715000000ba7ba700000071571500000000070d000064000064000b8d000b8d000b8d000b8d000064000064)) (by decide) (by decide) (by decide +kernel) (verified_append group111_0 (verified_append group111_1 (verified_append group111_2 (show verifiedNodes 0xffffffffffffffff target 7 [] from True.intro))))

def group99_4States : List Position := (readCodes 1 0xd51).map (stepNumber 0xffffffffffffffff nodeState99)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group99_4 : verifiedNodes 0xffffffffffffffff target 8 group99_4States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 25 [3109]] (by decide +kernel)

def nodeState112 : Position := ([0xffffffff, 0xaaaa0000aaaa, 0xffff0000ffff, 0xff00ff00ff00ff, 0xf0f0f0f0f0f0f0f, 0x3333333300000000, 0x5555555555555555], 187647121205930, 281470681808895, 6148914691236517205, 2)

def group112_0States : List Position := (readCodes 25 0xc41841f31b31731331e31a31d31931531131c31831f21b21721f10710e10610d10510c10410).map (stepNumber 0xffffffffffffffff nodeState112)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group112_0 : verifiedNodes 0xffffffffffffffff target 7 group112_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 43 [], .cut 29 [3076], .cut 24 [], .cut 43 [], .cut 4 [], .cut 43 [], .cut 43 [], .cut 29 [3076], .cut 43 [], .cut 56 [], .cut 43 [], .cut 43 [], .cut 29 [3076], .cut 5 [3109], .cut 43 [], .cut 105 [], .cut 43 [], .cut 43 [], .cut 29 [3076], .cut 45 [], .cut 43 [], .cut 65 [], .cut 43 [], .cut 43 [], .cut 29 [3076]] (by decide +kernel)

def nodeState113 : Position := ([0xffffffff, 0xffff0000ffff, 0xff00ff00ff00ff, 0xf0f0f0f0f0f0f0f, 0xf0fafaf0f0fafaf, 0x3333333300000000, 0x5555555555555555], 1085279201626402735, 187647121205930, 1085102592571150095, 1)

def group113_0States : List Position := (readCodes 32 0xb64a64964864b54a54954854a63963b53853b43743742642542442761561741641541441631431a21921740640540440).map (stepNumber 0xffffffffffffffff nodeState113)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group113_0 : verifiedNodes 0xffffffffffffffff target 6 group113_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 28 [], .cut 18 [3109], .cut 28 [], .cut 24 [], .cut 105 [], .cut 105 [], .cut 56 [], .cut 56 [], .cut 56 [], .cut 19 [3075], .cut 56 [], .cut 20 [3108], .cut 43 [], .cut 30 [3073], .cut 26 [], .cut 27 [3108], .cut 26 [], .cut 27 [3108], .cut 29 [3076], .cut 29 [3076], .cut 43 [], .cut 43 [], .cut 29 [3076], .cut 29 [3076], .cut 43 [], .cut 43 [], .cut 43 [], .cut 18 [3109], .cut 20 [3108], .cut 29 [3076], .cut 29 [3076], .cut 43 []] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound113 : excluded 0xffffffffffffffff target 7 nodeState113 :=
  joinSelected (ps := (group113_0States ++ [])) (codes := (readCodes 183 0x864d3682482361a61a823d3682386461a61a00061a61a00071e71e00061a14500071e14500082382300092792700082382300092792786661a61a00071e71e00061a61a86671e71e00082382386692786686682382300092792700000000545ad3641a71561a715715d3671545a61a716715823715c7aa2b82bc7a823823715a2b71571500071545a00045a45a00045a71500071571586671545aa6e45a45a86645a715a6e71525a00021a70d61a70d70d00070d25a61a25a70d82370da7ac33833a7a82382370dc3370d70d00070d25a00015625a00025a70d00070d70d86670d25a00025a25a86625a70d00070d70dba7705000715705000ba7ba770d71570db8d000b8d023000023023000023b8d000b8d)) (by decide) (by decide) (by decide +kernel) (verified_append group113_0 (show verifiedNodes 0xffffffffffffffff target 6 [] from True.intro))

def group112_1States : List Position := (readCodes 32 0xc54f63e63d63c63f53e53d53c53f43e43d43c43f62b62762d61961561f51b51e51a51d51951c51851f41b41e41a41d41).map (stepNumber 0xffffffffffffffff nodeState112)


end SixInput128114.RootEleven
