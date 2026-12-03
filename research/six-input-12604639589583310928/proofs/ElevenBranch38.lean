import ElevenBranch37

namespace SixInput128114.RootEleven
open SynthesisBounds TableRestriction

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group112_1 : verifiedNodes 0xffffffffffffffff target 7 group112_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 43 [], .cut 43 [], .cut 29 [3076], .cut 33 [], .cut 43 [], .cut 43 [], .cut 29 [3076], .cut 43 [], .cut 43 [], .cut 43 [], .cut 29 [3076], .cut 43 [], .cut 43 [], .cut 43 [], .cut 43 [], .cut 29 [3076], .cut 30 [], .cut 43 [], .cut 43 [], .cut 84 [3075], .cut 105 [], .cut 84 [3075], .cut 105 [], .cut 43 [], .cut 43 [], .cut 43 [], .cut 43 [], .cut 43 [], .cut 29 [3076], .cut 29 [3076], .cut 43 [], .cut 43 []] (by decide +kernel)

def group112_2States : List Position := (readCodes 11 0xf65e65d65c65f64e64d64c64f54e54d54).map (stepNumber 0xffffffffffffffff nodeState112)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group112_2 : verifiedNodes 0xffffffffffffffff target 7 group112_2States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 43 [], .cut 43 [], .cut 43 [], .cut 43 [], .cut 29 [3076], .cut 29 [3076], .cut 43 [], .cut 43 [], .cut 29 [3076], .cut 29 [3076], .cut 43 []] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound112 : excluded 0xffffffffffffffff target 8 nodeState112 :=
  joinSelected (ps := (group112_0States ++ ([nodeState113] ++ (group112_1States ++ (group112_2States ++ []))))) (codes := (readCodes 172 0x864d3686400082361a61a000823d3682300086461a61a00045661a41600000571e00500000561a00500045671e45500000582300500086692786600086682382300000592700500045ad3641a00071561a715000715d3671500045a61a716000715823715000c7aa2b82b000c7a823823000715a2b71500071500500500045a20d00d00045a00500500071520d20500000000021a000000000145000000864864000000823823000000864864000000823823000000866866000000005005000000866866000000005005000000000000000000715715000000000000000000715715000000000156000b8d000b8d000064000064000064000064000b8d000b8d)) (by decide) (by decide) (by decide +kernel) (verified_append group112_0 (verified_append (show verifiedNodes 0xffffffffffffffff target 7 [nodeState113] from ⟨nodeBound113, True.intro⟩) (verified_append group112_1 (verified_append group112_2 (show verifiedNodes 0xffffffffffffffff target 7 [] from True.intro)))))

def group99_5States : List Position := (readCodes 18 0xc53f43e43d43c43f52e52d52c52f42e42d42c42f32e32d32c32f51).map (stepNumber 0xffffffffffffffff nodeState99)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group99_5 : verifiedNodes 0xffffffffffffffff target 8 group99_5States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 81 [3109], .cut 45 [], .cut 66 [], .cut 45 [], .cut 66 [], .cut 45 [], .cut 45 [], .cut 45 [], .cut 45 [], .cut 45 [], .cut 66 [], .cut 45 [], .cut 66 [], .cut 45 [], .cut 103 [], .cut 103 [], .cut 45 [], .cut 39 [3109]] (by decide +kernel)

def nodeState114 : Position := ([0xffffffff, 0xffff0000ffff, 0xff00ff00ff00ff, 0xf0f0f0f0f0f0f0f, 0x3333333300000000, 0x5555555555555555, 0x5f5f5f5f5f5f5f5f], 6872316419617283935, 1085102592571150095, 6148914691236517205, 1)

def group114_0States : List Position := (readCodes 32 0xf53b53e53653f62b62762362e62662d62562c62862462062f61761e61661d61561c61461f60760e60660d60560c60460).map (stepNumber 0xffffffffffffffff nodeState114)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group114_0 : verifiedNodes 0xffffffffffffffff target 7 group114_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 4 [], .cut 43 [], .cut 43 [], .cut 29 [3076], .cut 43 [], .cut 29 [3076], .cut 24 [], .cut 43 [], .cut 56 [], .cut 43 [], .cut 43 [], .cut 29 [3076], .cut 43 [], .cut 29 [3076], .cut 30 [], .cut 43 [], .cut 45 [], .cut 65 [], .cut 43 [], .cut 43 [], .cut 43 [], .cut 29 [3076], .cut 43 [], .cut 29 [3076], .cut 87 [3109], .cut 105 [], .cut 43 [], .cut 43 [], .cut 43 [], .cut 29 [3076], .cut 43 [], .cut 43 []] (by decide +kernel)

def group114_1States : List Position := (readCodes 15 0xe64664d64564c64864464064f54e54d54c54f63b63763).map (stepNumber 0xffffffffffffffff nodeState114)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group114_1 : verifiedNodes 0xffffffffffffffff target 7 group114_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 102 [3074], .cut 43 [], .cut 43 [], .cut 43 [], .cut 29 [3076], .cut 29 [3076], .cut 43 [], .cut 45 [], .cut 43 [], .cut 43 [], .cut 43 [], .cut 43 [], .cut 29 [3076], .cut 43 [], .cut 29 [3076]] (by decide +kernel)

def nodeState115 : Position := ([0xffffffff, 0xffff0000ffff, 0xff00ff00ff00ff, 0xf0f0f0f0f0f0f0f, 0x4c4c4c4c5f5f5f5f, 0x5555555555555555], 5497853136013844319, 3689348813882916864, 6872316419617283935, 3)

def group115_0States : List Position := (readCodes 22 0xf54e54d54c54f43e43d43c43f42e42d42c42f41e41d41c41f40740e40d40540c40).map (stepNumber 0xffffffffffffffff nodeState115)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group115_0 : verifiedNodes 0xffffffffffffffff target 6 group115_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 43 [], .cut 43 [], .cut 43 [], .cut 29 [3076], .cut 22 [], .cut 43 [], .cut 43 [], .cut 43 [], .cut 43 [], .cut 43 [], .cut 43 [], .cut 43 [], .cut 43 [], .cut 43 [], .cut 43 [], .cut 43 [], .cut 43 [], .cut 43 [], .cut 43 [], .cut 29 [3076], .cut 29 [3076], .cut 43 []] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound115 : excluded 0xffffffffffffffff target 7 nodeState115 :=
  joinSelected (ps := (group115_0States ++ [])) (codes := (readCodes 80 0x86461a14500082392614500082361a61a000864926824000866823456000005927005000005823005000866927866000c7a823823000715a2b715000715823715000c7aa2b82b00015682315600070dc3370d00070d82370d000156c33156000166000905000b8d823905000b8d000b8d000166823823)) (by decide) (by decide) (by decide +kernel) (verified_append group115_0 (show verifiedNodes 0xffffffffffffffff target 6 [] from True.intro))

def group114_2States : List Position := (readCodes 6 0xf65b65765f64b64764).map (stepNumber 0xffffffffffffffff nodeState114)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group114_2 : verifiedNodes 0xffffffffffffffff target 7 group114_2States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 43 [], .cut 43 [], .cut 43 [], .cut 43 [], .cut 43 [], .cut 29 [3076]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound114 : excluded 0xffffffffffffffff target 8 nodeState114 :=
  joinSelected (ps := (group114_0States ++ (group114_1States ++ ([nodeState115] ++ (group114_2States ++ []))))) (codes := (readCodes 96 0x145000000000000000823000823000823000823000000000000000864e3a82400082361a61a000823e3a82300086461a61a00000000045600000061a61a00000500000500000000000000071500071500071500071500000000000000015600015600070d00070d00070d00070d000156000156000168000168000b8d000b8d000b8d000b8d000168000168)) (by decide) (by decide) (by decide +kernel) (verified_append group114_0 (verified_append group114_1 (verified_append (show verifiedNodes 0xffffffffffffffff target 7 [nodeState115] from ⟨nodeBound115, True.intro⟩) (verified_append group114_2 (show verifiedNodes 0xffffffffffffffff target 7 [] from True.intro)))))


end SixInput128114.RootEleven
