import ElevenBranch63

namespace SixInput128114.RootEleven
open SynthesisBounds TableRestriction

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound186 : excluded 0xffffffffffffffff target 7 nodeState186 :=
  joinSelected (ps := (group186_0States ++ [])) (codes := (readCodes 44 0x61a61c61a69a61ab2e61ab2e82300082300061a00500504500700500508520d41a41a92645a45c45a45a4da71500545a70d15615670d36e16616636e000000000000)) (by decide) (by decide) (by decide +kernel) (verified_append group186_0 (show verifiedNodes 0xffffffffffffffff target 6 [] from True.intro))

def group185_2States : List Position := (readCodes 22 0xf65e65d65c65f64e64d64c64f54e54d54c54f63e63d63c63f53e53d53c53f43e43).map (stepNumber 0xffffffffffffffff nodeState185)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group185_2 : verifiedNodes 0xffffffffffffffff target 7 group185_2States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 84 [], .cut 14 [], .cut 43 [], .cut 14 [], .cut 84 [], .cut 43 [], .cut 84 [], .cut 29 [], .cut 29 [], .cut 84 [], .cut 43 [], .cut 14 [], .cut 14 [], .cut 43 [], .cut 14 [], .cut 29 [], .cut 29 [], .cut 88 [], .cut 43 [], .cut 29 [], .cut 29 [], .cut 43 []] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound185 : excluded 0xffffffffffffffff target 8 nodeState185 :=
  joinSelected (ps := (group185_0States ++ (group185_1States ++ ([nodeState186] ++ (group185_2States ++ []))))) (codes := (readCodes 244 0x86461a61a00082369c61c00082361a61a00086469c69a00086661a61a00000592600500000561a00500086692604500008782300700000592700500000582300500008792708500045a92641a00071561a71500071592671500045a61a45a000797823795000715a2b715000715823715000797a2b71700071500500500045a20d00d00045a00500500071520d20500015692615600070d61a70d00070d92670d00015661a15600078f82378d00070dc3370d00070d82370d00078fc3370f00070d00500500025a41501500025a00500500070d41540500070dba7705000156715705000156ba715600070d71570d00000061a14500000092614500000061a61a000000926926000000000000000000823823000000000000000000823823000000005005000000866456000000005005000000866866000000715715000000ba7ba7000000715715000000ba7ba700000070d70d00000015615600000070d70d000000156156000000000905)) (by decide) (by decide) (by decide +kernel) (verified_append group185_0 (verified_append group185_1 (verified_append (show verifiedNodes 0xffffffffffffffff target 7 [nodeState186] from ⟨nodeBound186, True.intro⟩) (verified_append group185_2 (show verifiedNodes 0xffffffffffffffff target 7 [] from True.intro)))))

def group184_0States : List Position := (readCodes 32 0x763f53b53e53653f62b62762362e62662d62562c62862462062f61761e61661d61561c61461f60760e60660d60560c60).map (stepNumber 0xffffffffffffffff nodeState184)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group184_0 : verifiedNodes 0xffffffffffffffff target 8 group184_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 88 [], .cut 91 [], .cut 29 [], .cut 88 [], .cut 29 [], .cut 55 [], .cut 88 [], .cut 36 [], .cut 19 [], .cut 120 [], .cut 29 [], .cut 38 [], .cut 29 [], .cut 62 [], .cut 19 [], .cut 98 [], .cut 3 [], .cut 88 [], .cut 84 [], .cut 121 [], .cut 29 [], .cut 3 [], .cut 29 [], .cut 87 [], .cut 7 [], .cut 88 [], .cut 84 [], .cut 12 [], .cut 29 [], .cut 88 [], .cut 88 [], .cut 39 []] (by decide +kernel)

def group184_1States : List Position := (readCodes 21 0xf65b65765f64b64764364e64664d64564c64864464064f54e54d54c54f63b63).map (stepNumber 0xffffffffffffffff nodeState184)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group184_1 : verifiedNodes 0xffffffffffffffff target 8 group184_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 88 [], .cut 88 [], .cut 43 [], .cut 29 [], .cut 29 [], .cut 43 [], .cut 95 [], .cut 45 [], .cut 88 [], .cut 43 [], .cut 90 [], .cut 29 [], .cut 45 [], .cut 29 [], .cut 93 [], .cut 47 [], .cut 88 [], .cut 43 [], .cut 12 [], .cut 12 [], .cut 29 []] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound184 : excluded 0xffffffffffffffff target 9 nodeState184 :=
  joinSelected (ps := ([nodeState185] ++ (group184_0States ++ (group184_1States ++ [])))) (codes := (readCodes 96 0x14500000000000000082300082300082300082300000000000000086461a61a00082369c61c00082361a61a00086469c69a00000000045600000061a61a00000500000500000000000000071500071500071500071500000000000000015600015600070d00070d00070d00070d000156000156000166000166000905000905000905000905000166000166)) (by decide) (by decide) (by decide +kernel) (verified_append (show verifiedNodes 0xffffffffffffffff target 8 [nodeState185] from ⟨nodeBound185, True.intro⟩) (verified_append group184_0 (verified_append group184_1 (show verifiedNodes 0xffffffffffffffff target 8 [] from True.intro))))

def group0_11States : List Position := (readCodes 1 0xe53).map (stepNumber 0xffffffffffffffff nodeState0)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group0_11 : verifiedNodes 0xffffffffffffffff target 9 group0_11States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 110 []] (by decide +kernel)

def nodeState187 : Position := ([0xffffffff, 0xffff0000ffff, 0xff00ff00ff00ff, 0xf0f0f0f0f0f0f0f, 0x3333333333333333, 0x5050505050505050, 0x5555555555555555], 5787213827046133840, 1085102592571150095, 6148914691236517205, 3)

def group187_0States : List Position := (readCodes 1 0x450).map (stepNumber 0xffffffffffffffff nodeState187)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group187_0 : verifiedNodes 0xffffffffffffffff target 8 group187_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 89 []] (by decide +kernel)

def nodeState188 : Position := ([0x50505050, 0xffffffff, 0xffff0000ffff, 0xff00ff00ff00ff, 0xf0f0f0f0f0f0f0f, 0x3333333333333333, 0x5050505050505050, 0x5555555555555555], 1347440720, 4294967295, 5787213827046133840, 0)

def group188_0States : List Position := (readCodes 10 0xb30a30930830b20a20920820b10710).map (stepNumber 0xffffffffffffffff nodeState188)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group188_0 : verifiedNodes 0xffffffffffffffff target 7 group188_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 31 [], .cut 69 [], .cut 31 [], .cut 19 [], .cut 19 [], .cut 40 [], .cut 84 [], .cut 82 [], .cut 82 [], .cut 84 []] (by decide +kernel)

def nodeState189 : Position := ([0xffffffff, 0xffff0000ffff, 0xff00ff00ff00ff, 0xf0f0f0f5f5f5f5f, 0x3333333333333333, 0x5050505050505050, 0x5555555555555555], 1085102593918590815, 1347440720, 1085102592571150095, 1)

def group189_0States : List Position := (readCodes 1 0x540).map (stepNumber 0xffffffffffffffff nodeState189)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group189_0 : verifiedNodes 0xffffffffffffffff target 6 group189_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 31 []] (by decide +kernel)


end SixInput128114.RootEleven
