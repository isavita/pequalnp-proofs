import ElevenBranch50

namespace SixInput128114.RootEleven
open SynthesisBounds TableRestriction

def nodeState154 : Position := ([0xffffffff, 0xffff0000ffff, 0xff00ff00ff00ff, 0x3333333333333333, 0x5050505050505050, 0x5555555555555555, 0x5f5f5f5f0f0f0f0f], 5787213827046133840, 1085102592571150095, 6148914691236517205, 3)

def group154_0States : List Position := (readCodes 21 0xb65765565865b64764364564864b54754b63863743543742542740a40940540).map (stepNumber 0xffffffffffffffff nodeState154)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group154_0 : verifiedNodes 0xffffffffffffffff target 6 group154_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 18 [], .cut 31 [], .cut 31 [], .cut 18 [], .cut 54 [], .cut 31 [], .cut 31 [], .cut 31 [], .cut 14 [], .cut 31 [], .cut 31 [], .cut 31 [], .cut 18 [], .cut 29 [], .cut 34 [], .cut 29 [], .cut 18 [], .cut 31 [], .cut 29 [], .cut 29 [], .cut 14 []] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound154 : excluded 0xffffffffffffffff target 7 nodeState154 :=
  joinSelected (ps := (group154_0States ++ [])) (codes := (readCodes 99 0x41661a45641661a00061a000456456000000000bab456456bab0000050004560050000001450004564568234d84588234564560004d84d686461a61a82369c61c82361a61a86469c69a823000823927bab923927000827823bab82345a00045a715bab71571500071545abab45a156bab15670dfbb70d70dbab70d156fbb1560a30000a3000babbab0000000a70a3bab0a3)) (by decide) (by decide) (by decide +kernel) (verified_append group154_0 (show verifiedNodes 0xffffffffffffffff target 6 [] from True.intro))

def group153_1States : List Position := (readCodes 28 0xf65765e65665d65565c65465f64b64764364e64664d64564c64864464064f54e54d54c54f63b63763f53).map (stepNumber 0xffffffffffffffff nodeState153)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group153_1 : verifiedNodes 0xffffffffffffffff target 7 group153_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 14 [], .cut 18 [], .cut 18 [], .cut 18 [], .cut 14 [], .cut 14 [], .cut 14 [], .cut 14 [], .cut 45 [], .cut 43 [], .cut 14 [], .cut 14 [], .cut 22 [], .cut 14 [], .cut 43 [], .cut 14 [], .cut 90 [], .cut 22 [], .cut 14 [], .cut 14 [], .cut 14 [], .cut 14 [], .cut 29 [], .cut 14 [], .cut 16 [], .cut 14 [], .cut 29 [], .cut 14 []] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound153 : excluded 0xffffffffffffffff target 8 nodeState153 :=
  joinSelected (ps := (group153_0States ++ ([nodeState154] ++ (group153_1States ++ [])))) (codes := (readCodes 116 0x14500014500061a00061a00061a00061a0001450001450000000000000008230008230008230008230000000000000008641451450008231c71c50008231451450008641c714700000000000500000061a61a000bab145145000bab61a61a00000014514500071500071500045a00045a00045a00045a00071500071500070d00070d00025a00025a00025a00025a00070d00070d0001660001660000a30000a30000a3000905000166000905)) (by decide) (by decide) (by decide +kernel) (verified_append group153_0 (verified_append (show verifiedNodes 0xffffffffffffffff target 7 [nodeState154] from ⟨nodeBound154, True.intro⟩) (verified_append group153_1 (show verifiedNodes 0xffffffffffffffff target 7 [] from True.intro))))

def group145_5States : List Position := (readCodes 8 0xe63d63c63f53753e53653d53).map (stepNumber 0xffffffffffffffff nodeState145)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group145_5 : verifiedNodes 0xffffffffffffffff target 8 group145_5States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 14 [], .cut 12 [], .cut 14 [], .cut 61 [], .cut 14 [], .cut 14 [], .cut 51 [], .cut 14 []] (by decide +kernel)

def nodeState155 : Position := ([0xffffffff, 0xffff0000ffff, 0xff00ff00ff00ff, 0xf0f0f0f0f0f0f0f, 0x3333333333333333, 0x5050505050505050, 0x5555555500000000, 0x5555555555555555], 5787213827046133840, 1085102592571150095, 6148914691236517205, 3)

def group155_0States : List Position := (readCodes 32 0x965565165865465065764664564464754654554454953553752652552452751651551451750a50650250950550150450).map (stepNumber 0xffffffffffffffff nodeState155)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group155_0 : verifiedNodes 0xffffffffffffffff target 7 group155_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 31 [], .cut 14 [], .cut 24 [], .cut 31 [], .cut 89 [], .cut 14 [], .cut 31 [], .cut 24 [], .cut 31 [], .cut 19 [], .cut 2 [], .cut 19 [], .cut 84 [], .cut 54 [], .cut 84 [], .cut 31 [], .cut 29 [], .cut 29 [], .cut 43 [], .cut 31 [], .cut 43 [], .cut 31 [], .cut 43 [], .cut 22 [], .cut 43 [], .cut 22 [], .cut 18 [], .cut 31 [], .cut 24 [], .cut 12 [], .cut 31 [], .cut 31 []] (by decide +kernel)

def group155_1States : List Position := (readCodes 10 0xb76776b75775b65765365a65665265).map (stepNumber 0xffffffffffffffff nodeState155)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group155_1 : verifiedNodes 0xffffffffffffffff target 7 group155_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 16 [], .cut 31 [], .cut 31 [], .cut 20 [], .cut 20 [], .cut 24 [], .cut 31 [], .cut 31 [], .cut 31 [], .cut 31 []] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound155 : excluded 0xffffffffffffffff target 8 nodeState155 :=
  joinSelected (ps := (group155_0States ++ (group155_1States ++ []))) (codes := (readCodes 93 0xe3a00000014500000000000000000000000000000000000086461a61a82369c61c82361a61a86469c69a86400086482300082382300082386400086482300082392700092792700092782300082300000000545a00045a71500071571500071545a00045a15600015670d00070d70d00070d1560001560e40000e40000000000000000000e40000e4)) (by decide) (by decide) (by decide +kernel) (verified_append group155_0 (verified_append group155_1 (show verifiedNodes 0xffffffffffffffff target 7 [] from True.intro)))

def group145_6States : List Position := (readCodes 15 0xf65b65765f64e64d64c64f54754e54654d54554c54454).map (stepNumber 0xffffffffffffffff nodeState145)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group145_6 : verifiedNodes 0xffffffffffffffff target 8 group145_6States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 45 [], .cut 14 [], .cut 47 [], .cut 14 [], .cut 45 [], .cut 14 [], .cut 115 [], .cut 14 [], .cut 83 [], .cut 14 [], .cut 83 [], .cut 14 [], .cut 61 [], .cut 89 [], .cut 61 []] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound145 : excluded 0xffffffffffffffff target 9 nodeState145 :=
  joinSelected (ps := (group145_0States ++ ([nodeState146] ++ (group145_1States ++ ([nodeState147] ++ (group145_2States ++ ([nodeState149] ++ (group145_3States ++ ([nodeState151] ++ (group145_4States ++ ([nodeState153] ++ (group145_5States ++ ([nodeState155] ++ (group145_6States ++ [])))))))))))))) (codes := (readCodes 232 0x9260008641451450008231c71c50008231451450008641c714700086400086400082300082300082300082300086400086400045661a41600000514500500000561a005000456145045000005000005000bab000bab000bab000bab00000500000500008782300700000592700500000582300500008792708500045a14514500071534d34500071514514500045a34d14d000715000715000ba7000ba7000ba7000ba7000715000715000797823795000715a2b715000715823715000797a2b71700071500500500045a20d00d00045a00500500071520d20500015614514500070d61a70d00070d14514500015661a15500070d00070d00000000000000000000000000070d00070d00078f82378d00070dc3370d00070d82370d00078fc3370f00070d00500500025a41501500025a00500500070d41540500070dba7705000156715705000156ba715600070d71570d000000000905)) (by decide) (by decide) (by decide +kernel) (verified_append group145_0 (verified_append (show verifiedNodes 0xffffffffffffffff target 8 [nodeState146] from ⟨nodeBound146, True.intro⟩) (verified_append group145_1 (verified_append (show verifiedNodes 0xffffffffffffffff target 8 [nodeState147] from ⟨nodeBound147, True.intro⟩) (verified_append group145_2 (verified_append (show verifiedNodes 0xffffffffffffffff target 8 [nodeState149] from ⟨nodeBound149, True.intro⟩) (verified_append group145_3 (verified_append (show verifiedNodes 0xffffffffffffffff target 8 [nodeState151] from ⟨nodeBound151, True.intro⟩) (verified_append group145_4 (verified_append (show verifiedNodes 0xffffffffffffffff target 8 [nodeState153] from ⟨nodeBound153, True.intro⟩) (verified_append group145_5 (verified_append (show verifiedNodes 0xffffffffffffffff target 8 [nodeState155] from ⟨nodeBound155, True.intro⟩) (verified_append group145_6 (show verifiedNodes 0xffffffffffffffff target 8 [] from True.intro))))))))))))))


end SixInput128114.RootEleven
