import ElevenBranch16

namespace SixInput128114.RootEleven
open SynthesisBounds TableRestriction

def group56_1States : List Position := (readCodes 13 0x943c43843f32732e32632d32532c32432f31731).map (stepNumber 0xffffffffffffffff nodeState56)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group56_1 : verifiedNodes 0xffffffffffffffff target 7 group56_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 19 [], .cut 31 [], .cut 26 [], .cut 31 [], .cut 27 [], .cut 54 [], .cut 26 [], .cut 65 [], .cut 34 [], .cut 31 [], .cut 20 [], .cut 31 [], .cut 89 []] (by decide +kernel)

def nodeState58 : Position := ([0xffffffff, 0xffff0000ffff, 0xff00ff00ff00ff, 0x505050555555555, 0xf0f0f0f0f0f0f0f, 0xf0f0f0f5f5f5f5f, 0x3333333333333333, 0x5555555555555555], 1085102593918590815, 361700865537824085, 1085102592571150095, 1)

def group58_0States : List Position := (readCodes 5 0x375175374353243).map (stepNumber 0xffffffffffffffff nodeState58)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group58_0 : verifiedNodes 0xffffffffffffffff target 6 group58_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 28 [], .cut 29 [], .cut 31 [], .cut 14 [], .cut 18 []] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound58 : excluded 0xffffffffffffffff target 7 nodeState58 :=
  joinSelected (ps := (group58_0States ++ [])) (codes := (readCodes 40 0x86482382386400092600082392782392700000500592600700500508545661a823864823864000005000ba7715715ba715670d70d1561660a30a3166)) (by decide) (by decide) (by decide +kernel) (verified_append group58_0 (show verifiedNodes 0xffffffffffffffff target 6 [] from True.intro))

def group56_2States : List Position := (readCodes 19 0xf65e65d65c65f63b63763f53b53e53a53d53953c53853f43b43e43a43).map (stepNumber 0xffffffffffffffff nodeState56)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group56_2 : verifiedNodes 0xffffffffffffffff target 7 group56_2States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 16 [], .cut 31 [], .cut 29 [], .cut 14 [], .cut 43 [], .cut 31 [], .cut 22 [], .cut 31 [], .cut 22 [], .cut 31 [], .cut 43 [], .cut 31 [], .cut 18 [], .cut 18 [], .cut 18 [], .cut 31 [], .cut 31 [], .cut 31 [], .cut 31 []] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound56 : excluded 0xffffffffffffffff target 8 nodeState56 :=
  joinSelected (ps := (group56_0States ++ ([nodeState57] ++ (group56_1States ++ ([nodeState58] ++ (group56_2States ++ [])))))) (codes := (readCodes 100 0x864926864000823bb0823000823926823000864bb086400000000014500000082382300000086486400000082382300000086486400000000500500000045645600000000500500000045645600045a00045a00071500071500071500071500045a00045a00015600015600070d00070d00070d00070d0001560001560000e40009050000a30009050000a30000a30000e40000e4)) (by decide) (by decide) (by decide +kernel) (verified_append group56_0 (verified_append (show verifiedNodes 0xffffffffffffffff target 7 [nodeState57] from ⟨nodeBound57, True.intro⟩) (verified_append group56_1 (verified_append (show verifiedNodes 0xffffffffffffffff target 7 [nodeState58] from ⟨nodeBound58, True.intro⟩) (verified_append group56_2 (show verifiedNodes 0xffffffffffffffff target 7 [] from True.intro))))))

def group36_9States : List Position := (readCodes 11 0xf65e65d65c65f64b64e64a64d64964c64).map (stepNumber 0xffffffffffffffff nodeState36)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group36_9 : verifiedNodes 0xffffffffffffffff target 8 group36_9States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 37 [], .cut 91 [], .cut 18 [], .cut 51 [], .cut 37 [], .cut 61 [], .cut 18 [], .cut 83 [], .cut 14 [], .cut 83 [], .cut 14 []] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound36 : excluded 0xffffffffffffffff target 9 nodeState36 :=
  joinSelected (ps := (group36_0States ++ ([nodeState37] ++ (group36_1States ++ ([nodeState41] ++ (group36_2States ++ ([nodeState43] ++ (group36_3States ++ ([nodeState45] ++ (group36_4States ++ ([nodeState49] ++ (group36_5States ++ ([nodeState50] ++ (group36_6States ++ ([nodeState51] ++ (group36_7States ++ ([nodeState54] ++ (group36_8States ++ ([nodeState56] ++ (group36_9States ++ [])))))))))))))))))))) (codes := (readCodes 272 0x8641451450008231c71c50008231451450008641c714700000014514500000092692600000014514500000092692600000082382300000092792700000082382300000092792700045661a41600000514500500000561a00500045614504500008782300700000592700500000582300500008792708500000000086600045a14514500071534d34500071514514500045a34d14d000797823795000715a2b715000715823715000797a2b717000ba7000ba7000715000715000715000715000ba7000ba700071500500500045a20d00d00045a00500500071520d20500015614514500070d61a70d00070d14514500015661a15500078f82378d00070dc3370d00070d82370d00078fc3370f00000000000000070d00070d00070d00070d00000000000000070d00500500025a41501500025a00500500070d41540500070dba7705000156715705000156ba715600070d71570d0000e41451450000a39260a30000a31451450000e4926e1a0000a30000230000008230230000000000000000a38230a30000000009050000000050050000a30000a3)) (by decide) (by decide) (by decide +kernel) (verified_append group36_0 (verified_append (show verifiedNodes 0xffffffffffffffff target 8 [nodeState37] from ⟨nodeBound37, True.intro⟩) (verified_append group36_1 (verified_append (show verifiedNodes 0xffffffffffffffff target 8 [nodeState41] from ⟨nodeBound41, True.intro⟩) (verified_append group36_2 (verified_append (show verifiedNodes 0xffffffffffffffff target 8 [nodeState43] from ⟨nodeBound43, True.intro⟩) (verified_append group36_3 (verified_append (show verifiedNodes 0xffffffffffffffff target 8 [nodeState45] from ⟨nodeBound45, True.intro⟩) (verified_append group36_4 (verified_append (show verifiedNodes 0xffffffffffffffff target 8 [nodeState49] from ⟨nodeBound49, True.intro⟩) (verified_append group36_5 (verified_append (show verifiedNodes 0xffffffffffffffff target 8 [nodeState50] from ⟨nodeBound50, True.intro⟩) (verified_append group36_6 (verified_append (show verifiedNodes 0xffffffffffffffff target 8 [nodeState51] from ⟨nodeBound51, True.intro⟩) (verified_append group36_7 (verified_append (show verifiedNodes 0xffffffffffffffff target 8 [nodeState54] from ⟨nodeBound54, True.intro⟩) (verified_append group36_8 (verified_append (show verifiedNodes 0xffffffffffffffff target 8 [nodeState56] from ⟨nodeBound56, True.intro⟩) (verified_append group36_9 (show verifiedNodes 0xffffffffffffffff target 8 [] from True.intro))))))))))))))))))))

def nodeState59 : Position := ([0xf0f0f0f0, 0xffffffff, 0xffff0000ffff, 0xff00ff00ff00ff, 0xf0f0f0f0f0f0f0f, 0x3333333333333333, 0x5555555555555555], 4042322160, 4294967295, 1085102592571150095, 2)

def group59_0States : List Position := (readCodes 25 0x150c50850d40940540f30b30e30a30d30930c30830f20b20e20a20d20920c20820f10b10710).map (stepNumber 0xffffffffffffffff nodeState59)


end SixInput128114.RootEleven
