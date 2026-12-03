import ElevenBranch42

namespace SixInput128114.RootEleven
open SynthesisBounds TableRestriction

def nodeState132 : Position := ([0xffffffff, 0xffff0000ffff, 0xff00ff00ff00ff, 0xf0f0f0f5f5f5f5f, 0x3333333333333333, 0x5050505050505050, 0x5555555555555555], 5787213827046133840, 1085102592571150095, 6148914691236517205, 3)

def group132_0States : List Position := (readCodes 15 0xb65765a63663963463a53653253953453a50650950450).map (stepNumber 0xffffffffffffffff nodeState132)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group132_0 : verifiedNodes 0xffffffffffffffff target 6 group132_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 28 [], .cut 31 [], .cut 28 [], .cut 31 [], .cut 28 [], .cut 29 [], .cut 34 [], .cut 14 [], .cut 29 [], .cut 31 [], .cut 29 [], .cut 14 [], .cut 29 [], .cut 31 [], .cut 31 []] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound132 : excluded 0xffffffffffffffff target 7 nodeState132 :=
  joinSelected (ps := (group132_0States ++ [])) (codes := (readCodes 99 0x4586461a61a82369c61c82361a61a86469c69a82300500592708708592700500582308700745661a41600000041600061a61a4560004564560050050000000000000050054560004564d88234584569274564568234564d89274d645a00500571520d20571500500545a20d00d15600500570d41540570d0050051564150150a30050050000008050000050050a30000a3)) (by decide) (by decide) (by decide +kernel) (verified_append group132_0 (show verifiedNodes 0xffffffffffffffff target 6 [] from True.intro))

def nodeState133 : Position := ([0xffffffff, 0xffff0000ffff, 0xff00ff00ff00ff, 0xf0f0f0f0f0f0f0f, 0xf0f0f0f5f5f5f5f, 0x3333333333333333, 0x5050505050505050, 0x5555555555555555], 5787213827046133840, 1085102592571150095, 6148914691236517205, 3)

def group133_0States : List Position := (readCodes 7 0x274074364164064260160).map (stepNumber 0xffffffffffffffff nodeState133)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group133_0 : verifiedNodes 0xffffffffffffffff target 6 group133_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 14 [], .cut 69 [], .cut 28 [], .cut 29 [], .cut 18 [], .cut 31 [], .cut 29 []] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound133 : excluded 0xffffffffffffffff target 7 nodeState133 :=
  joinSelected (ps := (group133_0States ++ [])) (codes := (readCodes 33 0x92661a61c61a69a82392792782361a00061a00000000000082392782392700545a71571545a15670d70d1560a30000000a3)) (by decide) (by decide) (by decide +kernel) (verified_append group133_0 (show verifiedNodes 0xffffffffffffffff target 6 [] from True.intro))

def group124_7States : List Position := (readCodes 9 0x864f54b54e54a54d54954c54854).map (stepNumber 0xffffffffffffffff nodeState124)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group124_7 : verifiedNodes 0xffffffffffffffff target 7 group124_7States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 43 [], .cut 83 [], .cut 22 [], .cut 14 [], .cut 22 [], .cut 14 [], .cut 43 [], .cut 83 [], .cut 61 []] (by decide +kernel)

def nodeState134 : Position := ([0xffffffff, 0xffff0000ffff, 0xff00ff00ff00ff, 0x505050555555555, 0xf0f0f0f0f0f0f0f, 0xf0f0f0f5f5f5f5f, 0x3333333333333333, 0x5555555555555555], 361700865537824085, 1085102593918590815, 6148914691236517205, 0)

def group134_0States : List Position := (readCodes 5 0x375175353243043).map (stepNumber 0xffffffffffffffff nodeState134)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group134_0 : verifiedNodes 0xffffffffffffffff target 6 group134_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 31 [], .cut 28 [], .cut 29 [], .cut 14 [], .cut 18 []] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound134 : excluded 0xffffffffffffffff target 7 nodeState134 :=
  joinSelected (ps := (group134_0States ++ [])) (codes := (readCodes 28 0x86482382386400092600061a82386482386400000500000045a71571545a15670d70d1560e40a30a30e4)) (by decide) (by decide) (by decide +kernel) (verified_append group134_0 (show verifiedNodes 0xffffffffffffffff target 6 [] from True.intro))

def group124_8States : List Position := (readCodes 10 0xf65e65d65c65f64b64e64a64d64964).map (stepNumber 0xffffffffffffffff nodeState124)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group124_8 : verifiedNodes 0xffffffffffffffff target 7 group124_8States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 29 [], .cut 88 [1093], .cut 29 [], .cut 14 [], .cut 18 [], .cut 14 [], .cut 83 [], .cut 14 [], .cut 83 [], .cut 14 []] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound124 : excluded 0xffffffffffffffff target 8 nodeState124 :=
  joinSelected (ps := (group124_0States ++ ([nodeState125] ++ (group124_1States ++ ([nodeState126] ++ (group124_2States ++ ([nodeState128] ++ (group124_3States ++ ([nodeState129] ++ (group124_4States ++ ([nodeState130] ++ (group124_5States ++ ([nodeState131] ++ (group124_6States ++ ([nodeState132] ++ ([nodeState133] ++ (group124_7States ++ ([nodeState134] ++ (group124_8States ++ []))))))))))))))))))) (codes := (readCodes 324 0x86461a61a00082369c61c00082361a61a00086469c69a00000061a14500000092614500000061a61a00000092692600000082382300000092792700000082382300000092792700000061a61a00000592600500000561a00500000092604500008782300700000592700500000582300500008792708500000000045600045a92641a00071561a71500071592671500045a61a45a000797823795000715a2b715000715823715000797a2b717000ba7000ba7000715000715000715000715000ba7000ba700071500500500045a20d00d00045a00500500071520d20500015692615600070d61a70d00070d92670d00015661a15600078f82378d00070dc3370d00070d82370d00078fc3370f00015600015600070d00070d00070d00070d00015600015600070d00500500025a41501500025a00500500070d41540500070dba7705000156715705000156ba715600070d71570d0000e461a61a0000a39260a30000a361ad160000e4926d160000a30000230001668230230001660001660000a38230a30001660009050000a30009050000a30000a30001660001660001660050050000a30000a30000a30050050001660008050002ab7157150000a3ba70a30000a37157150002abba7c5a0004b370d70d0000a3a7a0a30000a370d70d0004b3a7aa5a)) (by decide) (by decide) (by decide +kernel) (verified_append group124_0 (verified_append (show verifiedNodes 0xffffffffffffffff target 7 [nodeState125] from ⟨nodeBound125, True.intro⟩) (verified_append group124_1 (verified_append (show verifiedNodes 0xffffffffffffffff target 7 [nodeState126] from ⟨nodeBound126, True.intro⟩) (verified_append group124_2 (verified_append (show verifiedNodes 0xffffffffffffffff target 7 [nodeState128] from ⟨nodeBound128, True.intro⟩) (verified_append group124_3 (verified_append (show verifiedNodes 0xffffffffffffffff target 7 [nodeState129] from ⟨nodeBound129, True.intro⟩) (verified_append group124_4 (verified_append (show verifiedNodes 0xffffffffffffffff target 7 [nodeState130] from ⟨nodeBound130, True.intro⟩) (verified_append group124_5 (verified_append (show verifiedNodes 0xffffffffffffffff target 7 [nodeState131] from ⟨nodeBound131, True.intro⟩) (verified_append group124_6 (verified_append (show verifiedNodes 0xffffffffffffffff target 7 [nodeState132] from ⟨nodeBound132, True.intro⟩) (verified_append (show verifiedNodes 0xffffffffffffffff target 7 [nodeState133] from ⟨nodeBound133, True.intro⟩) (verified_append group124_7 (verified_append (show verifiedNodes 0xffffffffffffffff target 7 [nodeState134] from ⟨nodeBound134, True.intro⟩) (verified_append group124_8 (show verifiedNodes 0xffffffffffffffff target 7 [] from True.intro)))))))))))))))))))


end SixInput128114.RootEleven
