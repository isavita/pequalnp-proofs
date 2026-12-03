import ElevenBranch32

namespace SixInput128114.RootEleven
open SynthesisBounds TableRestriction

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group99_0 : verifiedNodes 0xffffffffffffffff target 8 group99_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 107 [], .cut 103 [], .cut 55 []] (by decide +kernel)

def nodeState100 : Position := ([0x55555555, 0xffffffff, 0xffff0000ffff, 0xff00ff00ff00ff, 0xf0f0f0f0f0f0f0f, 0x3333333300000000, 0x5555555555555555], 1431655765, 4294967295, 6148914691236517205, 0)

def group100_0States : List Position := (readCodes 21 0xc40840f30b30e30a30d30930c30830f20b20e20a20d20920c20820f10b10710).map (stepNumber 0xffffffffffffffff nodeState100)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group100_0 : verifiedNodes 0xffffffffffffffff target 7 group100_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 43 [], .cut 43 [], .cut 43 [], .cut 4 [], .cut 28 [], .cut 30 [], .cut 56 [], .cut 30 [], .cut 28 [], .cut 2 [], .cut 94 [], .cut 65 [], .cut 28 [], .cut 7 [3108], .cut 104 [], .cut 4 [], .cut 28 [], .cut 65 [], .cut 65 [], .cut 33 [], .cut 28 []] (by decide +kernel)

def nodeState101 : Position := ([0xffffffff, 0xffff0000ffff, 0xff00ff00ff00ff, 0xf0f0f0f0f0f0f0f, 0xf0f0f0f5f5f5f5f, 0x3333333300000000, 0x5555555555555555], 1085102593918590815, 1431655765, 1085102592571150095, 1)

def group101_0States : List Position := (readCodes 21 0x863a53953b43743742642542442741641541441950550740640540440630430).map (stepNumber 0xffffffffffffffff nodeState101)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group101_0 : verifiedNodes 0xffffffffffffffff target 6 group101_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 28 [], .cut 28 [], .cut 43 [], .cut 18 [3109], .cut 29 [3076], .cut 20 [3108], .cut 14 [], .cut 14 [], .cut 57 [], .cut 19 [3075], .cut 57 [], .cut 19 [3075], .cut 26 [], .cut 27 [3108], .cut 26 [], .cut 27 [3108], .cut 28 [], .cut 28 [], .cut 14 [], .cut 14 [], .cut 14 []] (by decide +kernel)

def nodeState102 : Position := ([0xffffffff, 0xffff0000ffff, 0xff00ff00ff00ff, 0xf0f0f0f5f5f5f5f, 0x3333333300000000, 0x5050505050505050, 0x5555555555555555], 5787213827046133840, 1085102592571150095, 6148914691236517205, 3)

def group102_0States : List Position := (readCodes 1 0x253).map (stepNumber 0xffffffffffffffff nodeState102)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group102_0 : verifiedNodes 0xffffffffffffffff target 5 group102_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 34 [3109]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound102 : excluded 0xffffffffffffffff target 6 nodeState102 :=
  joinSelected (ps := (group102_0States ++ [])) (codes := (readCodes 33 0x4582461a82361a82300592700541641661a45600500000545645686682345600520500500d00540500501500573b005023)) (by decide) (by decide) (by decide +kernel) (verified_append group102_0 (show verifiedNodes 0xffffffffffffffff target 5 [] from True.intro))

def group101_1States : List Position := (readCodes 8 0xb64a64964864b54a54954854).map (stepNumber 0xffffffffffffffff nodeState101)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group101_1 : verifiedNodes 0xffffffffffffffff target 6 group101_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 20 [3108], .cut 14 [], .cut 14 [], .cut 18 [3109], .cut 24 [], .cut 29 [3076], .cut 29 [3076], .cut 18 [3109]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound101 : excluded 0xffffffffffffffff target 7 nodeState101 :=
  joinSelected (ps := (group101_0States ++ ([nodeState102] ++ (group101_1States ++ [])))) (codes := (readCodes 234 0x86492682482361a61a82392682386461a61a00061a14500092614500061a61a00092692600082382300092792700082382300092792700061a61a00592600500561a00500092604500582300500092792700082382300592700500000045645a92641a71561a71571592671545a61a45a715823715c7aa2b82bc7a823823715a2b715ba7000ba7715000715715000715ba7000ba771500500545a20d00d45a00500571520d20515692615670d61a70d70d92670d15661a15670d82370da7ac33833a7a82382370dc3370d15600015670d00070d70d00070d15600015670d00500525a41501525a00500570d41540570dba7705156715705156ba715670d71570d06461a61a02392602302361a61a064926f9e000000166168000b8d023000b8d02300002316800016816800500502300002302300500516800016822b715715023ba702302371571522bba722343370d70d023a7a02302370d70d433a7a423)) (by decide) (by decide) (by decide +kernel) (verified_append group101_0 (verified_append (show verifiedNodes 0xffffffffffffffff target 6 [nodeState102] from ⟨nodeBound102, True.intro⟩) (verified_append group101_1 (show verifiedNodes 0xffffffffffffffff target 6 [] from True.intro))))

def group100_1States : List Position := (readCodes 5 0xf40b40e40a40d40).map (stepNumber 0xffffffffffffffff nodeState100)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group100_1 : verifiedNodes 0xffffffffffffffff target 7 group100_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 4 [], .cut 4 [], .cut 28 [], .cut 33 [], .cut 14 []] (by decide +kernel)

def nodeState103 : Position := ([0xffffffff, 0xffff0000ffff, 0xff00ff00ff00ff, 0xf0f0f0f0f0f0f0f, 0x3333333355555555, 0x5555555555555555], 3689348815314572629, 1431655765, 3689348813882916864, 1)

def group103_0States : List Position := (readCodes 32 0xf31e31d31c31f21e21d21c21f50750e50d50550c50f40740e40d40540c40f30e30d30c30f20e20d20c20f10e10d10c10).map (stepNumber 0xffffffffffffffff nodeState103)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group103_0 : verifiedNodes 0xffffffffffffffff target 6 group103_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 28 [], .cut 19 [1027], .cut 19 [1027], .cut 24 [], .cut 84 [1027], .cut 24 [], .cut 28 [], .cut 84 [1027], .cut 28 [], .cut 24 [], .cut 28 [], .cut 24 [], .cut 28 [], .cut 22 [], .cut 24 [], .cut 29 [1028], .cut 43 [], .cut 43 [], .cut 28 [], .cut 24 [], .cut 29 [1028], .cut 29 [1028], .cut 24 [], .cut 24 [], .cut 84 [1027], .cut 19 [1027], .cut 53 [1026], .cut 84 [1027], .cut 14 [], .cut 19 [1027], .cut 80 [], .cut 19 [1027]] (by decide +kernel)

def group103_1States : List Position := (readCodes 21 0xc43f52e52d52c52f42e42d42c42f32e32d32c32f51e51d51c51f41e41d41c41).map (stepNumber 0xffffffffffffffff nodeState103)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group103_1 : verifiedNodes 0xffffffffffffffff target 6 group103_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 80 [], .cut 19 [1027], .cut 80 [], .cut 19 [1027], .cut 19 [1027], .cut 29 [1028], .cut 29 [1028], .cut 19 [1027], .cut 84 [1027], .cut 66 [3], .cut 84 [1027], .cut 14 [], .cut 84 [1027], .cut 66 [3], .cut 84 [1027], .cut 66 [3], .cut 84 [1027], .cut 29 [1028], .cut 29 [1028], .cut 84 [1027], .cut 14 []] (by decide +kernel)


end SixInput128114.RootEleven
