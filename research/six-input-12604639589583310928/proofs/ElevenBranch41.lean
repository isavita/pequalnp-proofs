import ElevenBranch40

namespace SixInput128114.RootEleven
open SynthesisBounds TableRestriction

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group123_0 : verifiedNodes 0xffffffffffffffff target 8 group123_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 112 [], .cut 112 [], .cut 4 [], .cut 50 [], .cut 60 [], .cut 62 [], .cut 2 [], .cut 59 [], .cut 60 [], .cut 36 [], .cut 2 [], .cut 3 [], .cut 60 [], .cut 7 [], .cut 89 [], .cut 111 [], .cut 60 [], .cut 3 [], .cut 113 [4], .cut 12 [], .cut 60 []] (by decide +kernel)

def nodeState124 : Position := ([0xffffffff, 0xffff0000ffff, 0xff00ff00ff00ff, 0xf0f0f0f0f0f0f0f, 0xf0f0f0f5f5f5f5f, 0x3333333333333333, 0x5555555555555555], 1085102593918590815, 1431655765, 1085102592571150095, 1)

def group124_0States : List Position := (readCodes 23 0xc50f40740e40640d40540c40440f30e30630d30c30430f20e20d20c20f10e10d10c10).map (stepNumber 0xffffffffffffffff nodeState124)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group124_0 : verifiedNodes 0xffffffffffffffff target 7 group124_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 4 [], .cut 14 [], .cut 4 [], .cut 14 [], .cut 4 [], .cut 14 [], .cut 4 [], .cut 14 [], .cut 4 [], .cut 14 [], .cut 14 [], .cut 16 [], .cut 14 [], .cut 14 [], .cut 4 [], .cut 4 [], .cut 18 [], .cut 14 [], .cut 29 [], .cut 16 [], .cut 20 [], .cut 14 [], .cut 14 []] (by decide +kernel)

def nodeState125 : Position := ([0xffffffff, 0xffff0000ffff, 0xff00ff00ff00ff, 0xf0f0f0f0f0f0f0f, 0xf0f0f0f5f5f5f5f, 0x33333333ffffffff, 0x5555555555555555], 3689348818177884159, 4294967295, 3689348814741910323, 1)

def group125_0States : List Position := (readCodes 28 0xb64a64964864b54a54954854b63863b53853b43743742642542442b51851741641541441a60960b50750).map (stepNumber 0xffffffffffffffff nodeState125)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group125_0 : verifiedNodes 0xffffffffffffffff target 6 group125_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 14 [], .cut 14 [], .cut 14 [], .cut 4 [], .cut 23 [], .cut 19 [1027], .cut 23 [], .cut 19 [1027], .cut 14 [], .cut 14 [], .cut 26 [], .cut 27 [1060], .cut 26 [], .cut 27 [1060], .cut 28 [], .cut 28 [], .cut 14 [], .cut 14 [], .cut 31 [], .cut 31 [], .cut 14 [], .cut 18 [1061], .cut 20 [1060], .cut 43 [], .cut 24 [], .cut 29 [1028], .cut 29 [1028], .cut 18 [1061]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound125 : excluded 0xffffffffffffffff target 7 nodeState125 :=
  joinSelected (ps := (group125_0States ++ [])) (codes := (readCodes 186 0x86461a61a823bb082382361a61a864bb086300061a14500092614500061a61a00092692600082382300092792700082382300092792700061a61a00592600500561a00500092604500082382300592700500582300500092792700000045645a92641a71561a71571592671545a61a45aba7823823715a2b715715823715ba7a2ba23ba7000ba7715000715715000715ba7000ba771500500545a20d00d45a00500571520d20515692615670d61a70d70d92670d15661a15600082382370dc3370d70d82370d000c33c2315600015670d00070d70d00070d15600015670d00500525a41501525a00500570d41540570dba7705156715705156ba715670d71570d16661a61a00092692600061ad16166926d16000000023)) (by decide) (by decide) (by decide +kernel) (verified_append group125_0 (show verifiedNodes 0xffffffffffffffff target 6 [] from True.intro))

def group124_1States : List Position := (readCodes 2 0xe50d50).map (stepNumber 0xffffffffffffffff nodeState124)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group124_1 : verifiedNodes 0xffffffffffffffff target 7 group124_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 14 [], .cut 14 []] (by decide +kernel)

def nodeState126 : Position := ([0xffffffff, 0xffff0000ffff, 0xff00ff00ff00ff, 0xf0f0f0f0f0f0f0f, 0xf0f0f0f5f5f5f5f, 0x3333333300000000, 0x5555555555555555], 3689348813882916864, 4294967295, 3689348814741910323, 3)

def group126_0States : List Position := (readCodes 15 0x863a53953b43743742642542442741641541441950550).map (stepNumber 0xffffffffffffffff nodeState126)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group126_0 : verifiedNodes 0xffffffffffffffff target 6 group126_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 14 [], .cut 14 [], .cut 57 [], .cut 19 [3075], .cut 57 [], .cut 19 [3075], .cut 26 [], .cut 27 [3108], .cut 26 [], .cut 27 [3108], .cut 28 [], .cut 28 [], .cut 14 [], .cut 14 [], .cut 14 []] (by decide +kernel)

def nodeState127 : Position := ([0xffffffff, 0xffff0000ffff, 0xff00ff00ff00ff, 0xf0f0f0f5f5f5f5f, 0x3333333300000000, 0x5050505050505050, 0x5555555555555555], 5787213827046133840, 1085102592571150095, 6148914691236517205, 3)

def group127_0States : List Position := (readCodes 1 0x253).map (stepNumber 0xffffffffffffffff nodeState127)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group127_0 : verifiedNodes 0xffffffffffffffff target 5 group127_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 34 [3109]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound127 : excluded 0xffffffffffffffff target 6 nodeState127 :=
  joinSelected (ps := (group127_0States ++ [])) (codes := (readCodes 33 0x4582461a82361a82300592700541641661a45600500000545645686682345600520500500d00540500501500573b005023)) (by decide) (by decide) (by decide +kernel) (verified_append group127_0 (show verifiedNodes 0xffffffffffffffff target 5 [] from True.intro))

def group126_1States : List Position := (readCodes 8 0xb64a64964864b54a54954854).map (stepNumber 0xffffffffffffffff nodeState126)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group126_1 : verifiedNodes 0xffffffffffffffff target 6 group126_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 20 [3108], .cut 14 [], .cut 14 [], .cut 18 [3109], .cut 24 [], .cut 29 [3076], .cut 29 [3076], .cut 18 [3109]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound126 : excluded 0xffffffffffffffff target 7 nodeState126 :=
  joinSelected (ps := (group126_0States ++ ([nodeState127] ++ (group126_1States ++ [])))) (codes := (readCodes 186 0x86492682482361a61a82392682386461a61a00061a14500092614500061a61a00092692600082382300092792700082382300092792700061a61a00592600500561a00500092604500582300500092792700082382300592700500000045645a92641a71561a71571592671545a61a45a715823715c7aa2b82bc7a823823715a2b715ba7000ba7715000715715000715ba7000ba771500500545a20d00d45a00500571520d20515692615670d61a70d70d92670d15661a15670d82370da7ac33833a7a82382370dc3370d15600015670d00070d70d00070d15600015670d00500525a41501525a00500570d41540570dba7705156715705156ba715670d71570d06461a61a02392602302361a61a064926f9e000000166)) (by decide) (by decide) (by decide +kernel) (verified_append group126_0 (verified_append (show verifiedNodes 0xffffffffffffffff target 6 [nodeState127] from ⟨nodeBound127, True.intro⟩) (verified_append group126_1 (show verifiedNodes 0xffffffffffffffff target 6 [] from True.intro))))


end SixInput128114.RootEleven
