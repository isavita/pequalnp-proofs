import ElevenRootInputs

namespace SixInput128114.RootEleven
open SynthesisBounds TableRestriction

def nodeState0 : Position := ([0xffffffff, 0xffff0000ffff, 0xff00ff00ff00ff, 0xf0f0f0f0f0f0f0f, 0x3333333333333333, 0x5555555555555555], 0, 0, 0, 0)

def nodeState1 : Position := ([0xffff, 0xffffffff, 0xffff0000ffff, 0xff00ff00ff00ff, 0xf0f0f0f0f0f0f0f, 0x3333333333333333, 0x5555555555555555], 65535, 4294967295, 281470681808895, 0)

def group1_0States : List Position := (readCodes 20 0xc40840f30b30730330e30a30d30930530130c30830f20b20720f10b10710).map (stepNumber 0xffffffffffffffff nodeState1)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group1_0 : verifiedNodes 0xffffffffffffffff target 8 group1_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 0 [], .cut 0 [], .cut 0 [], .cut 1 [], .cut 1 [], .cut 2 [], .cut 3 [], .cut 4 [], .cut 5 [], .cut 6 [], .cut 7 [], .cut 8 [], .cut 9 [], .cut 4 [], .cut 10 [], .cut 6 [], .cut 3 [], .cut 11 [], .cut 12 [], .cut 4 []] (by decide +kernel)

def nodeState2 : Position := ([0xffffffff, 0xffff0000ffff, 0xff00ff00ff00ff, 0xf0f0f0f0f0f0f0f, 0xf0f0f0f0f0fffff, 0x3333333333333333, 0x5555555555555555], 1085102592571211775, 65535, 1085102592571150095, 1)

def group2_0States : List Position := (readCodes 23 0xc50f40740e40640d40540c40440f30e30630d30c30430f20e20d20c20f10e10d10c10).map (stepNumber 0xffffffffffffffff nodeState2)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group2_0 : verifiedNodes 0xffffffffffffffff target 7 group2_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 4 [], .cut 13 [], .cut 13 [], .cut 14 [], .cut 4 [], .cut 14 [], .cut 15 [], .cut 14 [], .cut 4 [], .cut 13 [], .cut 14 [], .cut 16 [], .cut 14 [], .cut 13 [], .cut 17 [], .cut 4 [], .cut 18 [], .cut 14 [], .cut 19 [], .cut 13 [], .cut 20 [], .cut 13 [], .cut 14 []] (by decide +kernel)

def nodeState3 : Position := ([0xffffffff, 0xffff0000ffff, 0xff00ff00ff00ff, 0xf0f0f0f0f0f0f0f, 0xf0f0f0f0f0fffff, 0x33333333ffffffff, 0x5555555555555555], 3689348818177884159, 4294967295, 3689348814741910323, 1)

def group3_0States : List Position := (readCodes 30 0x863b53853b43743742642542442a61961b51851b41741641541841441041b31631831431a21921b60860b50750).map (stepNumber 0xffffffffffffffff nodeState3)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group3_0 : verifiedNodes 0xffffffffffffffff target 6 group3_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 14 [], .cut 14 [], .cut 4 [], .cut 14 [], .cut 21 [34], .cut 21 [34], .cut 14 [], .cut 22 [67], .cut 23 [], .cut 22 [67], .cut 24 [], .cut 24 [], .cut 14 [], .cut 22 [], .cut 18 [1061], .cut 20 [1060], .cut 22 [67], .cut 14 [], .cut 14 [], .cut 25 [133, 1120, 1127], .cut 2 [], .cut 26 [], .cut 27 [1060], .cut 26 [], .cut 27 [1060], .cut 28 [], .cut 28 [], .cut 14 [], .cut 14 [], .cut 14 []] (by decide +kernel)

def nodeState4 : Position := ([0xffffffff, 0xffff0000ffff, 0xff00ff00ff00ff, 0xf0f0f0f0f0fffff, 0x33333333ffffffff, 0x5050505050505050, 0x5555555555555555], 5787213827046133840, 1085102592571150095, 6148914691236517205, 3)

def group4_0States : List Position := (readCodes 2 0x253050).map (stepNumber 0xffffffffffffffff nodeState4)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group4_0 : verifiedNodes 0xffffffffffffffff target 5 group4_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 28 [], .cut 29 [1028]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound4 : excluded 0xffffffffffffffff target 6 nodeState4 :=
  joinSelected (ps := (group4_0States ++ [])) (codes := (readCodes 33 0x4561a82361a86300592700582341641661a45600500000541582345645692700520500500d00540500525a005805005000)) (by decide) (by decide) (by decide +kernel) (verified_append group4_0 (show verifiedNodes 0xffffffffffffffff target 5 [] from True.intro))

def group3_1States : List Position := (readCodes 8 0xb64a64964864b54a54954854).map (stepNumber 0xffffffffffffffff nodeState3)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group3_1 : verifiedNodes 0xffffffffffffffff target 6 group3_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 14 [], .cut 18 [1061], .cut 20 [1060], .cut 30 [], .cut 31 [], .cut 29 [1028], .cut 29 [1028], .cut 31 []] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound3 : excluded 0xffffffffffffffff target 7 nodeState3 :=
  joinSelected (ps := (group3_0States ++ ([nodeState4] ++ (group3_1States ++ [])))) (codes := (readCodes 186 0x864145145823bb0823823145145864bb086300014514500071e71e00014514500071e71e00082382300092792700082382300092792700061a61a00514500500561a00500014504500082382300592700500582300500092792700000041545a14514571534d34571514514545a34d14dba7823823715a2b715715823715ba7a2ba2371500071545a00045a45a00045a71500071571500500545a20d00d45a00500571520d20525a14514500061a21a00014514525a61a25a00082382325ac3325a25a82325a000c33c2300000070d25a00070d25a00025a00000000000000500525a00025a25a00500500000040525aba705a000715715000ba7ba725a715715000145145d15926d15d15145145000926d16000000023)) (by decide) (by decide) (by decide +kernel) (verified_append group3_0 (verified_append (show verifiedNodes 0xffffffffffffffff target 6 [nodeState4] from ⟨nodeBound4, True.intro⟩) (verified_append group3_1 (show verifiedNodes 0xffffffffffffffff target 6 [] from True.intro))))

def group2_1States : List Position := (readCodes 2 0xe50d50).map (stepNumber 0xffffffffffffffff nodeState2)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group2_1 : verifiedNodes 0xffffffffffffffff target 7 group2_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 14 [], .cut 14 []] (by decide +kernel)

def nodeState5 : Position := ([0xffffffff, 0xffff0000ffff, 0xff00ff00ff00ff, 0xf0f0f0f0f0f0f0f, 0xf0f0f0f0f0fffff, 0x3333333300000000, 0x5555555555555555], 3689348813882916864, 4294967295, 3689348814741910323, 3)

def group5_0States : List Position := (readCodes 26 0x863a53953b43743742642542442a61961b41741641541841441041b31631831431a21921950550).map (stepNumber 0xffffffffffffffff nodeState5)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group5_0 : verifiedNodes 0xffffffffffffffff target 6 group5_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 14 [], .cut 14 [], .cut 32 [], .cut 2 [], .cut 14 [], .cut 33 [67], .cut 32 [], .cut 33 [67], .cut 24 [], .cut 24 [], .cut 14 [], .cut 19 [3075], .cut 18 [3109], .cut 20 [3108], .cut 33 [67], .cut 32 [], .cut 2 [], .cut 26 [], .cut 27 [3108], .cut 26 [], .cut 27 [3108], .cut 28 [], .cut 28 [], .cut 14 [], .cut 14 [], .cut 14 []] (by decide +kernel)

def nodeState6 : Position := ([0xffffffff, 0xffff0000ffff, 0xff00ff00ff00ff, 0xf0f0f0f0f0fffff, 0x3333333300000000, 0x5050505050505050, 0x5555555555555555], 5787213827046133840, 1085102592571150095, 6148914691236517205, 3)


end SixInput128114.RootEleven
