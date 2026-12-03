import ElevenBranch0

namespace SixInput128114.RootEleven
open SynthesisBounds TableRestriction

def group6_0States : List Position := (readCodes 2 0x253250).map (stepNumber 0xffffffffffffffff nodeState6)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group6_0 : verifiedNodes 0xffffffffffffffff target 5 group6_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 28 [], .cut 29 [3076]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound6 : excluded 0xffffffffffffffff target 6 nodeState6 :=
  joinSelected (ps := (group6_0States ++ [])) (codes := (readCodes 33 0x4582461a82361a82300592700541641661a45600500000541545686682345600520500500d00540500525a005000005023)) (by decide) (by decide) (by decide +kernel) (verified_append group6_0 (show verifiedNodes 0xffffffffffffffff target 5 [] from True.intro))

def group5_1States : List Position := (readCodes 4 0xb54a54954854).map (stepNumber 0xffffffffffffffff nodeState5)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group5_1 : verifiedNodes 0xffffffffffffffff target 6 group5_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 20 [3108], .cut 14 [], .cut 14 [], .cut 18 [3109]] (by decide +kernel)

def nodeState7 : Position := ([0xffffffff, 0xffff0000ffff, 0xff00ff00ff00ff, 0x505050505055555, 0xf0f0f0f0f0f0f0f, 0x3333333300000000, 0x5555555555555555], 361700864190403925, 1085102592571211775, 6148914691236517205, 0)

def group7_0States : List Position := (readCodes 3 0x232132131).map (stepNumber 0xffffffffffffffff nodeState7)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group7_0 : verifiedNodes 0xffffffffffffffff target 5 group7_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 20 [3108], .cut 34 [3109], .cut 26 []] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound7 : excluded 0xffffffffffffffff target 6 nodeState7 :=
  joinSelected (ps := (group7_0States ++ [])) (codes := (readCodes 25 0x86471e82371e14582386482386400541500545671500000071570d70d000156b8db8d023064)) (by decide) (by decide) (by decide +kernel) (verified_append group7_0 (show verifiedNodes 0xffffffffffffffff target 5 [] from True.intro))

def group5_2States : List Position := (readCodes 2 0xa64964).map (stepNumber 0xffffffffffffffff nodeState5)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group5_2 : verifiedNodes 0xffffffffffffffff target 6 group5_2States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 29 [3076], .cut 29 [3076]] (by decide +kernel)

def nodeState8 : Position := ([0xffffffff, 0xffff0000ffff, 0xff00ff00ff00ff, 0xf0f0f0f0f0f0f0f, 0x3333333300000000, 0x5050505050500000, 0x5555555555555555], 5787213827046113280, 1085102592571211775, 6148914691236517205, 3)

def group8_0States : List Position := (readCodes 2 0x251250).map (stepNumber 0xffffffffffffffff nodeState8)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group8_0 : verifiedNodes 0xffffffffffffffff target 5 group8_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 19 [3075], .cut 18 [3109]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound8 : excluded 0xffffffffffffffff target 6 nodeState8 :=
  joinSelected (ps := (group8_0States ++ [])) (codes := (readCodes 22 0x71e82414582314582392792782341545a71571545a15600070d70d023000b8db8d)) (by decide) (by decide) (by decide +kernel) (verified_append group8_0 (show verifiedNodes 0xffffffffffffffff target 5 [] from True.intro))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound5 : excluded 0xffffffffffffffff target 7 nodeState5 :=
  joinSelected (ps := (group5_0States ++ ([nodeState6] ++ (group5_1States ++ ([nodeState7] ++ (group5_2States ++ ([nodeState8] ++ []))))))) (codes := (readCodes 186 0x86492682482314514582392682386414514500014514500071e71e00014514500071e71e00082382300092792700082382300092792700061a61a00514500500561a00500014504500582300500092792700082382300592700500000041545a14514571534d34571514514545a34d14d715823715c7aa2b82bc7a823823715a2b71571500071545a00045a45a00045a71500071571500500545a20d00d45a00500571520d20525a14514500061a21a00014514525a61a25a25a82325aa7ac33833a7a82382325ac3325a00000070d25a00070d25a00025a00000000000000500525a00025a25a00500500000040525aba705a000715715000ba7ba725a715715064145145023926023023145145064926f9e000000d15)) (by decide) (by decide) (by decide +kernel) (verified_append group5_0 (verified_append (show verifiedNodes 0xffffffffffffffff target 6 [nodeState6] from ⟨nodeBound6, True.intro⟩) (verified_append group5_1 (verified_append (show verifiedNodes 0xffffffffffffffff target 6 [nodeState7] from ⟨nodeBound7, True.intro⟩) (verified_append group5_2 (verified_append (show verifiedNodes 0xffffffffffffffff target 6 [nodeState8] from ⟨nodeBound8, True.intro⟩) (show verifiedNodes 0xffffffffffffffff target 6 [] from True.intro)))))))

def group2_2States : List Position := (readCodes 32 0xd51c51f41b41741e41641d41541c41841441041f31b31e31631d31c31831431f21e21a21d21921c21f60e60d60c60f50).map (stepNumber 0xffffffffffffffff nodeState2)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group2_2 : verifiedNodes 0xffffffffffffffff target 7 group2_2States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 14 [], .cut 4 [], .cut 14 [], .cut 4 [], .cut 14 [], .cut 15 [], .cut 35 [133, 1120], .cut 13 [], .cut 36 [], .cut 15 [], .cut 13 [], .cut 2 [], .cut 14 [], .cut 13 [], .cut 13 [], .cut 2 [], .cut 13 [], .cut 14 [], .cut 13 [], .cut 37 [], .cut 2 [], .cut 38 [], .cut 2 [], .cut 19 [], .cut 13 [], .cut 18 [], .cut 14 [], .cut 20 [], .cut 14 [], .cut 13 [], .cut 32 [], .cut 13 []] (by decide +kernel)

def group2_3States : List Position := (readCodes 32 0xc53f43b43743f62e62d62c62f52e52d52c52f42742e42642d42542c42442f32e32d32c32f61e61a61d61961c61f51e51).map (stepNumber 0xffffffffffffffff nodeState2)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group2_3 : verifiedNodes 0xffffffffffffffff target 7 group2_3States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 14 [], .cut 13 [], .cut 2 [], .cut 25 [133, 1120], .cut 13 [], .cut 36 [], .cut 2 [], .cut 13 [], .cut 13 [], .cut 15 [], .cut 15 [], .cut 13 [], .cut 26 [], .cut 11 [1091], .cut 27 [], .cut 15 [], .cut 26 [], .cut 11 [1091], .cut 27 [], .cut 15 [], .cut 32 [], .cut 14 [], .cut 14 [], .cut 32 [], .cut 11 [1091], .cut 15 [], .cut 11 [1091], .cut 15 [], .cut 16 [], .cut 16 [], .cut 16 [], .cut 13 []] (by decide +kernel)

def group2_4States : List Position := (readCodes 7 0xe63d63c63863f53e53d53).map (stepNumber 0xffffffffffffffff nodeState2)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group2_4 : verifiedNodes 0xffffffffffffffff target 7 group2_4States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 14 [], .cut 13 [], .cut 14 [], .cut 39 [133, 1120], .cut 13 [], .cut 40 [], .cut 13 []] (by decide +kernel)


end SixInput128114.RootEleven
