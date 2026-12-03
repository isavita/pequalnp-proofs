import ElevenBranch4

namespace SixInput128114.RootEleven
open SynthesisBounds TableRestriction

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound18 : excluded 0xffffffffffffffff target 7 nodeState18 :=
  joinSelected (ps := (group18_0States ++ ([nodeState19] ++ (group18_1States ++ ([nodeState20] ++ (group18_2States ++ [])))))) (codes := (readCodes 198 0x61a86400086482314514582300082386414514586400086482300082382300082386400086445600045600514500500500000545614504500500000541500041541500041500500000500582300586692786686682382300592700545a14514571534d34571514514545a34d14d45a00045a71500071571500071545a00045a715823715c7aa2b82bc7a823823715a2b71571500500545a20d00d45a00500571520d20515614514500000021a00014514515600015615600015600000000000000070d15600070d156823156a7ac33833a7a823823156c3315615600500525a41541525a00500515641541525aba705a156715715156ba715625a715715064145145433000024433145145064000064064000064433000433433000b8d064000b8d000000d15)) (by decide) (by decide) (by decide +kernel) (verified_append group18_0 (verified_append (show verifiedNodes 0xffffffffffffffff target 6 [nodeState19] from ⟨nodeBound19, True.intro⟩) (verified_append group18_1 (verified_append (show verifiedNodes 0xffffffffffffffff target 6 [nodeState20] from ⟨nodeBound20, True.intro⟩) (verified_append group18_2 (show verifiedNodes 0xffffffffffffffff target 6 [] from True.intro))))))

def group16_2States : List Position := (readCodes 32 0xd51951551c51451f41e41d41c41f31e31d31c31f21e21d21c21f60e60660d60c60460f50750e50650d50550c50450f40).map (stepNumber 0xffffffffffffffff nodeState16)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group16_2 : verifiedNodes 0xffffffffffffffff target 7 group16_2States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 56 [], .cut 19 [], .cut 19 [], .cut 29 [], .cut 19 [], .cut 59 [], .cut 44 [], .cut 14 [], .cut 31 [], .cut 60 [], .cut 31 [], .cut 19 [], .cut 4 [], .cut 19 [], .cut 31 [], .cut 53 [], .cut 19 [], .cut 53 [], .cut 19 [], .cut 44 [], .cut 19 [], .cut 44 [], .cut 19 [], .cut 56 [], .cut 19 [], .cut 31 [], .cut 19 [], .cut 14 [], .cut 31 [], .cut 29 [], .cut 40 [], .cut 19 []] (by decide +kernel)

def group16_3States : List Position := (readCodes 32 0xd62c62f52752e52652d52552c52452f42e42d42c42f32e32d32c32f61e61a61661d61961c61461f51751e51a51651251).map (stepNumber 0xffffffffffffffff nodeState16)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group16_3 : verifiedNodes 0xffffffffffffffff target 7 group16_3States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 61 [], .cut 2 [], .cut 40 [], .cut 44 [], .cut 19 [], .cut 19 [], .cut 2 [], .cut 19 [], .cut 40 [], .cut 19 [], .cut 2 [], .cut 40 [], .cut 19 [], .cut 19 [], .cut 53 [], .cut 54 [], .cut 53 [], .cut 54 [], .cut 56 [], .cut 31 [], .cut 31 [], .cut 56 [], .cut 26 [], .cut 31 [], .cut 27 [], .cut 44 [], .cut 26 [], .cut 53 [], .cut 34 [], .cut 31 [], .cut 31 [], .cut 19 []] (by decide +kernel)

def group16_4States : List Position := (readCodes 12 0xe53653d53553c53453f43e43d43c43f62e62).map (stepNumber 0xffffffffffffffff nodeState16)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group16_4 : verifiedNodes 0xffffffffffffffff target 7 group16_4States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 19 [], .cut 31 [], .cut 56 [], .cut 31 [], .cut 31 [], .cut 56 [], .cut 20 [], .cut 31 [], .cut 40 [], .cut 44 [], .cut 20 [], .cut 44 []] (by decide +kernel)

def nodeState21 : Position := ([0xffffffff, 0xffff0000ffff, 0xff00ff00ff00ff, 0xf0f0f0f0f0f0f0f, 0x3333333333333333, 0x5050505050500000, 0x5555555555555555], 5787213827046113280, 1085102592571150095, 6148914691236495360, 3)

def group21_0States : List Position := (readCodes 23 0xb65765754654554454953553752652552452751a51651251951551451750650550450).map (stepNumber 0xffffffffffffffff nodeState21)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group21_0 : verifiedNodes 0xffffffffffffffff target 6 group21_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 19 [], .cut 18 [], .cut 19 [], .cut 18 [], .cut 18 [], .cut 19 [], .cut 31 [], .cut 18 [], .cut 18 [], .cut 31 [], .cut 19 [], .cut 26 [], .cut 34 [], .cut 26 [], .cut 34 [], .cut 44 [], .cut 31 [], .cut 43 [], .cut 22 [], .cut 43 [], .cut 22 [], .cut 31 [], .cut 31 []] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound21 : excluded 0xffffffffffffffff target 7 nodeState21 :=
  joinSelected (ps := (group21_0States ++ [])) (codes := (readCodes 78 0x71e8641451458231c71c58231451458641c714782300082392700092792700092782300082345661a41600514500500561a00545614504500000041545a00045a71500071571500071545a00045a15600015600000000000000070d15600070d0a30000a3d15000d15d150009050a3000905)) (by decide) (by decide) (by decide +kernel) (verified_append group21_0 (show verifiedNodes 0xffffffffffffffff target 6 [] from True.intro))

def group16_5States : List Position := (readCodes 5 0xe63d63563c63f53).map (stepNumber 0xffffffffffffffff nodeState16)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group16_5 : verifiedNodes 0xffffffffffffffff target 7 group16_5States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 31 [], .cut 31 [], .cut 40 [], .cut 19 [], .cut 19 []] (by decide +kernel)

def nodeState22 : Position := ([0xffffffff, 0xffff0000ffff, 0xff00ff00ff00ff, 0xf0f0f0f0f0f0f0f, 0x3333333333333333, 0x5050505050505050, 0x5555555555550000], 5787213827046133840, 1085102592571150095, 6148914691236517205, 3)

def group22_0States : List Position := (readCodes 14 0x765a65965565165953553a51651251951451650450).map (stepNumber 0xffffffffffffffff nodeState22)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group22_0 : verifiedNodes 0xffffffffffffffff target 6 group22_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 28 [], .cut 28 [], .cut 41 [], .cut 31 [], .cut 2 [], .cut 41 [], .cut 31 [], .cut 19 [], .cut 19 [], .cut 20 [], .cut 20 [], .cut 31 [], .cut 41 [], .cut 20 []] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound22 : excluded 0xffffffffffffffff target 7 nodeState22 :=
  joinSelected (ps := (group22_0States ++ [])) (codes := (readCodes 75 0x14500014500061a61a00000000014561a14586461a61a82369c61c82361a61a86469c69a8231451459271c71c59271451458231c714700000000545a14514571534d34571514514545a34d14d1561451450000000000001451451560001560a4145145d15000d15d151451450a40000a4)) (by decide) (by decide) (by decide +kernel) (verified_append group22_0 (show verifiedNodes 0xffffffffffffffff target 6 [] from True.intro))

def group16_6States : List Position := (readCodes 16 0xf65b65765f64e64d64c64f54754e54654d54554c54454f63).map (stepNumber 0xffffffffffffffff nodeState16)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group16_6 : verifiedNodes 0xffffffffffffffff target 7 group16_6States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 31 [], .cut 43 [], .cut 31 [], .cut 22 [], .cut 31 [], .cut 43 [], .cut 31 [], .cut 22 [], .cut 31 [], .cut 31 [], .cut 19 [], .cut 19 [], .cut 31 [], .cut 60 [], .cut 60 [], .cut 31 []] (by decide +kernel)


end SixInput128114.RootEleven
