import ElevenBranch72

namespace SixInput128114.RootEleven
open SynthesisBounds TableRestriction

def group0_12States : List Position := (readCodes 4 0xf54e54d54c54).map (stepNumber 0xffffffffffffffff nodeState0)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group0_12 : verifiedNodes 0xffffffffffffffff target 9 group0_12States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 116 [], .cut 122 [], .cut 123 [], .cut 114 []] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound0 : excluded 0xffffffffffffffff target 10 nodeState0 :=
  joinSelected (ps := ([nodeState1] ++ (group0_0States ++ ([nodeState36] ++ ([nodeState59] ++ (group0_1States ++ ([nodeState71] ++ (group0_2States ++ ([nodeState99] ++ (group0_3States ++ ([nodeState123] ++ (group0_4States ++ ([nodeState138] ++ ([nodeState145] ++ (group0_5States ++ ([nodeState156] ++ (group0_6States ++ ([nodeState160] ++ (group0_7States ++ ([nodeState165] ++ (group0_8States ++ ([nodeState170] ++ (group0_9States ++ ([nodeState176] ++ (group0_10States ++ ([nodeState184] ++ (group0_11States ++ ([nodeState187] ++ (group0_12States ++ []))))))))))))))))))))))))))))) (codes := (readCodes 240 0x8641451450008231c71c50008231451450008641c714700045661a41600000514500500000561a00500045614504500008782300700000592700500000582300500008792708500045a14514500071534d34500071514514500045a34d14d000797823795000715a2b715000715823715000797a2b71700071500500500045a20d00d00045a00500500071520d20500015614514500070d61a70d00070d14514500015661a15500078f82378d00070dc3370d00070d82370d00078fc3370f00070d00500500025a41501500025a00500500070d41540500070dba7705000156715705000156ba715600070d71570d0000e41451450009059269050009051451450000e4926d16000b8f000b8d000905823905000905000905000b8f8239070009050050050000a38660a30000a3005005000905866805000b0d715b05000905ba7905000905715905000b0dba790d000d1570dd05000905a7a90500090570d905000d15a7a915)) (by decide) (by decide) (by decide +kernel) (verified_append (show verifiedNodes 0xffffffffffffffff target 9 [nodeState1] from ⟨nodeBound1, True.intro⟩) (verified_append group0_0 (verified_append (show verifiedNodes 0xffffffffffffffff target 9 [nodeState36] from ⟨nodeBound36, True.intro⟩) (verified_append (show verifiedNodes 0xffffffffffffffff target 9 [nodeState59] from ⟨nodeBound59, True.intro⟩) (verified_append group0_1 (verified_append (show verifiedNodes 0xffffffffffffffff target 9 [nodeState71] from ⟨nodeBound71, True.intro⟩) (verified_append group0_2 (verified_append (show verifiedNodes 0xffffffffffffffff target 9 [nodeState99] from ⟨nodeBound99, True.intro⟩) (verified_append group0_3 (verified_append (show verifiedNodes 0xffffffffffffffff target 9 [nodeState123] from ⟨nodeBound123, True.intro⟩) (verified_append group0_4 (verified_append (show verifiedNodes 0xffffffffffffffff target 9 [nodeState138] from ⟨nodeBound138, True.intro⟩) (verified_append (show verifiedNodes 0xffffffffffffffff target 9 [nodeState145] from ⟨nodeBound145, True.intro⟩) (verified_append group0_5 (verified_append (show verifiedNodes 0xffffffffffffffff target 9 [nodeState156] from ⟨nodeBound156, True.intro⟩) (verified_append group0_6 (verified_append (show verifiedNodes 0xffffffffffffffff target 9 [nodeState160] from ⟨nodeBound160, True.intro⟩) (verified_append group0_7 (verified_append (show verifiedNodes 0xffffffffffffffff target 9 [nodeState165] from ⟨nodeBound165, True.intro⟩) (verified_append group0_8 (verified_append (show verifiedNodes 0xffffffffffffffff target 9 [nodeState170] from ⟨nodeBound170, True.intro⟩) (verified_append group0_9 (verified_append (show verifiedNodes 0xffffffffffffffff target 9 [nodeState176] from ⟨nodeBound176, True.intro⟩) (verified_append group0_10 (verified_append (show verifiedNodes 0xffffffffffffffff target 9 [nodeState184] from ⟨nodeBound184, True.intro⟩) (verified_append group0_11 (verified_append (show verifiedNodes 0xffffffffffffffff target 9 [nodeState187] from ⟨nodeBound187, True.intro⟩) (verified_append group0_12 (show verifiedNodes 0xffffffffffffffff target 9 [] from True.intro)))))))))))))))))))))))))))))

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
lemma result : LowU true 0xffffffffffffffff target 11 :=
  certifiedStarts (mask := 0x51135313550fafaf) (flip := false) (pts := points 0xaeecacecaaf05050) (states := [[0xffffffff, 0xffff0000ffff, 0xff00ff00ff00ff, 0xf0f0f0f0f0f0f0f, 0x3333333333333333, 0x5555555555555555]])
    (by decide +kernel) (by decide +kernel) ⟨nodeBound0, True.intro⟩


end SixInput128114.RootEleven
