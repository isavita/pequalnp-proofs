import ElevenBranch62

namespace SixInput128114.RootEleven
open SynthesisBounds TableRestriction

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group182_1 : verifiedNodes 0xffffffffffffffff target 7 group182_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 31 [], .cut 31 [], .cut 19 [], .cut 53 [], .cut 19 [], .cut 26 [], .cut 34 [], .cut 34 [], .cut 82 [], .cut 84 [], .cut 26 [], .cut 84 [], .cut 34 [], .cut 29 [], .cut 29 [], .cut 43 [], .cut 79 [], .cut 43 [], .cut 79 [], .cut 43 [], .cut 22 [], .cut 43 [], .cut 22 [], .cut 31 [], .cut 79 [3073], .cut 84 [], .cut 79 [3073], .cut 34 [], .cut 82 [], .cut 34 [], .cut 84 [], .cut 84 []] (by decide +kernel)

def group182_2States : List Position := (readCodes 11 0xb76776b75775b65765365a65665265965).map (stepNumber 0xffffffffffffffff nodeState182)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group182_2 : verifiedNodes 0xffffffffffffffff target 7 group182_2States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 84 [], .cut 26 [], .cut 84 [], .cut 26 [], .cut 34 [], .cut 20 [], .cut 34 [], .cut 82 [], .cut 84 [], .cut 84 [], .cut 84 []] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound182 : excluded 0xffffffffffffffff target 8 nodeState182 :=
  joinSelected (ps := (group182_0States ++ ([nodeState183] ++ (group182_1States ++ (group182_2States ++ []))))) (codes := (readCodes 93 0x61a000000145000000000000000000000000000000000000864000824823000823823000823864000863823000823a2b000a2ba2b000a2b82300082382300082392700092792700092782300082300000000545a00045a00000000000000000045a00045a15600015670d00070d70d00070d1560001560a30000a39050009059050009050a30000a3)) (by decide) (by decide) (by decide +kernel) (verified_append group182_0 (verified_append (show verifiedNodes 0xffffffffffffffff target 7 [nodeState183] from ⟨nodeBound183, True.intro⟩) (verified_append group182_1 (verified_append group182_2 (show verifiedNodes 0xffffffffffffffff target 7 [] from True.intro)))))

def group176_3States : List Position := (readCodes 15 0xf65b65765f64e64d64c64f54754e54654d54554c54454).map (stepNumber 0xffffffffffffffff nodeState176)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group176_3 : verifiedNodes 0xffffffffffffffff target 8 group176_3States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 45 [], .cut 34 [], .cut 47 [], .cut 79 [], .cut 45 [], .cut 79 [], .cut 128 [], .cut 34 [], .cut 105 [], .cut 79 [], .cut 84 [], .cut 79 [], .cut 3 [], .cut 3 [], .cut 84 []] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound176 : excluded 0xffffffffffffffff target 9 nodeState176 :=
  joinSelected (ps := (group176_0States ++ ([nodeState177] ++ (group176_1States ++ ([nodeState178] ++ (group176_2States ++ ([nodeState179] ++ ([nodeState182] ++ (group176_3States ++ []))))))))) (codes := (readCodes 120 0x34d0008641451450008231c71c50008231451450008641c7147000823000823000a2b000a2b000a2b000a2b00082300082300045600041600000514500500000500000500045614504500000500000500020d00020d00020d00020d00000500000500008782300700000592700500000582300500008792708500000000071500015600015600070d00070d00070d00070d000156000156000905000905000b0d000b0d000b0d000b0d000905000905)) (by decide) (by decide) (by decide +kernel) (verified_append group176_0 (verified_append (show verifiedNodes 0xffffffffffffffff target 8 [nodeState177] from ⟨nodeBound177, True.intro⟩) (verified_append group176_1 (verified_append (show verifiedNodes 0xffffffffffffffff target 8 [nodeState178] from ⟨nodeBound178, True.intro⟩) (verified_append group176_2 (verified_append (show verifiedNodes 0xffffffffffffffff target 8 [nodeState179] from ⟨nodeBound179, True.intro⟩) (verified_append (show verifiedNodes 0xffffffffffffffff target 8 [nodeState182] from ⟨nodeBound182, True.intro⟩) (verified_append group176_3 (show verifiedNodes 0xffffffffffffffff target 8 [] from True.intro)))))))))

def group0_10States : List Position := (readCodes 5 0xc53f43e43d43c43).map (stepNumber 0xffffffffffffffff nodeState0)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group0_10 : verifiedNodes 0xffffffffffffffff target 9 group0_10States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 132 [], .cut 93 [], .cut 126 [], .cut 95 [], .cut 39 []] (by decide +kernel)

def nodeState184 : Position := ([0xffffffff, 0xffff0000ffff, 0xff00ff00ff00ff, 0xf0f0f0f0f0f0f0f, 0x3333333333333333, 0x5555555555555555, 0x5f5f5f5f5f5f5f5f], 6872316419617283935, 1085102592571150095, 6148914691236517205, 1)

def nodeState185 : Position := ([0x5f5f5f5f, 0xffffffff, 0xffff0000ffff, 0xff00ff00ff00ff, 0xf0f0f0f0f0f0f0f, 0x3333333333333333, 0x5555555555555555], 1600085855, 4294967295, 6872316419617283935, 0)

def group185_0States : List Position := (readCodes 32 0x950550150c50850f40b40e40a40d40940c40840f30b30e30a30d30930c30830f20b20e20a20d20920c20820f10b10710).map (stepNumber 0xffffffffffffffff nodeState185)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group185_0 : verifiedNodes 0xffffffffffffffff target 7 group185_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 29 [], .cut 29 [], .cut 29 [], .cut 4 [], .cut 28 [], .cut 19 [], .cut 19 [], .cut 19 [], .cut 19 [], .cut 2 [], .cut 94 [], .cut 26 [], .cut 84 [], .cut 27 [], .cut 104 [], .cut 27 [], .cut 28 [], .cut 26 [], .cut 84 [], .cut 20 [], .cut 28 [], .cut 89 [], .cut 4 [], .cut 16 [], .cut 28 [], .cut 20 [], .cut 14 [], .cut 43 [], .cut 43 [], .cut 47 [], .cut 4 [], .cut 22 []] (by decide +kernel)

def group185_1States : List Position := (readCodes 32 0xc43f62e62d62c62f52e52d52c52f42e42d42c42f32e32d32c32f60b60e60a60d60960c60860f50b50750350e50a50d50).map (stepNumber 0xffffffffffffffff nodeState185)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group185_1 : verifiedNodes 0xffffffffffffffff target 7 group185_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 14 [], .cut 22 [], .cut 28 [], .cut 45 [], .cut 4 [], .cut 43 [], .cut 43 [], .cut 60 [], .cut 28 [], .cut 29 [], .cut 29 [], .cut 29 [], .cut 29 [], .cut 14 [], .cut 14 [], .cut 84 [], .cut 19 [], .cut 53 [], .cut 84 [], .cut 14 [], .cut 19 [], .cut 80 [], .cut 19 [], .cut 43 [], .cut 19 [], .cut 14 [], .cut 43 [], .cut 19 [], .cut 29 [], .cut 29 [], .cut 19 [], .cut 84 []] (by decide +kernel)

def nodeState186 : Position := ([0x5f5f5f5f, 0xffffffff, 0xffff0000ffff, 0xff00ff00ff00ff, 0xf0f0f0f0f0f0f0f, 0xfff0fff0fff0fff, 0x3333333333333333, 0x5555555555555555], 1152657617789587455, 71777214294589695, 1085102592571150095, 1)

def group186_0States : List Position := (readCodes 6 0x265065350250150050).map (stepNumber 0xffffffffffffffff nodeState186)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group186_0 : verifiedNodes 0xffffffffffffffff target 6 group186_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 28 [], .cut 27 [], .cut 34 [], .cut 65 [], .cut 43 [], .cut 14 []] (by decide +kernel)


end SixInput128114.RootEleven
