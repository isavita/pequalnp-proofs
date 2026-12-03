import ElevenBranch71

namespace SixInput128114.RootEleven
open SynthesisBounds TableRestriction

def nodeState213 : Position := ([0xffffffff, 0xffff0000ffff, 0xff00ff00ff00ff, 0xf0f0f0f0f0f0f0f, 0x3333333333333333, 0x5050505050505050, 0x50ff50ff50ff50ff, 0x5555555555555555], 5836472699601244415, 71777214294589695, 5787213827046133840, 1)

def group213_0States : List Position := (readCodes 32 0x654554454a73673973473763663563463953553b72772372572872b62762b52752352652761661561461760660560460).map (stepNumber 0xffffffffffffffff nodeState213)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group213_0 : verifiedNodes 0xffffffffffffffff target 7 group213_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 76 [3074], .cut 82 [], .cut 82 [], .cut 14 [], .cut 15 [], .cut 19 [], .cut 82 [], .cut 19 [], .cut 84 [], .cut 34 [], .cut 34 [], .cut 82 [], .cut 82 [], .cut 82 [], .cut 31 [], .cut 27 [3074], .cut 82 [], .cut 27 [3074], .cut 82 [], .cut 84 [], .cut 84 [], .cut 20 [], .cut 29 [], .cut 20 [], .cut 82 [], .cut 82 [], .cut 84 [], .cut 82 [], .cut 84 [], .cut 21 [], .cut 79 [], .cut 21 []] (by decide +kernel)

def group213_1States : List Position := (readCodes 18 0xb76776376a76976576176876b75775b65765365764664564464754).map (stepNumber 0xffffffffffffffff nodeState213)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group213_1 : verifiedNodes 0xffffffffffffffff target 7 group213_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 79 [], .cut 43 [], .cut 22 [], .cut 43 [], .cut 22 [], .cut 26 [], .cut 84 [], .cut 84 [], .cut 82 [], .cut 82 [], .cut 31 [], .cut 82 [], .cut 27 [3074], .cut 29 [], .cut 29 [], .cut 20 [], .cut 27 [3074], .cut 20 []] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound213 : excluded 0xffffffffffffffff target 8 nodeState213 :=
  joinSelected (ps := (group213_0States ++ (group213_1States ++ []))) (codes := (readCodes 135 0x61a61a00000000000061a61a00000014500000000086461a61a82369c61c82361a61a86469c69aa2b000a2b823000823823000823a2b000a2b82300082392700092792700092782300082300000041600061a61a456000456a6e000a6e456000456456000456a6e000a6e0000000054d88234584569274564568234564d89274d600000000071561a71571500071500061a61a00000045a00000000071500071525a00025a70d00070d70d00070d25a00025a2ab0002ab9050009059050009052ab0002ab)) (by decide) (by decide) (by decide +kernel) (verified_append group213_0 (verified_append group213_1 (show verifiedNodes 0xffffffffffffffff target 7 [] from True.intro)))

def group187_6States : List Position := (readCodes 3 0x752e52652).map (stepNumber 0xffffffffffffffff nodeState187)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group187_6 : verifiedNodes 0xffffffffffffffff target 8 group187_6States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 3 [], .cut 113 [3074], .cut 111 []] (by decide +kernel)

def nodeState214 : Position := ([0xffffffff, 0xffff0000ffff, 0xff00ff00ff00ff, 0xf0f0f0f0f0f0f0f, 0x3333333333333333, 0x5000500050005000, 0x5050505050505050, 0x5555555555555555], 5764695485306654720, 71777214294589695, 5787213827046133840, 3)

def group214_0States : List Position := (readCodes 32 0x754a54654254954554154454a73673973473963563953553153772a72972572172952552751651551451750650550450).map (stepNumber 0xffffffffffffffff nodeState214)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group214_0 : verifiedNodes 0xffffffffffffffff target 7 group214_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 82 [], .cut 14 [], .cut 76 [3074], .cut 82 [], .cut 82 [], .cut 19 [], .cut 15 [], .cut 19 [], .cut 82 [], .cut 82 [], .cut 82 [], .cut 27 [3074], .cut 82 [], .cut 31 [], .cut 34 [2112], .cut 84 [], .cut 84 [], .cut 84 [], .cut 84 [], .cut 84 [], .cut 82 [], .cut 84 [], .cut 82 [], .cut 84 [], .cut 43 [], .cut 12 [], .cut 22 [], .cut 82 [], .cut 127 [3074], .cut 43 [], .cut 82 [], .cut 22 []] (by decide +kernel)

def group214_1States : List Position := (readCodes 12 0xb76776b75775375b65765365764664564464).map (stepNumber 0xffffffffffffffff nodeState214)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group214_1 : verifiedNodes 0xffffffffffffffff target 7 group214_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 31 [], .cut 79 [], .cut 31 [], .cut 79 [], .cut 26 [], .cut 84 [], .cut 84 [], .cut 85 [], .cut 82 [], .cut 31 [], .cut 82 [], .cut 82 []] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound214 : excluded 0xffffffffffffffff target 8 nodeState214 :=
  joinSelected (ps := (group214_0States ++ (group214_1States ++ []))) (codes := (readCodes 111 0x14500000000000000000086461a61a82369c61c82361a61a86469c69a82300082392700092792700092782300082382300082300000000000000000082300082300000041600061a61a4560004560000000050000000004d88234584569274564568234564d89274d645a00041a00061a41a00000000045a61a45a00000071515600015670d00070d70d00070d156000156905000905b0d000b0db0d000b0d905000905)) (by decide) (by decide) (by decide +kernel) (verified_append group214_0 (verified_append group214_1 (show verifiedNodes 0xffffffffffffffff target 7 [] from True.intro)))

def group187_7States : List Position := (readCodes 18 0xf65b65765f64e64d64c64f54754e54654d54554c54454d53953553).map (stepNumber 0xffffffffffffffff nodeState187)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group187_7 : verifiedNodes 0xffffffffffffffff target 8 group187_7States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 88 [], .cut 88 [], .cut 88 [], .cut 45 [], .cut 95 [3074], .cut 47 [], .cut 12 [], .cut 45 [], .cut 103 [3073], .cut 90 [], .cut 12 [], .cut 116 [3074], .cut 12 [], .cut 123 [3074], .cut 12 [], .cut 12 [], .cut 12 [], .cut 12 []] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound187 : excluded 0xffffffffffffffff target 9 nodeState187 :=
  joinSelected (ps := (group187_0States ++ ([nodeState188] ++ (group187_1States ++ ([nodeState194] ++ ([nodeState198] ++ ([nodeState201] ++ (group187_2States ++ ([nodeState206] ++ (group187_3States ++ ([nodeState209] ++ (group187_4States ++ ([nodeState211] ++ (group187_5States ++ ([nodeState213] ++ (group187_6States ++ ([nodeState214] ++ (group187_7States ++ [])))))))))))))))))) (codes := (readCodes 88 0x14500086461a61a00082369c61c00082361a61a00086469c69a00082300082300092700092700092700092700082300082300000000000500045a00045a00071500071500071500071500045a00045a00015600015600070d00070d00070d00070d0001560001560000a30000a30009050009050009050009050000a30000a3)) (by decide) (by decide) (by decide +kernel) (verified_append group187_0 (verified_append (show verifiedNodes 0xffffffffffffffff target 8 [nodeState188] from ⟨nodeBound188, True.intro⟩) (verified_append group187_1 (verified_append (show verifiedNodes 0xffffffffffffffff target 8 [nodeState194] from ⟨nodeBound194, True.intro⟩) (verified_append (show verifiedNodes 0xffffffffffffffff target 8 [nodeState198] from ⟨nodeBound198, True.intro⟩) (verified_append (show verifiedNodes 0xffffffffffffffff target 8 [nodeState201] from ⟨nodeBound201, True.intro⟩) (verified_append group187_2 (verified_append (show verifiedNodes 0xffffffffffffffff target 8 [nodeState206] from ⟨nodeBound206, True.intro⟩) (verified_append group187_3 (verified_append (show verifiedNodes 0xffffffffffffffff target 8 [nodeState209] from ⟨nodeBound209, True.intro⟩) (verified_append group187_4 (verified_append (show verifiedNodes 0xffffffffffffffff target 8 [nodeState211] from ⟨nodeBound211, True.intro⟩) (verified_append group187_5 (verified_append (show verifiedNodes 0xffffffffffffffff target 8 [nodeState213] from ⟨nodeBound213, True.intro⟩) (verified_append group187_6 (verified_append (show verifiedNodes 0xffffffffffffffff target 8 [nodeState214] from ⟨nodeBound214, True.intro⟩) (verified_append group187_7 (show verifiedNodes 0xffffffffffffffff target 8 [] from True.intro))))))))))))))))))


end SixInput128114.RootEleven
