import ElevenBranch66

namespace SixInput128114.RootEleven
open SynthesisBounds TableRestriction

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group197_0 : verifiedNodes 0xffffffffffffffff target 6 group197_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 14 []] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound197 : excluded 0xffffffffffffffff target 7 nodeState197 :=
  joinSelected (ps := (group197_0States ++ [])) (codes := (readCodes 43 0x61ae3a61ae3a14534d00014592661a61c61a69a8239279278231451c514514741661e61a41682641641682600541841641649671515670d70d156905b0db0d905)) (by decide) (by decide) (by decide +kernel) (verified_append group197_0 (show verifiedNodes 0xffffffffffffffff target 6 [] from True.intro))

def group194_3States : List Position := (readCodes 27 0xb76a76976876b75775b65765365764664564464754654554454a73673973473763663563463953553).map (stepNumber 0xffffffffffffffff nodeState194)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group194_3 : verifiedNodes 0xffffffffffffffff target 7 group194_3States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 14 [], .cut 69 [], .cut 20 [], .cut 29 [], .cut 20 [], .cut 14 [], .cut 14 [], .cut 69 [], .cut 14 [], .cut 14 [], .cut 14 [], .cut 14 [], .cut 14 [], .cut 14 [], .cut 43 [], .cut 22 [], .cut 43 [], .cut 22 [], .cut 4 [], .cut 69 [], .cut 14 [], .cut 14 [], .cut 14 [], .cut 31 [], .cut 29 [], .cut 29 [], .cut 20 []] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound194 : excluded 0xffffffffffffffff target 8 nodeState194 :=
  joinSelected (ps := (group194_0States ++ ([nodeState195] ++ (group194_1States ++ ([nodeState196] ++ (group194_2States ++ ([nodeState197] ++ (group194_3States ++ [])))))))) (codes := (readCodes 243 0x61a61a000e3ae3a00061a61a000e3ae3a00000014500000000086461a61a82369c61c82361a61a86469c69a82300082392700092792700092782300082382300082392700092792700092782300082300000041600061a61a4560004568660008664560004564560004568660008660000000054d88234584569274564568234564d89274d645a00041a71561a71571500071545a61a45ac7a000c7a715000715715000715c7a000c7a45a00045a71500071571500071545a00045a797823795715a2b715715823715797a2b71771545671545aa6e45a45a456456715a6e71515600015670d61a70d70d00070d15661a156a7a000a7a70d00070d70d00070da7a000a7a15600015670d00070d70d00070d15600015678f82378d70dc3370d70d82370d78fc3370f70d86670d25a45605625a86625a70d45670d70dba7705156715705156ba715670d71570d00061a61a905e3a90590561a905000e3ae3a0000000a3000000000905000905)) (by decide) (by decide) (by decide +kernel) (verified_append group194_0 (verified_append (show verifiedNodes 0xffffffffffffffff target 7 [nodeState195] from ⟨nodeBound195, True.intro⟩) (verified_append group194_1 (verified_append (show verifiedNodes 0xffffffffffffffff target 7 [nodeState196] from ⟨nodeBound196, True.intro⟩) (verified_append group194_2 (verified_append (show verifiedNodes 0xffffffffffffffff target 7 [nodeState197] from ⟨nodeBound197, True.intro⟩) (verified_append group194_3 (show verifiedNodes 0xffffffffffffffff target 7 [] from True.intro))))))))

def nodeState198 : Position := ([0xafafafaf, 0xffffffff, 0xffff0000ffff, 0xff00ff00ff00ff, 0xf0f0f0f0f0f0f0f, 0x3333333333333333, 0x5555555555555555], 2947526575, 4294967295, 5787213827046133840, 2)

def group198_0States : List Position := (readCodes 32 0x950550150c50850f40b40e40a40d40940c40840f30b30e30a30d30930c30830f20b20e20a20d20920c20820f10b10710).map (stepNumber 0xffffffffffffffff nodeState198)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group198_0 : verifiedNodes 0xffffffffffffffff target 7 group198_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 16 [], .cut 16 [], .cut 28 [], .cut 4 [], .cut 28 [], .cut 19 [], .cut 94 [], .cut 19 [], .cut 28 [], .cut 2 [], .cut 94 [], .cut 26 [], .cut 28 [], .cut 27 [], .cut 104 [], .cut 27 [], .cut 28 [], .cut 26 [], .cut 104 [], .cut 20 [], .cut 28 [], .cut 88 [], .cut 69 [], .cut 29 [], .cut 28 [], .cut 20 [], .cut 14 [], .cut 43 [], .cut 28 [], .cut 47 [], .cut 4 [], .cut 22 []] (by decide +kernel)

def group198_1States : List Position := (readCodes 32 0xe52d52c52f42e42d42c42f32e32d32c32f61b61e61d61c61861f60b60e60a60d60960c60860f50b50750350e50a50d50).map (stepNumber 0xffffffffffffffff nodeState198)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group198_1 : verifiedNodes 0xffffffffffffffff target 7 group198_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 14 [], .cut 22 [], .cut 28 [], .cut 45 [], .cut 4 [], .cut 43 [], .cut 83 [], .cut 20 [], .cut 28 [], .cut 29 [], .cut 14 [], .cut 29 [], .cut 28 [], .cut 12 [], .cut 69 [], .cut 60 [], .cut 28 [], .cut 14 [], .cut 28 [], .cut 89 [], .cut 14 [], .cut 104 [], .cut 94 [], .cut 80 [], .cut 104 [], .cut 14 [], .cut 94 [], .cut 80 [], .cut 14 [], .cut 83 [], .cut 14 [], .cut 14 []] (by decide +kernel)

def group198_2States : List Position := (readCodes 6 0xc43f62e62d62c62f52).map (stepNumber 0xffffffffffffffff nodeState198)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group198_2 : verifiedNodes 0xffffffffffffffff target 7 group198_2States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 83 [], .cut 80 [], .cut 69 [], .cut 69 [], .cut 94 [], .cut 14 []] (by decide +kernel)

def nodeState199 : Position := ([0xafafafaf, 0xffffffff, 0xffff0000ffff, 0xff00ff00ff00ff, 0xf0f0f0f0f0f0f0f, 0xfff0fff0fff0fff, 0x3333333333333333, 0x5555555555555555], 1152657617789587455, 71777214294589695, 1085102592571150095, 1)

def group199_0States : List Position := (readCodes 6 0x265065350250150050).map (stepNumber 0xffffffffffffffff nodeState199)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group199_0 : verifiedNodes 0xffffffffffffffff target 6 group199_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 28 [], .cut 27 [], .cut 29 [], .cut 65 [], .cut 83 [], .cut 14 []] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound199 : excluded 0xffffffffffffffff target 7 nodeState199 :=
  joinSelected (ps := (group199_0States ++ [])) (codes := (readCodes 44 0x61a61c61a69a61ab2e61ab2e82300082300041641661a4564584564564d6bab41a41a92645a45c45a45a4da71545645a70d15615670db0d905905b0d000000000000)) (by decide) (by decide) (by decide +kernel) (verified_append group199_0 (show verifiedNodes 0xffffffffffffffff target 6 [] from True.intro))

def group198_3States : List Position := (readCodes 9 0xe63d63c63f53e53d53c53f43e43).map (stepNumber 0xffffffffffffffff nodeState198)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group198_3 : verifiedNodes 0xffffffffffffffff target 7 group198_3States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 104 [], .cut 14 [], .cut 83 [], .cut 14 [], .cut 14 [], .cut 83 [], .cut 104 [], .cut 69 [], .cut 69 []] (by decide +kernel)


end SixInput128114.RootEleven
