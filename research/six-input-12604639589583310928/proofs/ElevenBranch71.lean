import ElevenBranch70

namespace SixInput128114.RootEleven
open SynthesisBounds TableRestriction

def group209_2States : List Position := (readCodes 18 0xb76776765665565465a74674974474964564773573763663563463).map (stepNumber 0xffffffffffffffff nodeState209)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group209_2 : verifiedNodes 0xffffffffffffffff target 7 group209_2States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 31 [], .cut 54 [], .cut 53 [], .cut 31 [], .cut 54 [], .cut 31 [], .cut 19 [], .cut 19 [], .cut 13 [], .cut 19 [], .cut 13 [], .cut 19 [], .cut 31 [], .cut 31 [], .cut 31 [], .cut 31 [], .cut 13 [], .cut 13 []] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound209 : excluded 0xffffffffffffffff target 8 nodeState209 :=
  joinSelected (ps := (group209_0States ++ ([nodeState210] ++ (group209_1States ++ (group209_2States ++ []))))) (codes := (readCodes 168 0x71e86461a61a82369c61c82361a61a86469c69a82300082392700092792700092782300082300000041600061a61a4560004560000004154d88234584569274564568234564d89274d645a00041a71561a71571500071545a61a45a45a00045a71500071571500071545a00045a797823795715a2b715715823715797a2b71771545671545aa6e45a45a456456715a6e71515600015600061a21a00000000015661a156156000156000000000000000000000000000000000000000927927000823823000927927000823823000000000000ba7ba7000715715000ba7ba700071571500000070dd15000d15905000905905000905d15000d15)) (by decide) (by decide) (by decide +kernel) (verified_append group209_0 (verified_append (show verifiedNodes 0xffffffffffffffff target 7 [nodeState210] from ⟨nodeBound210, True.intro⟩) (verified_append group209_1 (verified_append group209_2 (show verifiedNodes 0xffffffffffffffff target 7 [] from True.intro)))))

def group187_4States : List Position := (readCodes 3 0x651d51551).map (stepNumber 0xffffffffffffffff nodeState187)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group187_4 : verifiedNodes 0xffffffffffffffff target 8 group187_4States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 62 [], .cut 70 [3074], .cut 36 []] (by decide +kernel)

def nodeState211 : Position := ([0xffffffff, 0xafaf0000afaf, 0xffff0000ffff, 0xff00ff00ff00ff, 0xf0f0f0f0f0f0f0f, 0x3333333333333333, 0x5050505050505050, 0x5555555555555555], 193166154182575, 281470681808895, 5787213827046133840, 2)

def group211_0States : List Position := (readCodes 2 0x510410).map (stepNumber 0xffffffffffffffff nodeState211)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group211_0 : verifiedNodes 0xffffffffffffffff target 7 group211_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 69 [], .cut 14 []] (by decide +kernel)

def nodeState212 : Position := ([0xffff5050, 0xffffffff, 0xffff0000ffff, 0xff00ff00ff00ff, 0xf0f0f0f0f0f0f0f, 0x3333333333333333, 0x5050505050505050, 0x5555555555555555], 4294922320, 4294967295, 193166154182575, 2)

def group212_0States : List Position := (readCodes 8 0x261161360260160060350150).map (stepNumber 0xffffffffffffffff nodeState212)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group212_0 : verifiedNodes 0xffffffffffffffff target 6 group212_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 22 [], .cut 43 [], .cut 28 [], .cut 19 [], .cut 19 [], .cut 18 [], .cut 69 [], .cut 28 []] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound212 : excluded 0xffffffffffffffff target 7 nodeState212 :=
  joinSelected (ps := (group212_0States ++ [])) (codes := (readCodes 102 0x71e61a61c61a69a82392792782341661a4564154584564564d641a71571545a45a71571545a79571571571771545a456715a3a70d70d61aa7a70d70da7a78d70d70d70f70d45686670d705705ba770d61a0a361a0e30a30000000a30230231660a34560a34561e47150a37152a370d0a370da7a61ae3a61ae3a000000000000000823000823456866456866715ba7715ba770da7a70d156905)) (by decide) (by decide) (by decide +kernel) (verified_append group212_0 (show verifiedNodes 0xffffffffffffffff target 6 [] from True.intro))

def group211_1States : List Position := (readCodes 32 0x762362b71771371a71971571171871961561161b51a51951851b41a41941841b31731331a31931531131831b21721710).map (stepNumber 0xffffffffffffffff nodeState211)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group211_1 : verifiedNodes 0xffffffffffffffff target 7 group211_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 14 [], .cut 31 [], .cut 31 [], .cut 84 [], .cut 5 [3074], .cut 69 [], .cut 82 [], .cut 82 [], .cut 10 [3074], .cut 69 [], .cut 84 [], .cut 20 [], .cut 69 [], .cut 29 [], .cut 20 [], .cut 43 [], .cut 22 [], .cut 22 [], .cut 43 [], .cut 19 [], .cut 19 [], .cut 19 [], .cut 20 [], .cut 13 [], .cut 13 [], .cut 29 [], .cut 29 [], .cut 12 [], .cut 69 [], .cut 31 [], .cut 81 [2112, 2053], .cut 19 []] (by decide +kernel)

def group211_2States : List Position := (readCodes 24 0xb76776765665565465a74674974474964564773573763663563463b72772372572872b62).map (stepNumber 0xffffffffffffffff nodeState211)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group211_2 : verifiedNodes 0xffffffffffffffff target 7 group211_2States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 31 [], .cut 31 [], .cut 13 [], .cut 81 [2112, 2053], .cut 13 [], .cut 31 [], .cut 53 [], .cut 69 [], .cut 69 [], .cut 15 [], .cut 69 [], .cut 15 [], .cut 19 [], .cut 19 [], .cut 13 [], .cut 19 [], .cut 13 [], .cut 19 [], .cut 56 [], .cut 23 [], .cut 56 [], .cut 23 [], .cut 13 [], .cut 13 []] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound211 : excluded 0xffffffffffffffff target 8 nodeState211 :=
  joinSelected (ps := (group211_0States ++ ([nodeState212] ++ (group211_1States ++ (group211_2States ++ []))))) (codes := (readCodes 180 0x71e86461a61a82369c61c82361a61a86469c69a82300082392700092792700092782300082300000041600061a61a4560004560000004154d88234584569274564568234564d89274d645a00041a71561a71571500071545a61a45a45a00045a71500071571500071545a00045a797823795715a2b715715823715797a2b71771545671545aa6e45a45a456456715a6e71500000000070d61a70d70d00070d00061a61a00000000000000000000061a61a00000000000061a61a0000000000008238230009279270008238230009279270008668660004564560008668660004564560000000000007157150000000000007157150000001569050009050a30000a30a30000a3905000905)) (by decide) (by decide) (by decide +kernel) (verified_append group211_0 (verified_append (show verifiedNodes 0xffffffffffffffff target 7 [nodeState212] from ⟨nodeBound212, True.intro⟩) (verified_append group211_1 (verified_append group211_2 (show verifiedNodes 0xffffffffffffffff target 7 [] from True.intro)))))

def group187_5States : List Position := (readCodes 5 0x552c52452f51751).map (stepNumber 0xffffffffffffffff nodeState187)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group187_5 : verifiedNodes 0xffffffffffffffff target 8 group187_5States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 59 [], .cut 81 [2112], .cut 3 [], .cut 98 [3074], .cut 7 []] (by decide +kernel)


end SixInput128114.RootEleven
