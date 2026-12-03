import ElevenBranch14

namespace SixInput128114.RootEleven
open SynthesisBounds TableRestriction

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group50_1 : verifiedNodes 0xffffffffffffffff target 7 group50_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 18 [], .cut 34 [], .cut 31 [], .cut 29 [], .cut 29 [], .cut 31 [], .cut 33 [], .cut 22 [], .cut 33 [], .cut 22 [], .cut 82 [], .cut 65 []] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound50 : excluded 0xffffffffffffffff target 8 nodeState50 :=
  joinSelected (ps := (group50_0States ++ (group50_1States ++ []))) (codes := (readCodes 129 0x34d8641451458231c71c58231451458641c7147823000823a2b000a2ba2b000a2b82300082300014514500092692600014514500092692600000000000000000000000000000000000000082382300092792700082382300092792745600041600514500500500000545614504500500000520d00020d20d00020d00500000508782300700592700500582300508792708500000086600000071515600015670d00070d70d00070d1560001560a30000a32ab0002ab2ab0002ab0a30000a3)) (by decide) (by decide) (by decide +kernel) (verified_append group50_0 (verified_append group50_1 (show verifiedNodes 0xffffffffffffffff target 7 [] from True.intro)))

def group36_6States : List Position := (readCodes 8 0xc63f53e53d53c53f43b43743).map (stepNumber 0xffffffffffffffff nodeState36)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group36_6 : verifiedNodes 0xffffffffffffffff target 8 group36_6States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 78 [], .cut 37 [], .cut 14 [], .cut 14 [], .cut 14 [], .cut 14 [], .cut 14 [], .cut 14 []] (by decide +kernel)

def nodeState51 : Position := ([0xffffffff, 0xffff0000ffff, 0xff00ff00ff00ff, 0xf0f0f0f0f0f0f0f, 0xf0f0f0fffffffff, 0x3333333333333333, 0x5555555555555555, 0x5f5f5f5f5f5f5f5f], 6872316419617283935, 1085102592571150095, 6148914691236517205, 1)

def nodeState52 : Position := ([0x5f5f5f5f, 0xffff0000ffff, 0xff00ff00ff00ff, 0xf0f0f0f0f0f0f0f, 0xf0f0f0fffffffff, 0x3333333333333333, 0x5555555555555555], 1600085855, 4294967295, 6872316419617283935, 0)

def group52_0States : List Position := (readCodes 18 0xa64964b43743b41641841441041750a50950550150b40740b30830).map (stepNumber 0xffffffffffffffff nodeState52)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group52_0 : verifiedNodes 0xffffffffffffffff target 6 group52_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 18 [3234], .cut 18 [], .cut 69 [], .cut 14 [], .cut 22 [], .cut 14 [], .cut 22 [], .cut 22 [], .cut 83 [], .cut 2 [], .cut 44 [], .cut 14 [], .cut 14 [], .cut 14 [], .cut 28 [], .cut 28 [], .cut 29 [], .cut 29 []] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound52 : excluded 0xffffffffffffffff target 7 nodeState52 :=
  joinSelected (ps := (group52_0States ++ [])) (codes := (readCodes 234 0x86461a61a82369c61c82361a61a86469c69a16661a61a00092692600061ad16166926d161e88238231669271661668238231e89271e6c5661ac1600592600500561a005c5692604508782300700592700500582300508792708500000086645a92641a71561a71571592671545a61a45a797823795715a2b715715823715797a2b717ba716616671536e715715166715ba736e36671500500545a20d00d45a00500571520d20515692615670d61a70d70d92670d15661a15678f82378d70dc3370d70d82370d78fc3370f00016616670d00070d70d16670d00000000070d00500525a41501525a00500570d41540570dba7705156715705156ba715670d71570d0e461a1450a39261450a361a61a0e4926e1a0a30000230008230230000000000a38230a30000009050000050050a3c564560a3005005000c568052ab7157150a3ba70a30a37157152abba7c5a4b370d70d0a31561560a370d70d4b3156156)) (by decide) (by decide) (by decide +kernel) (verified_append group52_0 (show verifiedNodes 0xffffffffffffffff target 6 [] from True.intro))

def group51_0States : List Position := (readCodes 27 0xb54a54954854b73773b63663b72772372672572872472072771671571471b70770370670570870470).map (stepNumber 0xffffffffffffffff nodeState51)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group51_0 : verifiedNodes 0xffffffffffffffff target 7 group51_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 14 [], .cut 88 [1093], .cut 18 [], .cut 14 [], .cut 18 [], .cut 18 [], .cut 14 [], .cut 2 [], .cut 13 [], .cut 2 [], .cut 13 [], .cut 65 [], .cut 65 [], .cut 88 [1093], .cut 82 [], .cut 65 [], .cut 87 [1093], .cut 82 [], .cut 88 [1093], .cut 20 [], .cut 88 [1093], .cut 14 [], .cut 88 [1093], .cut 43 [], .cut 22 [], .cut 22 [], .cut 43 []] (by decide +kernel)

def nodeState53 : Position := ([0xffffffff, 0xffff0000ffff, 0xff00ff00ff00ff, 0x505050555555555, 0xf0f0f0f0f0f0f0f, 0x3333333333333333, 0x5f5f5f5f5f5f5f5f], 361700865537824085, 1085102596613472255, 6148914691236517205, 0)

def group53_0States : List Position := (readCodes 10 0xb65865b63763b43843732532731531).map (stepNumber 0xffffffffffffffff nodeState53)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group53_0 : verifiedNodes 0xffffffffffffffff target 6 group53_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 19 [], .cut 19 [], .cut 27 [1026], .cut 34 [1088], .cut 29 [], .cut 29 [], .cut 14 [], .cut 14 [], .cut 83 [], .cut 14 []] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound53 : excluded 0xffffffffffffffff target 7 nodeState53 :=
  joinSelected (ps := (group53_0States ++ [])) (codes := (readCodes 75 0x926926823bb0823823926823000bb0bae00000014569c82361c61a86461a61a82361a69c86469a00000500561abac61a61a005005000bac04545a00041a71561a71571500071545a61a45a15600015670d61a70d70d00070d15661a1560e461a9050a3e3a9050a361a61a0e4e3ae1a)) (by decide) (by decide) (by decide +kernel) (verified_append group53_0 (show verifiedNodes 0xffffffffffffffff target 6 [] from True.intro))

def group51_1States : List Position := (readCodes 29 0xb76776b75775375675575875475075b74774374a74674274974574174874474074b64a64664264964864464).map (stepNumber 0xffffffffffffffff nodeState51)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group51_1 : verifiedNodes 0xffffffffffffffff target 7 group51_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 14 [], .cut 51 [1060], .cut 29 [], .cut 29 [], .cut 14 [], .cut 29 [], .cut 14 [], .cut 89 [], .cut 14 [], .cut 88 [1093], .cut 18 [], .cut 18 [], .cut 29 [], .cut 29 [], .cut 14 [], .cut 29 [], .cut 18 [], .cut 18 [], .cut 14 [], .cut 83 [], .cut 33 [], .cut 83 [], .cut 22 [], .cut 33 [], .cut 14 [], .cut 22 [], .cut 14 [], .cut 20 [], .cut 20 []] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound51 : excluded 0xffffffffffffffff target 8 nodeState51 :=
  joinSelected (ps := ([nodeState52] ++ (group51_0States ++ ([nodeState53] ++ (group51_1States ++ []))))) (codes := (readCodes 108 0x14500000000082300082382300082300000000086461a61a82369c61c82361a61a86469c69a00000000000000000000000000000000000000061a61a00000000000061a61a00000000000082382300092792700082382300092792700000045600061a61a00500000500000000071500071571500071500000000015600015670d00070d70d00070d1560001560000000000a30000a30a30000a3000000000)) (by decide) (by decide) (by decide +kernel) (verified_append (show verifiedNodes 0xffffffffffffffff target 7 [nodeState52] from ⟨nodeBound52, True.intro⟩) (verified_append group51_0 (verified_append (show verifiedNodes 0xffffffffffffffff target 7 [nodeState53] from ⟨nodeBound53, True.intro⟩) (verified_append group51_1 (show verifiedNodes 0xffffffffffffffff target 7 [] from True.intro)))))


end SixInput128114.RootEleven
