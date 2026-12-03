import ElevenBranch8

namespace SixInput128114.RootEleven
open SynthesisBounds TableRestriction

def group30_1States : List Position := (readCodes 5 0xa60660260960560).map (stepNumber 0xffffffffffffffff nodeState30)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group30_1 : verifiedNodes 0xffffffffffffffff target 7 group30_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 40 [], .cut 69 [], .cut 4 [], .cut 41 [], .cut 69 []] (by decide +kernel)

def nodeState34 : Position := ([0xffffffff, 0xffff0000ffff, 0xff00ff00ff00ff, 0xf0f0f0f0f0f0f0f, 0x3333333333333333, 0x5050505050500000, 0x5555555555555555], 5787213827046113280, 65535, 5787213827046133840, 3)

def group34_0States : List Position := (readCodes 1 0x540).map (stepNumber 0xffffffffffffffff nodeState34)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group34_0 : verifiedNodes 0xffffffffffffffff target 6 group34_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 31 []] (by decide +kernel)

def nodeState35 : Position := ([0xffffffff, 0xffff0000ffff, 0xff00ff00ff00ff, 0xf0f0f0f0f0f0f0f, 0x3333333300000000, 0x5050505050500000, 0x5555555555555555], 3689348813882916864, 4294967295, 3689348814741910323, 3)

def group35_0States : List Position := (readCodes 2 0x251250).map (stepNumber 0xffffffffffffffff nodeState35)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group35_0 : verifiedNodes 0xffffffffffffffff target 5 group35_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 19 [3075], .cut 18 [3109]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound35 : excluded 0xffffffffffffffff target 6 nodeState35 :=
  joinSelected (ps := (group35_0States ++ [])) (codes := (readCodes 63 0x71e82414582314582392792782341600500504541500586682300514534514514d45a71571545a71582b82371500500d00520514521a14515615600070d70d15683382315600505600540505a715156715145023145063023000b8db8dd15)) (by decide) (by decide) (by decide +kernel) (verified_append group35_0 (show verifiedNodes 0xffffffffffffffff target 5 [] from True.intro))

def group34_1States : List Position := (readCodes 25 0xb65765754654554454953553752652552452a61961751a51651251951551451750650550450).map (stepNumber 0xffffffffffffffff nodeState34)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group34_1 : verifiedNodes 0xffffffffffffffff target 6 group34_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 19 [], .cut 18 [], .cut 19 [], .cut 18 [], .cut 18 [], .cut 19 [], .cut 31 [], .cut 18 [], .cut 18 [], .cut 31 [], .cut 19 [], .cut 31 [], .cut 31 [], .cut 26 [], .cut 34 [], .cut 26 [], .cut 34 [], .cut 44 [], .cut 31 [], .cut 43 [], .cut 22 [], .cut 43 [], .cut 22 [], .cut 31 [], .cut 31 []] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound34 : excluded 0xffffffffffffffff target 7 nodeState34 :=
  joinSelected (ps := (group34_0States ++ ([nodeState35] ++ (group34_1States ++ [])))) (codes := (readCodes 234 0x71e8641451458231c71c58231451458641c714782300082392700092792700092782300082345661a41600514500500561a00545614504500000041508782300700592700500582300508792708545a14514571534d34571514514545a34d14d45a00045a71500071571500071545a00045a797823795715a2b715715823715797a2b71771500500545a20d00d45a00500571520d20515614514500061a21a00014514515661a15615600015600000000000000070d15600070d1d8823158156c331561568231561d8c331d615600500525a45605625a00500515645640525aba705a156715715156ba715625a7157150e4145145d15e3ad15d151451450e4e3ae1a0a30000a3d15000d15d150009050a30009050a3000023d15823d15d15000d150a3823d17d150050050a38660a30a3005005d158668052ab715715d15ba7d15d157157152abba7c5ad15156d150a3a7a0a30a3156915d15a7a915)) (by decide) (by decide) (by decide +kernel) (verified_append group34_0 (verified_append (show verifiedNodes 0xffffffffffffffff target 6 [nodeState35] from ⟨nodeBound35, True.intro⟩) (verified_append group34_1 (show verifiedNodes 0xffffffffffffffff target 6 [] from True.intro))))

def group30_2States : List Position := (readCodes 26 0xb76776765665565465964564763663563463762a62662262962562162462761661561461b60760).map (stepNumber 0xffffffffffffffff nodeState30)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group30_2 : verifiedNodes 0xffffffffffffffff target 7 group30_2States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 40 [], .cut 31 [], .cut 28 [], .cut 14 [], .cut 28 [], .cut 14 [], .cut 41 [], .cut 62 [], .cut 19 [], .cut 70 [3074], .cut 2 [], .cut 41 [], .cut 40 [], .cut 19 [], .cut 71 [], .cut 58 [], .cut 71 [], .cut 58 [], .cut 19 [], .cut 19 [], .cut 30 [], .cut 14 [], .cut 30 [], .cut 14 [], .cut 13 [], .cut 13 []] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound30 : excluded 0xffffffffffffffff target 8 nodeState30 :=
  joinSelected (ps := (group30_0States ++ ([nodeState31] ++ (group30_1States ++ ([nodeState34] ++ (group30_2States ++ [])))))) (codes := (readCodes 78 0x14586461a61a82369c61c82361a61a86469c69a82300082392700092792700092782300082300000000545a00045a71500071571500071545a00045aa7a000a7a000000000000000000a7a000a7a4b30004b3d15000d15d15000d154b30004b3000000000000000000000000000000000000)) (by decide) (by decide) (by decide +kernel) (verified_append group30_0 (verified_append (show verifiedNodes 0xffffffffffffffff target 7 [nodeState31] from ⟨nodeBound31, True.intro⟩) (verified_append group30_1 (verified_append (show verifiedNodes 0xffffffffffffffff target 7 [nodeState34] from ⟨nodeBound34, True.intro⟩) (verified_append group30_2 (show verifiedNodes 0xffffffffffffffff target 7 [] from True.intro))))))

def group1_6States : List Position := (readCodes 4 0xf65e65d65c65).map (stepNumber 0xffffffffffffffff nodeState1)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group1_6 : verifiedNodes 0xffffffffffffffff target 8 group1_6States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 48 [], .cut 40 [], .cut 40 [], .cut 55 []] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound1 : excluded 0xffffffffffffffff target 9 nodeState1 :=
  joinSelected (ps := (group1_0States ++ ([nodeState2] ++ (group1_1States ++ ([nodeState16] ++ (group1_2States ++ ([nodeState23] ++ (group1_3States ++ ([nodeState26] ++ (group1_4States ++ (group1_5States ++ ([nodeState30] ++ (group1_6States ++ []))))))))))))) (codes := (readCodes 308 0x8641451450008231c71c50008231451450008641c714700045661a41600000514500500000561a00500045614504500008782300700000592700500000582300500008792708500045a14514500071534d34500071514514500045a34d14d000797823795000715a2b715000715823715000797a2b71700071500500500045a20d00d00045a00500500071520d205000a7a14514500000061a61a000000145145000a7a61a61a000000823823000a7ac33833000a7a823823000000c33c23000000005005000a7a415415000a7a005005000000415415000a7aba7ba7000000715715000000ba7ba7000a7a7157150004f4145145000d15926d15000d151451450004f4926d160004b3000433000d15823d15000d15000d150004b3823d17000d150050050004b38668660004b3005005000d15866c150006bb715715000d15ba7d15000d157157150006bbba7c5a000d15000d15000000a7aa7a00000000091500000014514500000061a61a00000014514500000061a61a00000000000000000082382300000000000000000082382300000000500500000041541500000000500500000041541500000000000000000071571500000000000000000071571500000000070d000000000905)) (by decide) (by decide) (by decide +kernel) (verified_append group1_0 (verified_append (show verifiedNodes 0xffffffffffffffff target 8 [nodeState2] from ⟨nodeBound2, True.intro⟩) (verified_append group1_1 (verified_append (show verifiedNodes 0xffffffffffffffff target 8 [nodeState16] from ⟨nodeBound16, True.intro⟩) (verified_append group1_2 (verified_append (show verifiedNodes 0xffffffffffffffff target 8 [nodeState23] from ⟨nodeBound23, True.intro⟩) (verified_append group1_3 (verified_append (show verifiedNodes 0xffffffffffffffff target 8 [nodeState26] from ⟨nodeBound26, True.intro⟩) (verified_append group1_4 (verified_append group1_5 (verified_append (show verifiedNodes 0xffffffffffffffff target 8 [nodeState30] from ⟨nodeBound30, True.intro⟩) (verified_append group1_6 (show verifiedNodes 0xffffffffffffffff target 8 [] from True.intro)))))))))))))


end SixInput128114.RootEleven
