import ElevenBranch7

namespace SixInput128114.RootEleven
open SynthesisBounds TableRestriction

def group26_2States : List Position := (readCodes 4 0xf65e65d65c65).map (stepNumber 0xffffffffffffffff nodeState26)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group26_2 : verifiedNodes 0xffffffffffffffff target 7 group26_2States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 30 [], .cut 56 [], .cut 30 [], .cut 56 []] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound26 : excluded 0xffffffffffffffff target 8 nodeState26 :=
  joinSelected (ps := (group26_0States ++ (group26_1States ++ ([nodeState27] ++ (group26_2States ++ []))))) (codes := (readCodes 184 0x86492682400082314514500082392682300086414514500045661a41600000514500500000561a00500045614504500000582300500086692786600086682382300000592700500045a14514500071534d34500071514514500045a34d14d000715823715000c7aa2b82b000c7a823823000715a2b71500071500500500045a20d00d00045a00500500071520d205000a7a14514500000061a61a000000145145000a7a61a61a000000823823000a7ac33833000a7a823823000000c33c23000000005005000a7a415415000a7a005005000000415415000a7aba7ba7000000715715000000ba7ba7000a7a715715000474145145000433926926000433145145000474926f9e000000000d15000000000000)) (by decide) (by decide) (by decide +kernel) (verified_append group26_0 (verified_append group26_1 (verified_append (show verifiedNodes 0xffffffffffffffff target 7 [nodeState27] from ⟨nodeBound27, True.intro⟩) (verified_append group26_2 (show verifiedNodes 0xffffffffffffffff target 7 [] from True.intro)))))

def group1_4States : List Position := (readCodes 32 0xe43d43c43f62e62a62d62962c62f52b52e52d52c52852f42b42e42d42c42842f32e32a32d32932c32f61e61d61c61f51).map (stepNumber 0xffffffffffffffff nodeState1)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group1_4 : verifiedNodes 0xffffffffffffffff target 8 group1_4States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 48 [], .cut 4 [], .cut 40 [], .cut 4 [], .cut 55 [], .cut 11 [], .cut 35 [133], .cut 62 [], .cut 36 [], .cut 11 [], .cut 62 [], .cut 36 [], .cut 2 [], .cut 62 [], .cut 2 [], .cut 67 [133], .cut 62 [], .cut 68 [], .cut 2 [], .cut 62 [], .cut 2 [], .cut 68 [], .cut 62 [], .cut 2 [], .cut 25 [133], .cut 62 [], .cut 36 [], .cut 2 [], .cut 62 [], .cut 11 [], .cut 8 [], .cut 11 []] (by decide +kernel)

def group1_5States : List Position := (readCodes 16 0xe64d64c64f54e54d54c54f63e63d63c63f53e53d53c53f43).map (stepNumber 0xffffffffffffffff nodeState1)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group1_5 : verifiedNodes 0xffffffffffffffff target 8 group1_5States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 8 [], .cut 11 [], .cut 8 [], .cut 11 [], .cut 48 [], .cut 11 [], .cut 40 [], .cut 11 [], .cut 8 [], .cut 48 [], .cut 55 [], .cut 55 [], .cut 48 [], .cut 39 [133], .cut 40 [], .cut 40 []] (by decide +kernel)

def nodeState30 : Position := ([0xffff, 0xffffffff, 0xffff0000ffff, 0xff00ff00ff00ff, 0xf0f0f0f0f0f0f0f, 0x3333333333333333, 0x5050505050505050, 0x5555555555555555], 5787213827046133840, 1085102592571150095, 6148914691236517205, 3)

def group30_0States : List Position := (readCodes 3 0x860460060).map (stepNumber 0xffffffffffffffff nodeState30)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group30_0 : verifiedNodes 0xffffffffffffffff target 7 group30_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 16 [], .cut 41 [], .cut 31 []] (by decide +kernel)

def nodeState31 : Position := ([0xffffffff, 0xffff0000ffff, 0xff00ff00ff00ff, 0xf0f0f0f0f0f0f0f, 0x3333333333333333, 0x505050505050ffff, 0x5555555555555555], 5787213827046178815, 65535, 5787213827046133840, 1)

def nodeState32 : Position := ([0xffffffff, 0xffff0000ffff, 0xff00ff00ff00ff, 0xf0f0f0f0f0f0f0f, 0x33333333ffffffff, 0x505050505050ffff, 0x5555555555555555], 3689348818177884159, 4294967295, 3689348814741910323, 1)

def group32_0States : List Position := (readCodes 1 0x50).map (stepNumber 0xffffffffffffffff nodeState32)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group32_0 : verifiedNodes 0xffffffffffffffff target 5 group32_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 19 [1027]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound32 : excluded 0xffffffffffffffff target 6 nodeState32 :=
  joinSelected (ps := (group32_0States ++ [])) (codes := (readCodes 69 0x14561a14561a14582314586382392792782341600500504545600500541582300500592714534514514d45a71571545a823715715a2300500d00520514570d14515515670d70da7a82370d70dc2300501500570d705705ba770d145905145e1a166905905000b8d)) (by decide) (by decide) (by decide +kernel) (verified_append group32_0 (show verifiedNodes 0xffffffffffffffff target 5 [] from True.intro))

def nodeState33 : Position := ([0xffffffff, 0xffff0000ffff, 0xff00ff00ff00ff, 0xf0f0f0f0f0f0f0f, 0x3333333300000000, 0x505050505050ffff, 0x5555555555555555], 3689348813882916864, 4294967295, 3689348814741910323, 3)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound33 : excluded 0xffffffffffffffff target 6 nodeState33 :=
  joinSelected (ps := []) (codes := (readCodes 69 0x14561a14561a82414582314582392792782341600500504545600500541500586682300514534514514d45a71571545a71582b82371500500d00520514570d14515515670d70da7a70d83382370d00501500570d705705ba770d145b8d145167023b8db8d433905)) (by decide) (by decide) (by decide +kernel) (show verifiedNodes 0xffffffffffffffff target 5 [] from True.intro)

def group31_0States : List Position := (readCodes 26 0xb65a65965865754654554454753653553453752652552452751651551451a21921750650550450).map (stepNumber 0xffffffffffffffff nodeState31)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group31_0 : verifiedNodes 0xffffffffffffffff target 6 group31_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 19 [], .cut 18 [], .cut 19 [], .cut 18 [], .cut 35 [133, 3107, 1025], .cut 40 [], .cut 41 [], .cut 19 [], .cut 24 [], .cut 19 [], .cut 26 [], .cut 27 [], .cut 26 [], .cut 27 [], .cut 20 [], .cut 29 [], .cut 20 [], .cut 29 [], .cut 43 [], .cut 22 [], .cut 43 [], .cut 22 [], .cut 20 [], .cut 29 [], .cut 29 [], .cut 20 []] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound31 : excluded 0xffffffffffffffff target 7 nodeState31 :=
  joinSelected (ps := ([nodeState32] ++ ([nodeState33] ++ (group31_0States ++ [])))) (codes := (readCodes 252 0x14514500061a61a00014514500061a61a8641451458231c71c58231451458641c714782300082392700092792700092782300082345661a41600514500500561a00545614504545600045600500000500500000545600041508782300700592700500582300508792708545a14514571534d34571514514545a34d14d45a00045a71500071571500071545a00045a797823795715a2b715715823715797a2b71771500500545a20d00d45a00500571520d205a7a14514570d61a70d70d145145a7a61a155a7a00015670d00070d70d00070da7a000a7a78f82378d70dc3370d70d82370d78fc3370f70d005005a7a456015a7a00500570d45670d70dba7705000715705000ba7ba770d71570d4f4145145905e3a9059051451454f4e3ae1a4b30000a39050009059050009054b30004b3b8f000b8d905823905905000905b8f8239079050050054b38668664b3005005905866905b0d715b05905ba7905905715905b0dba790dd1570dd05905a7a90590570d905d15a7a915)) (by decide) (by decide) (by decide +kernel) (verified_append (show verifiedNodes 0xffffffffffffffff target 6 [nodeState32] from ⟨nodeBound32, True.intro⟩) (verified_append (show verifiedNodes 0xffffffffffffffff target 6 [nodeState33] from ⟨nodeBound33, True.intro⟩) (verified_append group31_0 (show verifiedNodes 0xffffffffffffffff target 6 [] from True.intro))))


end SixInput128114.RootEleven
