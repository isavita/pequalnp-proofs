import ElevenBranch67

namespace SixInput128114.RootEleven
open SynthesisBounds TableRestriction

def nodeState200 : Position := ([0xafafafaf, 0xffffffff, 0xffff0000ffff, 0xff00ff00ff00ff, 0xf0f0f0f0f0f0f0f, 0x3333333333333333, 0x5500550055005500, 0x5555555555555555], 6124988953138320640, 71777214294589695, 6148914691236517205, 3)

def group200_0States : List Position := (readCodes 4 0x360260160060).map (stepNumber 0xffffffffffffffff nodeState200)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group200_0 : verifiedNodes 0xffffffffffffffff target 6 group200_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 34 [], .cut 84 [], .cut 84 [], .cut 34 []] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound200 : excluded 0xffffffffffffffff target 7 nodeState200 :=
  joinSelected (ps := (group200_0States ++ [])) (codes := (readCodes 34 0x61a824823823863823a2ba2b823416416bab456456babbab4564584564564d671515670d70d156905b0db0d905000000000000)) (by decide) (by decide) (by decide +kernel) (verified_append group200_0 (show verifiedNodes 0xffffffffffffffff target 6 [] from True.intro))

def group198_4States : List Position := (readCodes 12 0xf65e65d65c65f64e64d64c64f54e54d54c54).map (stepNumber 0xffffffffffffffff nodeState198)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group198_4 : verifiedNodes 0xffffffffffffffff target 7 group198_4States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 14 [], .cut 14 [], .cut 14 [], .cut 14 [], .cut 14 [], .cut 69 [], .cut 14 [], .cut 69 [], .cut 83 [], .cut 14 [], .cut 69 [], .cut 14 []] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound198 : excluded 0xffffffffffffffff target 8 nodeState198 :=
  joinSelected (ps := (group198_0States ++ (group198_1States ++ (group198_2States ++ ([nodeState199] ++ (group198_3States ++ ([nodeState200] ++ (group198_4States ++ [])))))))) (codes := (readCodes 260 0x86461a61a00082369c61c00082361a61a00086469c69a00045661a416000bab926416000bab61a61a0004569264560004d88234580004569274560004568234560004d89274d600045a92641a00071561a71500071592671500045a61a45a000797823795000715a2b715000715823715000797a2b71700071545671500045abab45a00045a456456000715bab71500015692615600070d61a70d00070d92670d00015661a15600078f82378d00070dc3370d00070d82370d00078fc3370f00070d86670d00025a45605600025a86625a00070d45670d00070dba7705000156715705000156ba715600070d71570d00000061a61a00090592690500090561a90500000092692600000061a61a00000092692600000061a14500000092614500000000000000000082382300000000000000000082382300000045600500000086600500000045645600000086686600000045a45a00000071571500000045a45a00000071571500000015615600000070d70d00000015615600000070d70d0000000000a3)) (by decide) (by decide) (by decide +kernel) (verified_append group198_0 (verified_append group198_1 (verified_append group198_2 (verified_append (show verifiedNodes 0xffffffffffffffff target 7 [nodeState199] from ⟨nodeBound199, True.intro⟩) (verified_append group198_3 (verified_append (show verifiedNodes 0xffffffffffffffff target 7 [nodeState200] from ⟨nodeBound200, True.intro⟩) (verified_append group198_4 (show verifiedNodes 0xffffffffffffffff target 7 [] from True.intro))))))))

def nodeState201 : Position := ([0xafafafaf, 0xffffffff, 0xffff0000ffff, 0xff00ff00ff00ff, 0xf0f0f0f0f0f0f0f, 0x3333333333333333, 0x5050505050505050, 0x5555555555555555], 2947526575, 4294967295, 5787213827046133840, 2)

def group201_0States : List Position := (readCodes 29 0xb70a70970870960560160b50750350a50950550150850b40a40940840b30a30930830b20a20920820b10710).map (stepNumber 0xffffffffffffffff nodeState201)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group201_0 : verifiedNodes 0xffffffffffffffff target 7 group201_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 31 [], .cut 31 [], .cut 69 [], .cut 19 [], .cut 19 [], .cut 40 [], .cut 84 [], .cut 82 [], .cut 82 [], .cut 84 [], .cut 20 [], .cut 69 [], .cut 29 [], .cut 20 [], .cut 43 [], .cut 12 [], .cut 69 [], .cut 22 [], .cut 22 [], .cut 102 [3074], .cut 69 [], .cut 43 [], .cut 14 [], .cut 14 [], .cut 14 [], .cut 20 [], .cut 29 [], .cut 29 [], .cut 31 []] (by decide +kernel)

def nodeState202 : Position := ([0xafafafaf, 0xffff0000ffff, 0xff00ff00ff00ff, 0xf0f0f0f0f0f0f0f, 0x3333333333333333, 0x5050505000000000, 0x5555555555555555], 5787213825698693120, 4294967295, 5787213827046133840, 3)

def nodeState203 : Position := ([0xffff0000ffff, 0xff00ff00ff00ff, 0xf0f0f0f0f0f0f0f, 0x3333333333333333, 0x50505050afafafaf, 0x5555555555555555], 5787213828646219695, 2947526575, 5787213825698693120, 1)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound203 : excluded 0xffffffffffffffff target 6 nodeState203 :=
  joinSelected (ps := []) (codes := (readCodes 180 0xe4d16d16905e3a905905d161450e4e3a145864d16d1682369cd18823d16d1686469c69a823905905927b8f907927905905823b8fb8d45661a416805d1680580561a805456d168458050a30054569050054560a34568059058054d88238078059278058058238054d89274d645ad16d1671561a715715d1671545a61af1671590590545ab0d90d45a905905715b0db05797823795715a2b715715823715797a2b71771580580545aa0d80d45a805805715a0da051561e715670dd1670d70d1e770d156d1615670d905905156d1591515690590570dd15d0578f82378d70dc3370d70d82370d78fc3370f70d80580525ac1581525a80580570dc15c0570dba7705156715705156ba715670d71570d)) (by decide) (by decide) (by decide +kernel) (show verifiedNodes 0xffffffffffffffff target 5 [] from True.intro)

def group202_0States : List Position := (readCodes 12 0xb65765953553762562761561a51951950550).map (stepNumber 0xffffffffffffffff nodeState202)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group202_0 : verifiedNodes 0xffffffffffffffff target 6 group202_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 69 [], .cut 31 [], .cut 31 [], .cut 31 [], .cut 69 [], .cut 31 [], .cut 69 [], .cut 31 [], .cut 14 [], .cut 31 [], .cut 31 [], .cut 31 []] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound202 : excluded 0xffffffffffffffff target 7 nodeState202 :=
  joinSelected (ps := ([nodeState203] ++ (group202_0States ++ []))) (codes := (readCodes 165 0x92686461a61a82369c61c82361a61a86469c69a823905905927b8f907927905905823b8fb8d45661a41680573e80580561a80545673e845000000bab4d88238078059278058058238054d89274d645a00041a71561a71571500071545a61a45a715905905ba7b0d90dba7905905715b0db05797823795715a2b715715823715797a2b71771580580545aa0d80d45a805805715a0da0515600015670d61a70d70d00070d15661a15670d905905000d1591500090590570dd15d0578f82378d70dc3370d70d82370d78fc3370f70d80580525ac1581525a80580570dc15c0570dba7705156715705156ba715670d71570d000000000)) (by decide) (by decide) (by decide +kernel) (verified_append (show verifiedNodes 0xffffffffffffffff target 6 [nodeState203] from ⟨nodeBound203, True.intro⟩) (verified_append group202_0 (show verifiedNodes 0xffffffffffffffff target 6 [] from True.intro)))


end SixInput128114.RootEleven
