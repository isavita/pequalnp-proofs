import ElevenBranch33

namespace SixInput128114.RootEleven
open SynthesisBounds TableRestriction

def nodeState104 : Position := ([0xffffffff, 0xffff0000ffff, 0xff00ff00ff00ff, 0xf0f0f0f0f0f0f0f, 0x3333333355555555, 0x3f3f3f3f5f5f5f5f, 0x5555555555555555], 4557430889337806687, 1085102592571150095, 3689348815314572629, 1)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound104 : excluded 0xffffffffffffffff target 6 nodeState104 :=
  joinSelected (ps := []) (codes := (readCodes 28 0x926bb0926bb061a61a823863927826005005866456823005ba7715715ba715670d70d156168905905168)) (by decide) (by decide) (by decide +kernel) (show verifiedNodes 0xffffffffffffffff target 5 [] from True.intro)

def group103_2States : List Position := (readCodes 1 0xe43).map (stepNumber 0xffffffffffffffff nodeState103)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group103_2 : verifiedNodes 0xffffffffffffffff target 6 group103_2States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 14 []] (by decide +kernel)

def nodeState105 : Position := ([0xffffffff, 0xffff0000ffff, 0xff00ff00ff00ff, 0xf0f0f0f0f0f0f0f, 0x3030303050505050, 0x3333333355555555, 0x5555555555555555], 3472328296766656592, 1085102592571150095, 3689348815314572629, 3)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound105 : excluded 0xffffffffffffffff target 6 nodeState105 :=
  joinSelected (ps := []) (codes := (readCodes 26 0x61a61a823863926bb0926bb0927456926bab45600545a71571545a15670d70d156064905905064)) (by decide) (by decide) (by decide +kernel) (show verifiedNodes 0xffffffffffffffff target 5 [] from True.intro)

def group103_3States : List Position := (readCodes 8 0xf54e54d54c54f53e53d53c53).map (stepNumber 0xffffffffffffffff nodeState103)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group103_3 : verifiedNodes 0xffffffffffffffff target 6 group103_3States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 14 [], .cut 29 [1028], .cut 29 [1028], .cut 51 [1028], .cut 55 [], .cut 29 [1028], .cut 29 [1028], .cut 24 []] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound103 : excluded 0xffffffffffffffff target 7 nodeState103 :=
  joinSelected (ps := (group103_0States ++ (group103_1States ++ ([nodeState104] ++ (group103_2States ++ ([nodeState105] ++ (group103_3States ++ []))))))) (codes := (readCodes 240 0x864926145000823bb0145000823926823000864bb0863000456e3a456000005926005000005e3a00500045692645600045682345600000592700500000582300500045692745600045a92645a000715b2e71500071592671500045ab2e45a00045a82345a000715a2b71500071582371500045aa2b45a00071500500500045a20d00d00045a00500500071520d20500015692615600070dd3670d00070d92670d000156d3615600015682315600070dc3370d00070d82370d000156c3315600070d00500500025a41501500025a00500500070d41540500070dba7705000156715705000156ba715600070d71570d000064000064000905926905000905000905000064926f9e000064000b8d000905823905000905000905000064823823000905005005000064866064000064005005000905866805000b0d715b05000905ba7905000905715905000b0dba790d000d1570dd05000905a7a90500090570d905000d15a7a915)) (by decide) (by decide) (by decide +kernel) (verified_append group103_0 (verified_append group103_1 (verified_append (show verifiedNodes 0xffffffffffffffff target 6 [nodeState104] from ⟨nodeBound104, True.intro⟩) (verified_append group103_2 (verified_append (show verifiedNodes 0xffffffffffffffff target 6 [nodeState105] from ⟨nodeBound105, True.intro⟩) (verified_append group103_3 (show verifiedNodes 0xffffffffffffffff target 6 [] from True.intro)))))))

def group100_2States : List Position := (readCodes 32 0xe43d43c43f62e62d62c62f52e52d52c52f42e42d42c42f32e32d32c32f61761e61a61d61961561f60b60760d50950550).map (stepNumber 0xffffffffffffffff nodeState100)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group100_2 : verifiedNodes 0xffffffffffffffff target 7 group100_2States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 4 [], .cut 55 [], .cut 4 [], .cut 24 [], .cut 24 [], .cut 24 [], .cut 24 [], .cut 43 [], .cut 43 [], .cut 43 [], .cut 43 [], .cut 24 [], .cut 24 [], .cut 65 [], .cut 56 [], .cut 80 [], .cut 65 [], .cut 14 [], .cut 56 [], .cut 80 [], .cut 14 [], .cut 43 [], .cut 56 [], .cut 56 [], .cut 43 [], .cut 56 [], .cut 43 [], .cut 43 [], .cut 56 [], .cut 14 [], .cut 66 [3], .cut 65 []] (by decide +kernel)

def group100_3States : List Position := (readCodes 16 0xe64d64c64f54e54d54c54f63e63d63c63f53e53d53c53f43).map (stepNumber 0xffffffffffffffff nodeState100)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group100_3 : verifiedNodes 0xffffffffffffffff target 7 group100_3States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 14 [], .cut 43 [], .cut 65 [], .cut 65 [], .cut 43 [], .cut 65 [], .cut 43 [], .cut 43 [], .cut 105 [], .cut 43 [], .cut 14 [], .cut 14 [], .cut 43 [], .cut 14 [], .cut 43 [], .cut 43 []] (by decide +kernel)

def nodeState106 : Position := ([0x55555555, 0xffffffff, 0xffff0000ffff, 0xff00ff00ff00ff, 0xf0f0f0f0f0f0f0f, 0x3333333300000000, 0x5050505050505050, 0x5555555555555555], 5787213827046133840, 1085102592571150095, 6148914691236517205, 3)

def group106_0States : List Position := (readCodes 6 0x261161360260160060).map (stepNumber 0xffffffffffffffff nodeState106)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group106_0 : verifiedNodes 0xffffffffffffffff target 6 group106_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 28 [], .cut 33 [], .cut 20 [3108], .cut 18 [3109], .cut 24 [], .cut 28 []] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound106 : excluded 0xffffffffffffffff target 7 nodeState106 :=
  joinSelected (ps := (group106_0States ++ [])) (codes := (readCodes 26 0x92682482382386382392792782300545a71571545a15670d70d156064000000064000000000000)) (by decide) (by decide) (by decide +kernel) (verified_append group106_0 (show verifiedNodes 0xffffffffffffffff target 6 [] from True.intro))

def group100_4States : List Position := (readCodes 4 0xf65e65d65c65).map (stepNumber 0xffffffffffffffff nodeState100)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group100_4 : verifiedNodes 0xffffffffffffffff target 7 group100_4States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 43 [], .cut 43 [], .cut 43 [], .cut 43 []] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound100 : excluded 0xffffffffffffffff target 8 nodeState100 :=
  joinSelected (ps := (group100_0States ++ ([nodeState101] ++ (group100_1States ++ ([nodeState103] ++ (group100_2States ++ (group100_3States ++ ([nodeState106] ++ (group100_4States ++ []))))))))) (codes := (readCodes 232 0x864926824000823bb0823000823926823000864bb0863000456e3a456000005926005000005e3a00500045692645600000582300500086692786600086682382300000592700500045a92645a000715b2e71500071592671500045ab2e45a000715823715000c7aa2b82b000c7a823823000715a2b71500071500500500045a20d00d00045a00500500071520d20500015692615600070dd3670d00070d92670d000156d3615600070d82370d000a7ac33833000a7a82382300070dc3370d00070d00500500025a41501500025a00500500070d41540500070dba7705000156715705000156ba715600070d71570d000064000064000000926926000000000f9e00000000014500000000000000000000500500000045645600000000500500000045645600000071571500000045a45a00000071571500000045a45a00000070d70d00000015615600000070d70d000000156156000000000b8d)) (by decide) (by decide) (by decide +kernel) (verified_append group100_0 (verified_append (show verifiedNodes 0xffffffffffffffff target 7 [nodeState101] from ⟨nodeBound101, True.intro⟩) (verified_append group100_1 (verified_append (show verifiedNodes 0xffffffffffffffff target 7 [nodeState103] from ⟨nodeBound103, True.intro⟩) (verified_append group100_2 (verified_append group100_3 (verified_append (show verifiedNodes 0xffffffffffffffff target 7 [nodeState106] from ⟨nodeBound106, True.intro⟩) (verified_append group100_4 (show verifiedNodes 0xffffffffffffffff target 7 [] from True.intro)))))))))


end SixInput128114.RootEleven
