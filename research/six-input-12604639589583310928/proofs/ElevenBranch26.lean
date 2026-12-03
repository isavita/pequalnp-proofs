import ElevenBranch25

namespace SixInput128114.RootEleven
open SynthesisBounds TableRestriction

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound79 : excluded 0xffffffffffffffff target 7 nodeState79 :=
  joinSelected (ps := (group79_0States ++ (group79_1States ++ ([nodeState80] ++ (group79_2States ++ ([nodeState81] ++ (group79_3States ++ []))))))) (codes := (readCodes 240 0x864926145000823bb0145000823926823000864bb0863000456e3a456000005926005000005e3a00500045692645600045682345600000592700500000582300500045692745600045a92645a000715b2e71500071592671500045ab2e45a00045a82345a000715a2b71500071582371500045aa2b45a00071500500500045a20d00d00045a00500500071520d20500015692615600070dd3670d00070d92670d000156d3615600015682315600070dc3370d00070d82370d000156c3315600070d00500500025a41501500025a00500500070d41540500070dba7705000156715705000156ba715600070d71570d000064000064000905926905000905000905000064926f9e000064000b8d000905823905000905000905000064823823000905005005000064866064000064005005000905866805000b0d715b05000905ba7905000905715905000b0dba790d000d1570dd05000905a7a90500090570d905000d15a7a915)) (by decide) (by decide) (by decide +kernel) (verified_append group79_0 (verified_append group79_1 (verified_append (show verifiedNodes 0xffffffffffffffff target 6 [nodeState80] from ⟨nodeBound80, True.intro⟩) (verified_append group79_2 (verified_append (show verifiedNodes 0xffffffffffffffff target 6 [nodeState81] from ⟨nodeBound81, True.intro⟩) (verified_append group79_3 (show verifiedNodes 0xffffffffffffffff target 6 [] from True.intro)))))))

def group77_2States : List Position := (readCodes 28 0xc43f62e62d62c62f52b52e52d52c52852f42e42d42c42f32e32d32c32f61b61761d60960560f50b50750).map (stepNumber 0xffffffffffffffff nodeState77)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group77_2 : verifiedNodes 0xffffffffffffffff target 7 group77_2States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 4 [], .cut 55 [], .cut 4 [], .cut 24 [], .cut 24 [], .cut 29 [1028], .cut 24 [], .cut 55 [], .cut 24 [], .cut 84 [1027], .cut 19 [1027], .cut 53 [1026], .cut 84 [1027], .cut 14 [], .cut 19 [1027], .cut 80 [], .cut 19 [1027], .cut 2 [], .cut 80 [], .cut 19 [1027], .cut 24 [], .cut 55 [], .cut 19 [1027], .cut 19 [1027], .cut 29 [1028], .cut 29 [1028], .cut 19 [1027], .cut 84 [1027]] (by decide +kernel)

def nodeState82 : Position := ([0xaaaaaaaa, 0xffffffff, 0xffff0000ffff, 0xff00ff00ff00ff, 0xf0f0f0f0f0f0f0f, 0xfff0fff0fff0fff, 0x33333333ffffffff, 0x5555555555555555], 1152657617789587455, 71777214294589695, 1085102592571150095, 1)

def group82_0States : List Position := (readCodes 4 0x350250150050).map (stepNumber 0xffffffffffffffff nodeState82)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group82_0 : verifiedNodes 0xffffffffffffffff target 6 group82_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 29 [1028], .cut 27 [1060], .cut 29 [1028], .cut 85 []] (by decide +kernel)

def nodeState83 : Position := ([0xaaaaaaaa, 0xffffffff, 0xffff0000ffff, 0xff00ff00ff00ff, 0x33303330fff0fff, 0xf0f0f0f0f0f0f0f, 0x5555555555555555], 230531523772616703, 1152657617789587455, 3689348818177884159, 0)

def group83_0States : List Position := (readCodes 2 0x340140).map (stepNumber 0xffffffffffffffff nodeState83)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group83_0 : verifiedNodes 0xffffffffffffffff target 5 group83_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 27 [1060], .cut 85 []] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound83 : excluded 0xffffffffffffffff target 6 nodeState83 :=
  joinSelected (ps := (group83_0States ++ [])) (codes := (readCodes 24 0x82482382386300520d00592371571545aa2370d15615670db0d905905b0d000823000823)) (by decide) (by decide) (by decide +kernel) (verified_append group83_0 (show verifiedNodes 0xffffffffffffffff target 5 [] from True.intro))

def group82_1States : List Position := (readCodes 1 0x265).map (stepNumber 0xffffffffffffffff nodeState82)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group82_1 : verifiedNodes 0xffffffffffffffff target 6 group82_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 24 []] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound82 : excluded 0xffffffffffffffff target 7 nodeState82 :=
  joinSelected (ps := (group82_0States ++ ([nodeState83] ++ (group82_1States ++ [])))) (codes := (readCodes 44 0x824823823863926b2e926b2e82300082300045600500545682300500592320d45ab2e92645a82345a45aa2371500545a70d15615670db0d905905b0d000000000000)) (by decide) (by decide) (by decide +kernel) (verified_append group82_0 (verified_append (show verifiedNodes 0xffffffffffffffff target 6 [nodeState83] from ⟨nodeBound83, True.intro⟩) (verified_append group82_1 (show verifiedNodes 0xffffffffffffffff target 6 [] from True.intro))))

def group77_3States : List Position := (readCodes 22 0xf65e65d65c65f64e64d64c64f54e54d54c54f63e63d63c63f53e53d53c53f43e43).map (stepNumber 0xffffffffffffffff nodeState77)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group77_3 : verifiedNodes 0xffffffffffffffff target 7 group77_3States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 84 [1027], .cut 14 [], .cut 84 [1027], .cut 24 [], .cut 84 [1027], .cut 65 [], .cut 84 [1027], .cut 29 [1028], .cut 29 [1028], .cut 84 [1027], .cut 14 [], .cut 24 [], .cut 24 [], .cut 14 [], .cut 14 [], .cut 29 [1028], .cut 29 [1028], .cut 51 [1028], .cut 55 [], .cut 29 [1028], .cut 29 [1028], .cut 24 []] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound77 : excluded 0xffffffffffffffff target 8 nodeState77 :=
  joinSelected (ps := (group77_0States ++ ([nodeState78] ++ (group77_1States ++ ([nodeState79] ++ (group77_2States ++ ([nodeState82] ++ (group77_3States ++ [])))))))) (codes := (readCodes 224 0x864926824000823bb0823000823926823000864bb0863000456e3a456000005926005000005e3a005000456926456000bab823823000005927005000005823005000bab92792300045a92645a000715b2e71500071592671500045ab2e45a000ba7823823000715a2b715000715823715000ba7a2ba2300071500500500045a20d00d00045a00500500071520d20500015692615600070dd3670d00070d92670d000156d3615600000082382300070dc3370d00070d82370d000000c33c2300070d00500500025a41501500025a00500500070d41540500070dba7705000156715705000156ba715600070d71570d00000000063a00000000014500000000000000000045645600000000500500000045645600000000500500000045a45a00000071571500000045a45a00000071571500000015615600000070d70d00000015615600000070d70d000000000166)) (by decide) (by decide) (by decide +kernel) (verified_append group77_0 (verified_append (show verifiedNodes 0xffffffffffffffff target 7 [nodeState78] from ⟨nodeBound78, True.intro⟩) (verified_append group77_1 (verified_append (show verifiedNodes 0xffffffffffffffff target 7 [nodeState79] from ⟨nodeBound79, True.intro⟩) (verified_append group77_2 (verified_append (show verifiedNodes 0xffffffffffffffff target 7 [nodeState82] from ⟨nodeBound82, True.intro⟩) (verified_append group77_3 (show verifiedNodes 0xffffffffffffffff target 7 [] from True.intro))))))))


end SixInput128114.RootEleven
