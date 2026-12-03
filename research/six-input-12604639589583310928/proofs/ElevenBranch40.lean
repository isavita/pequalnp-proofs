import ElevenBranch39

namespace SixInput128114.RootEleven
open SynthesisBounds TableRestriction

def group116_3States : List Position := (readCodes 3 0x651d51551).map (stepNumber 0xffffffffffffffff nodeState116)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group116_3 : verifiedNodes 0xffffffffffffffff target 7 group116_3States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 30 [], .cut 56 [], .cut 2 []] (by decide +kernel)

def nodeState122 : Position := ([0xffffffff, 0xafaf0000afaf, 0xffff0000ffff, 0xff00ff00ff00ff, 0xf0f0f0f0f0f0f0f, 0x3333333300000000, 0x5050505050505050, 0x5555555555555555], 193166154182575, 281470681808895, 5787213827046133840, 2)

def group122_0States : List Position := (readCodes 7 0x372362371171161331131).map (stepNumber 0xffffffffffffffff nodeState122)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group122_0 : verifiedNodes 0xffffffffffffffff target 6 group122_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 5 [3109, 3107], .cut 105 [], .cut 19 [3075], .cut 43 [], .cut 33 [], .cut 56 [], .cut 32 []] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound122 : excluded 0xffffffffffffffff target 7 nodeState122 :=
  joinSelected (ps := (group122_0States ++ [])) (codes := (readCodes 60 0x71e82461a82361a82392792782341661a45641545686682345641a71571545a45a71571545a71582b82371571545a45671500070d70d61a00000061a00061a000823927823927866456866456000715000715156b8d023023b8d)) (by decide) (by decide) (by decide +kernel) (verified_append group122_0 (show verifiedNodes 0xffffffffffffffff target 6 [] from True.intro))

def group116_4States : List Position := (readCodes 28 0xf65b65765f64e64d64c64f54754e54654d54554c54454d53953553f52752e52652d52552c52452f51751).map (stepNumber 0xffffffffffffffff nodeState116)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group116_4 : verifiedNodes 0xffffffffffffffff target 7 group116_4States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 30 [], .cut 56 [], .cut 65 [], .cut 105 [], .cut 7 [3108], .cut 66 [3073], .cut 65 [], .cut 105 [], .cut 111 [3109], .cut 66 [3073], .cut 43 [], .cut 43 [], .cut 43 [], .cut 43 [], .cut 43 [], .cut 103 [3073], .cut 103 [3073], .cut 43 [], .cut 43 [], .cut 103 [3073], .cut 103 [3073], .cut 43 [], .cut 43 [], .cut 43 [], .cut 43 [], .cut 33 [], .cut 33 [], .cut 33 []] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound116 : excluded 0xffffffffffffffff target 8 nodeState116 :=
  joinSelected (ps := (group116_0States ++ ([nodeState117] ++ (group116_1States ++ ([nodeState120] ++ (group116_2States ++ ([nodeState121] ++ (group116_3States ++ ([nodeState122] ++ (group116_4States ++ [])))))))))) (codes := (readCodes 88 0x145000864e3a82400082361a61a000823e3a82300086461a61a00082300082300092700092700092700092700082300082300000000000500045a00045a00071500071500071500071500045a00045a00015600015600070d00070d00070d00070d000156000156000023000023000b8d000b8d000b8d000b8d000023000023)) (by decide) (by decide) (by decide +kernel) (verified_append group116_0 (verified_append (show verifiedNodes 0xffffffffffffffff target 7 [nodeState117] from ⟨nodeBound117, True.intro⟩) (verified_append group116_1 (verified_append (show verifiedNodes 0xffffffffffffffff target 7 [nodeState120] from ⟨nodeBound120, True.intro⟩) (verified_append group116_2 (verified_append (show verifiedNodes 0xffffffffffffffff target 7 [nodeState121] from ⟨nodeBound121, True.intro⟩) (verified_append group116_3 (verified_append (show verifiedNodes 0xffffffffffffffff target 7 [nodeState122] from ⟨nodeBound122, True.intro⟩) (verified_append group116_4 (show verifiedNodes 0xffffffffffffffff target 7 [] from True.intro))))))))))

def group99_7States : List Position := (readCodes 4 0xf54e54d54c54).map (stepNumber 0xffffffffffffffff nodeState99)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group99_7 : verifiedNodes 0xffffffffffffffff target 8 group99_7States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 45 [], .cut 103 [], .cut 45 [], .cut 103 []] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound99 : excluded 0xffffffffffffffff target 9 nodeState99 :=
  joinSelected (ps := (group99_0States ++ ([nodeState100] ++ (group99_1States ++ ([nodeState107] ++ (group99_2States ++ ([nodeState110] ++ (group99_3States ++ ([nodeState111] ++ (group99_4States ++ ([nodeState112] ++ (group99_5States ++ ([nodeState114] ++ (group99_6States ++ ([nodeState116] ++ (group99_7States ++ [])))))))))))))))) (codes := (readCodes 180 0x86492682400082314514500082392682300086414514500045661a41600000514500500000561a00500045614504500000582300500086692786600086682382300000592700500045a14514500071534d34500071514514500045a34d14d000715823715000c7aa2b82b000c7a823823000715a2b71500071500500500045a20d00d00045a00500500071520d20500015614514500070d61a70d00070d14514500015661a15500070d82370d000a7ac33833000a7a82382300070dc3370d00070d00500500025a41501500025a00500500070d41540500070dba7705000156715705000156ba715600070d71570d000064145145000b8d926b8d000b8d145145000064926f9e000000000905)) (by decide) (by decide) (by decide +kernel) (verified_append group99_0 (verified_append (show verifiedNodes 0xffffffffffffffff target 8 [nodeState100] from ⟨nodeBound100, True.intro⟩) (verified_append group99_1 (verified_append (show verifiedNodes 0xffffffffffffffff target 8 [nodeState107] from ⟨nodeBound107, True.intro⟩) (verified_append group99_2 (verified_append (show verifiedNodes 0xffffffffffffffff target 8 [nodeState110] from ⟨nodeBound110, True.intro⟩) (verified_append group99_3 (verified_append (show verifiedNodes 0xffffffffffffffff target 8 [nodeState111] from ⟨nodeBound111, True.intro⟩) (verified_append group99_4 (verified_append (show verifiedNodes 0xffffffffffffffff target 8 [nodeState112] from ⟨nodeBound112, True.intro⟩) (verified_append group99_5 (verified_append (show verifiedNodes 0xffffffffffffffff target 8 [nodeState114] from ⟨nodeBound114, True.intro⟩) (verified_append group99_6 (verified_append (show verifiedNodes 0xffffffffffffffff target 8 [nodeState116] from ⟨nodeBound116, True.intro⟩) (verified_append group99_7 (show verifiedNodes 0xffffffffffffffff target 8 [] from True.intro))))))))))))))))

def group0_3States : List Position := (readCodes 1 0xf40).map (stepNumber 0xffffffffffffffff nodeState0)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group0_3 : verifiedNodes 0xffffffffffffffff target 9 group0_3States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 103 []] (by decide +kernel)

def nodeState123 : Position := ([0x55555555, 0xffffffff, 0xffff0000ffff, 0xff00ff00ff00ff, 0xf0f0f0f0f0f0f0f, 0x3333333333333333, 0x5555555555555555], 1431655765, 4294967295, 6148914691236517205, 0)

def group123_0States : List Position := (readCodes 21 0xc40840f30b30e30a30d30930c30830f20b20e20a20d20920c20820f10b10710).map (stepNumber 0xffffffffffffffff nodeState123)


end SixInput128114.RootEleven
