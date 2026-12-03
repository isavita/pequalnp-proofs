import ElevenBranch31

namespace SixInput128114.RootEleven
open SynthesisBounds TableRestriction

def group95_1States : List Position := (readCodes 7 0x651d51551c51451f50750).map (stepNumber 0xffffffffffffffff nodeState95)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group95_1 : verifiedNodes 0xffffffffffffffff target 7 group95_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 24 [], .cut 31 [], .cut 2 [], .cut 31 [], .cut 58 [], .cut 70 [1060, 3107], .cut 2 []] (by decide +kernel)

def nodeState98 : Position := ([0xffffffff, 0xafaf0000afaf, 0xffff0000ffff, 0xff00ff00ff00ff, 0xf0f0f0f0f0f0f0f, 0x33333333ffffffff, 0x5050505050505050, 0x5555555555555555], 193166154182575, 281470681808895, 5787213827046133840, 2)

def group98_0States : List Position := (readCodes 7 0x372362371171161331131).map (stepNumber 0xffffffffffffffff nodeState98)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group98_0 : verifiedNodes 0xffffffffffffffff target 6 group98_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 21 [], .cut 85 [], .cut 19 [1027], .cut 13 [1059], .cut 22 [], .cut 31 [], .cut 31 []] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound98 : excluded 0xffffffffffffffff target 7 nodeState98 :=
  joinSelected (ps := (group98_0States ++ [])) (codes := (readCodes 60 0x71e61a82361a86382392792782341661a45641582345645692741a71571545a45a71571545a823715715a2371545a45671500070d70d61a00000061a00061a000823927823927866456866456000715000715156905166166905)) (by decide) (by decide) (by decide +kernel) (verified_append group98_0 (show verifiedNodes 0xffffffffffffffff target 6 [] from True.intro))

def group95_2States : List Position := (readCodes 30 0xf65b65765f64e64664d64c64464f54754e54654d54554c54454d53953553f52752e52652d52552c52452f51751).map (stepNumber 0xffffffffffffffff nodeState95)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group95_2 : verifiedNodes 0xffffffffffffffff target 7 group95_2States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 58 [], .cut 31 [], .cut 26 [], .cut 31 [], .cut 79 [], .cut 21 [], .cut 26 [], .cut 85 [], .cut 79 [], .cut 31 [], .cut 12 [], .cut 88 [1061], .cut 12 [], .cut 12 [], .cut 31 [], .cut 22 [], .cut 22 [], .cut 12 [], .cut 31 [], .cut 22 [], .cut 22 [], .cut 12 [], .cut 31 [], .cut 22 [], .cut 12 [], .cut 31 [], .cut 22 [], .cut 22 [], .cut 22 [], .cut 22 []] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound95 : excluded 0xffffffffffffffff target 8 nodeState95 :=
  joinSelected (ps := (group95_0States ++ ([nodeState96] ++ (group95_1States ++ ([nodeState98] ++ (group95_2States ++ [])))))) (codes := (readCodes 88 0x14500086461a61a00082300082300082361a61a00086400086300082300082300092700092700092700092700082300082300000000000500045a00045a00071500071500071500071500045a00045a00015600015600070d00070d00070d00070d000156000156000166000166000905000905000905000905000166000166)) (by decide) (by decide) (by decide +kernel) (verified_append group95_0 (verified_append (show verifiedNodes 0xffffffffffffffff target 7 [nodeState96] from ⟨nodeBound96, True.intro⟩) (verified_append group95_1 (verified_append (show verifiedNodes 0xffffffffffffffff target 7 [nodeState98] from ⟨nodeBound98, True.intro⟩) (verified_append group95_2 (show verifiedNodes 0xffffffffffffffff target 7 [] from True.intro))))))

def group71_9States : List Position := (readCodes 4 0xf54e54d54c54).map (stepNumber 0xffffffffffffffff nodeState71)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group71_9 : verifiedNodes 0xffffffffffffffff target 8 group71_9States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 106 [], .cut 47 [], .cut 106 [], .cut 47 []] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound71 : excluded 0xffffffffffffffff target 9 nodeState71 :=
  joinSelected (ps := (group71_0States ++ ([nodeState72] ++ (group71_1States ++ ([nodeState77] ++ (group71_2States ++ ([nodeState84] ++ (group71_3States ++ ([nodeState86] ++ (group71_4States ++ ([nodeState88] ++ (group71_5States ++ ([nodeState90] ++ (group71_6States ++ ([nodeState92] ++ (group71_7States ++ ([nodeState93] ++ (group71_8States ++ ([nodeState95] ++ (group71_9States ++ [])))))))))))))))))))) (codes := (readCodes 180 0x864145145000823bb0823000823145145000864bb086300045661a41600000514500500000561a005000456145045000bab823823000005927005000005823005000bab92792300045a14514500071534d34500071514514500045a34d14d000ba7823823000715a2b715000715823715000ba7a2ba2300071500500500045a20d00d00045a00500500071520d20500015614514500070d61a70d00070d14514500015661a15500000082382300070dc3370d00070d82370d000000c33c2300070d00500500025a41501500025a00500500070d41540500070dba7705000156715705000156ba715600070d71570d000166145145000905926905000905145145000166926d16000000000b8d)) (by decide) (by decide) (by decide +kernel) (verified_append group71_0 (verified_append (show verifiedNodes 0xffffffffffffffff target 8 [nodeState72] from ⟨nodeBound72, True.intro⟩) (verified_append group71_1 (verified_append (show verifiedNodes 0xffffffffffffffff target 8 [nodeState77] from ⟨nodeBound77, True.intro⟩) (verified_append group71_2 (verified_append (show verifiedNodes 0xffffffffffffffff target 8 [nodeState84] from ⟨nodeBound84, True.intro⟩) (verified_append group71_3 (verified_append (show verifiedNodes 0xffffffffffffffff target 8 [nodeState86] from ⟨nodeBound86, True.intro⟩) (verified_append group71_4 (verified_append (show verifiedNodes 0xffffffffffffffff target 8 [nodeState88] from ⟨nodeBound88, True.intro⟩) (verified_append group71_5 (verified_append (show verifiedNodes 0xffffffffffffffff target 8 [nodeState90] from ⟨nodeBound90, True.intro⟩) (verified_append group71_6 (verified_append (show verifiedNodes 0xffffffffffffffff target 8 [nodeState92] from ⟨nodeBound92, True.intro⟩) (verified_append group71_7 (verified_append (show verifiedNodes 0xffffffffffffffff target 8 [nodeState93] from ⟨nodeBound93, True.intro⟩) (verified_append group71_8 (verified_append (show verifiedNodes 0xffffffffffffffff target 8 [nodeState95] from ⟨nodeBound95, True.intro⟩) (verified_append group71_9 (show verifiedNodes 0xffffffffffffffff target 8 [] from True.intro))))))))))))))))))))

def group0_2States : List Position := (readCodes 2 0xe40d40).map (stepNumber 0xffffffffffffffff nodeState0)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group0_2 : verifiedNodes 0xffffffffffffffff target 9 group0_2States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 106 [], .cut 107 []] (by decide +kernel)

def nodeState99 : Position := ([0xffffffff, 0xffff0000ffff, 0xff00ff00ff00ff, 0xf0f0f0f0f0f0f0f, 0x3333333300000000, 0x5555555555555555], 3689348813882916864, 4294967295, 3689348814741910323, 3)

def group99_0States : List Position := (readCodes 3 0xd40940540).map (stepNumber 0xffffffffffffffff nodeState99)


end SixInput128114.RootEleven
