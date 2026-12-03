import ElevenBranch23

namespace SixInput128114.RootEleven
open SynthesisBounds TableRestriction

def group72_2States : List Position := (readCodes 32 0xc43f62e62d62c62f52b52e52d52c52852f42e42d42c42f32e32d32c32f61761e61a61d61961561f60b60760f50b50750).map (stepNumber 0xffffffffffffffff nodeState72)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group72_2 : verifiedNodes 0xffffffffffffffff target 7 group72_2States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 4 [], .cut 55 [], .cut 31 [], .cut 24 [], .cut 24 [], .cut 24 [], .cut 24 [], .cut 55 [], .cut 24 [], .cut 4 [], .cut 28 [], .cut 24 [], .cut 24 [], .cut 65 [], .cut 94 [], .cut 80 [], .cut 65 [], .cut 14 [], .cut 94 [], .cut 80 [], .cut 14 [], .cut 2 [], .cut 80 [], .cut 24 [], .cut 24 [], .cut 55 [], .cut 94 [], .cut 31 [], .cut 94 [], .cut 80 [], .cut 31 [], .cut 14 []] (by decide +kernel)

def nodeState75 : Position := ([0x55555555, 0xffffffff, 0xffff0000ffff, 0xff00ff00ff00ff, 0xf0f0f0f0f0f0f0f, 0xfff0fff0fff0fff, 0x33333333ffffffff, 0x5555555555555555], 1152657617789587455, 71777214294589695, 1085102592571150095, 1)

def group75_0States : List Position := (readCodes 4 0x350250150050).map (stepNumber 0xffffffffffffffff nodeState75)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group75_0 : verifiedNodes 0xffffffffffffffff target 6 group75_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 28 [], .cut 27 [1060], .cut 34 [1061], .cut 85 []] (by decide +kernel)

def nodeState76 : Position := ([0x55555555, 0xffffffff, 0xffff0000ffff, 0xff00ff00ff00ff, 0x33303330fff0fff, 0xf0f0f0f0f0f0f0f, 0x5555555555555555], 230531523772616703, 1152657617789587455, 3689348818177884159, 0)

def group76_0States : List Position := (readCodes 2 0x340140).map (stepNumber 0xffffffffffffffff nodeState76)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group76_0 : verifiedNodes 0xffffffffffffffff target 5 group76_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 27 [1060], .cut 43 []] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound76 : excluded 0xffffffffffffffff target 6 nodeState76 :=
  joinSelected (ps := (group76_0States ++ [])) (codes := (readCodes 24 0x82482382386300520d00592371571545aa2370d15615670d064823166823000823000823)) (by decide) (by decide) (by decide +kernel) (verified_append group76_0 (show verifiedNodes 0xffffffffffffffff target 5 [] from True.intro))

def group75_1States : List Position := (readCodes 1 0x265).map (stepNumber 0xffffffffffffffff nodeState75)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group75_1 : verifiedNodes 0xffffffffffffffff target 6 group75_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 24 []] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound75 : excluded 0xffffffffffffffff target 7 nodeState75 :=
  joinSelected (ps := (group75_0States ++ ([nodeState76] ++ (group75_1States ++ [])))) (codes := (readCodes 44 0x824823823863926b2e926b2e82300082300045600500545682300500592320d45ab2e92645a82345a45aa2371500545a70d15615670d36e16616636e000000000000)) (by decide) (by decide) (by decide +kernel) (verified_append group75_0 (verified_append (show verifiedNodes 0xffffffffffffffff target 6 [nodeState76] from ⟨nodeBound76, True.intro⟩) (verified_append group75_1 (show verifiedNodes 0xffffffffffffffff target 6 [] from True.intro))))

def group72_3States : List Position := (readCodes 22 0xf65e65d65c65f64e64d64c64f54e54d54c54f63e63d63c63f53e53d53c53f43e43).map (stepNumber 0xffffffffffffffff nodeState72)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group72_3 : verifiedNodes 0xffffffffffffffff target 7 group72_3States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 65 [], .cut 14 [], .cut 65 [], .cut 24 [], .cut 24 [], .cut 65 [], .cut 31 [], .cut 51 [1028], .cut 65 [], .cut 31 [], .cut 14 [], .cut 24 [], .cut 24 [], .cut 14 [], .cut 31 [], .cut 51 [1028], .cut 14 [], .cut 31 [], .cut 31 [], .cut 24 [], .cut 31 [], .cut 24 []] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound72 : excluded 0xffffffffffffffff target 8 nodeState72 :=
  joinSelected (ps := (group72_0States ++ ([nodeState73] ++ (group72_1States ++ ([nodeState74] ++ (group72_2States ++ ([nodeState75] ++ (group72_3States ++ [])))))))) (codes := (readCodes 232 0x864926824000823bb0823000823926823000864bb0863000456e3a456000005926005000005e3a005000456926456000bab823823000005927005000005823005000bab92792300045a92645a000715b2e71500071592671500045ab2e45a000ba7823823000715a2b715000715823715000ba7a2ba2300071500500500045a20d00d00045a00500500071520d20500015692615600070dd3670d00070d92670d000156d3615600000082382300070dc3370d00070d82370d000000c33c2300070d00500500025a41501500025a00500500070d41540500070dba7705000156715705000156ba715600070d71570d000166000166000000926926000000000d1600000000014500000000000000000000500500000045645600000000500500000045645600000071571500000045a45a00000071571500000045a45a00000070d70d00000015615600000070d70d000000156156000000000905)) (by decide) (by decide) (by decide +kernel) (verified_append group72_0 (verified_append (show verifiedNodes 0xffffffffffffffff target 7 [nodeState73] from ⟨nodeBound73, True.intro⟩) (verified_append group72_1 (verified_append (show verifiedNodes 0xffffffffffffffff target 7 [nodeState74] from ⟨nodeBound74, True.intro⟩) (verified_append group72_2 (verified_append (show verifiedNodes 0xffffffffffffffff target 7 [nodeState75] from ⟨nodeBound75, True.intro⟩) (verified_append group72_3 (show verifiedNodes 0xffffffffffffffff target 7 [] from True.intro))))))))

def group71_1States : List Position := (readCodes 1 0xd50).map (stepNumber 0xffffffffffffffff nodeState71)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group71_1 : verifiedNodes 0xffffffffffffffff target 8 group71_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 55 []] (by decide +kernel)

def nodeState77 : Position := ([0xaaaaaaaa, 0xffffffff, 0xffff0000ffff, 0xff00ff00ff00ff, 0xf0f0f0f0f0f0f0f, 0x33333333ffffffff, 0x5555555555555555], 2863311530, 4294967295, 6148914691236517205, 2)

def group77_0States : List Position := (readCodes 21 0xc40840f30b30e30a30d30930c30830f20b20e20a20d20920c20820f10b10710).map (stepNumber 0xffffffffffffffff nodeState77)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group77_0 : verifiedNodes 0xffffffffffffffff target 7 group77_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 4 [], .cut 4 [], .cut 28 [], .cut 4 [], .cut 29 [1028], .cut 58 [], .cut 19 [1027], .cut 58 [], .cut 29 [1028], .cut 2 [], .cut 19 [1027], .cut 26 [], .cut 29 [1028], .cut 79 [], .cut 84 [1027], .cut 79 [], .cut 29 [1028], .cut 26 [], .cut 84 [1027], .cut 22 [], .cut 29 [1028]] (by decide +kernel)


end SixInput128114.RootEleven
