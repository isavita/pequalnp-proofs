import ElevenBranch6

namespace SixInput128114.RootEleven
open SynthesisBounds TableRestriction

def group23_2States : List Position := (readCodes 4 0xf65e65d65c65).map (stepNumber 0xffffffffffffffff nodeState23)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group23_2 : verifiedNodes 0xffffffffffffffff target 7 group23_2States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 55 [], .cut 24 [], .cut 40 [1027], .cut 24 []] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound23 : excluded 0xffffffffffffffff target 8 nodeState23 :=
  joinSelected (ps := (group23_0States ++ (group23_1States ++ ([nodeState24] ++ (group23_2States ++ []))))) (codes := (readCodes 184 0x864145145000823bb0823000823145145000864bb086300045661a41600000514500500000561a005000456145045000bab823823000005927005000005823005000bab92792300045a14514500071534d34500071514514500045a34d14d000ba7823823000715a2b715000715823715000ba7a2ba2300071500500500045a20d00d00045a00500500071520d205000a7a14514500000061a61a000000145145000a7a61a61a000000823823000a7ac33833000a7a823823000000c33c23000000005005000a7a415415000a7a005005000000415415000a7aba7ba7000000715715000000ba7ba7000a7a715715000000145145000d15926d15000d15145145000000926d16000000000433000000000000)) (by decide) (by decide) (by decide +kernel) (verified_append group23_0 (verified_append group23_1 (verified_append (show verifiedNodes 0xffffffffffffffff target 7 [nodeState24] from ⟨nodeBound24, True.intro⟩) (verified_append group23_2 (show verifiedNodes 0xffffffffffffffff target 7 [] from True.intro)))))

def group1_3States : List Position := (readCodes 2 0xe51d51).map (stepNumber 0xffffffffffffffff nodeState1)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group1_3 : verifiedNodes 0xffffffffffffffff target 8 group1_3States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 55 [], .cut 4 []] (by decide +kernel)

def nodeState26 : Position := ([0xffff, 0xffffffff, 0xffff0000ffff, 0xff00ff00ff00ff, 0xf0f0f0f0f0f0f0f, 0x3333333300000000, 0x5555555555555555], 3689348813882916864, 4294967295, 3689348814741910323, 3)

def group26_0States : List Position := (readCodes 32 0xd62962c62f52b52e52d52c52852f42b42e42d42c42842f32e32a32d32932c32f61e61d61c61d51951551d50950550150).map (stepNumber 0xffffffffffffffff nodeState26)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group26_0 : verifiedNodes 0xffffffffffffffff target 7 group26_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 63 [1061], .cut 4 [], .cut 48 [], .cut 57 [], .cut 4 [], .cut 48 [], .cut 24 [], .cut 28 [], .cut 24 [], .cut 28 [], .cut 24 [], .cut 65 [], .cut 66 [67], .cut 30 [], .cut 2 [], .cut 57 [], .cut 30 [], .cut 14 [], .cut 14 [], .cut 30 [], .cut 32 [], .cut 14 [], .cut 30 [], .cut 24 [], .cut 30 [], .cut 30 [], .cut 30 [], .cut 24 [], .cut 30 [], .cut 56 [], .cut 25 [133, 3142], .cut 30 []] (by decide +kernel)

def group26_1States : List Position := (readCodes 22 0xe64d64c64f54e54d54c54f63e63d63c63f53e53d53c53f43e43d43c43f62e62a62).map (stepNumber 0xffffffffffffffff nodeState26)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group26_1 : verifiedNodes 0xffffffffffffffff target 7 group26_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 2 [], .cut 56 [], .cut 30 [], .cut 14 [], .cut 8 [3107], .cut 65 [], .cut 14 [], .cut 30 [], .cut 65 [], .cut 65 [], .cut 30 [], .cut 65 [], .cut 56 [], .cut 65 [], .cut 8 [3107], .cut 30 [], .cut 14 [], .cut 14 [], .cut 30 [], .cut 14 [], .cut 56 [], .cut 14 []] (by decide +kernel)

def nodeState27 : Position := ([0xffff, 0xffffffff, 0xffff0000ffff, 0xff00ff00ff00ff, 0xf0f0f0f0f0f0f0f, 0x3333333300000000, 0x5050505050505050, 0x5555555555555555], 5787213827046133840, 1085102592571150095, 6148914691236517205, 3)

def group27_0States : List Position := (readCodes 1 0x60).map (stepNumber 0xffffffffffffffff nodeState27)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group27_0 : verifiedNodes 0xffffffffffffffff target 6 group27_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 28 []] (by decide +kernel)

def nodeState28 : Position := ([0xffffffff, 0xffff0000ffff, 0xff00ff00ff00ff, 0xf0f0f0f0f0f0f0f, 0x3333333300000000, 0x505050505050ffff, 0x5555555555555555], 5787213827046178815, 65535, 5787213827046133840, 1)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound28 : excluded 0xffffffffffffffff target 6 nodeState28 :=
  joinSelected (ps := []) (codes := (readCodes 81 0x14561a14561a82414582314582392792782341600500504545600500541500586682300514534514514d45a71571545a71582b82371500500d00520514570d14515515670d70da7a70d83382370d00501500570d705705ba770d145b8d145167023b8db8d433905005866005b8db85b85715b8d70db8d70d423)) (by decide) (by decide) (by decide +kernel) (show verifiedNodes 0xffffffffffffffff target 5 [] from True.intro)

def group27_1States : List Position := (readCodes 1 0x260).map (stepNumber 0xffffffffffffffff nodeState27)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group27_1 : verifiedNodes 0xffffffffffffffff target 6 group27_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 28 []] (by decide +kernel)

def nodeState29 : Position := ([0xffffffff, 0xffff0000ffff, 0xff00ff00ff00ff, 0xf0f0f0f0f0f0f0f, 0x3333333300000000, 0x5050505050500000, 0x5555555555555555], 5787213827046113280, 65535, 5787213827046133840, 3)

def group29_0States : List Position := (readCodes 2 0x251250).map (stepNumber 0xffffffffffffffff nodeState29)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group29_0 : verifiedNodes 0xffffffffffffffff target 5 group29_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 19 [3075], .cut 18 [3109]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound29 : excluded 0xffffffffffffffff target 6 nodeState29 :=
  joinSelected (ps := (group29_0States ++ [])) (codes := (readCodes 75 0x71e82414582314582392792782341600500504541500586682300514534514514d45a71571545a71582b82371500500d00520514521a14515615600070d70d15683382315600505600540505a715156715145023145063023000b8db8dd15005023005164715f95715223156023156423)) (by decide) (by decide) (by decide +kernel) (verified_append group29_0 (show verifiedNodes 0xffffffffffffffff target 5 [] from True.intro))

def group27_2States : List Position := (readCodes 4 0x262162261161).map (stepNumber 0xffffffffffffffff nodeState27)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group27_2 : verifiedNodes 0xffffffffffffffff target 6 group27_2States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 24 [], .cut 28 [], .cut 30 [], .cut 57 []] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound27 : excluded 0xffffffffffffffff target 7 nodeState27 :=
  joinSelected (ps := (group27_0States ++ ([nodeState28] ++ (group27_1States ++ ([nodeState29] ++ (group27_2States ++ [])))))) (codes := (readCodes 26 0x14582461a82361a82392792782300545a71571545aa7a000000a7a433000000433000000000000)) (by decide) (by decide) (by decide +kernel) (verified_append group27_0 (verified_append (show verifiedNodes 0xffffffffffffffff target 6 [nodeState28] from ⟨nodeBound28, True.intro⟩) (verified_append group27_1 (verified_append (show verifiedNodes 0xffffffffffffffff target 6 [nodeState29] from ⟨nodeBound29, True.intro⟩) (verified_append group27_2 (show verifiedNodes 0xffffffffffffffff target 6 [] from True.intro))))))


end SixInput128114.RootEleven
