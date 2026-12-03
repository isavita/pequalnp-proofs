import ElevenBranch3

namespace SixInput128114.RootEleven
open SynthesisBounds TableRestriction

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group16_0 : verifiedNodes 0xffffffffffffffff target 7 group16_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 44 [], .cut 19 [], .cut 19 [], .cut 44 [], .cut 53 [], .cut 54 [], .cut 54 [], .cut 53 [], .cut 4 [], .cut 55 [3075], .cut 4 [], .cut 55 [3075], .cut 56 []] (by decide +kernel)

def nodeState17 : Position := ([0xffffffff, 0xffff0000ffff, 0xff00ff00ff00ff, 0xf0f0f0f0f0f0f0f, 0x33333333ffffffff, 0x5555555555550000, 0x5555555555555555], 3689348818177884159, 4294967295, 3689348814741910323, 1)

def group17_0States : List Position := (readCodes 32 0x454763563753653553453752652552452a61661961461751a51651251951551451b41841660460750650550450b40740).map (stepNumber 0xffffffffffffffff nodeState17)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group17_0 : verifiedNodes 0xffffffffffffffff target 6 group17_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 56 [], .cut 31 [], .cut 19 [1027], .cut 29 [1028], .cut 28 [], .cut 24 [], .cut 28 [], .cut 28 [], .cut 31 [], .cut 31 [], .cut 24 [], .cut 29 [1028], .cut 31 [], .cut 24 [], .cut 24 [], .cut 31 [], .cut 19 [1027], .cut 31 [], .cut 31 [], .cut 23 [], .cut 31 [], .cut 26 [], .cut 27 [1060], .cut 26 [], .cut 34 [1061], .cut 20 [1060], .cut 40 [1027], .cut 20 [1060], .cut 31 [], .cut 40 [1027], .cut 31 [], .cut 30 []] (by decide +kernel)

def group17_1States : List Position := (readCodes 7 0xb65765664464754654554).map (stepNumber 0xffffffffffffffff nodeState17)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group17_1 : verifiedNodes 0xffffffffffffffff target 6 group17_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 29 [1028], .cut 31 [], .cut 22 [], .cut 31 [], .cut 31 [], .cut 28 [], .cut 28 []] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound17 : excluded 0xffffffffffffffff target 7 nodeState17 :=
  joinSelected (ps := (group17_0States ++ (group17_1States ++ []))) (codes := (readCodes 198 0x61a864145145823000823823145145864000864864000864823000823823000823864000864456000456005145005005000005456145045005000005415000415415000415005000005bab823823005927005005823005bab92792345a14514571534d34571514514545a34d14d45a00045a71500071571500071545a00045aba7823823715a2b715715823715ba7a2ba2371500500545a20d00d45a00500571520d20515614514500000021a00014514515600015615600015600000000000000070d15600070d000823823156c33156156823156000c33c2315600500525a41541525a00500515641541525aba705a156715715156ba715625a715715166145145d15000d15d15145145166000166166000166d15000d15d15000905166000905000000064)) (by decide) (by decide) (by decide +kernel) (verified_append group17_0 (verified_append group17_1 (show verifiedNodes 0xffffffffffffffff target 6 [] from True.intro)))

def group16_1States : List Position := (readCodes 2 0xe40d40).map (stepNumber 0xffffffffffffffff nodeState16)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group16_1 : verifiedNodes 0xffffffffffffffff target 7 group16_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 31 [], .cut 31 []] (by decide +kernel)

def nodeState18 : Position := ([0xffffffff, 0xffff0000ffff, 0xff00ff00ff00ff, 0xf0f0f0f0f0f0f0f, 0x3333333300000000, 0x5555555555550000, 0x5555555555555555], 3689348813882916864, 4294967295, 3689348814741910323, 3)

def group18_0States : List Position := (readCodes 26 0x653553453752652552452a61661961461751a51651251951551451660460750650550450940540).map (stepNumber 0xffffffffffffffff nodeState18)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group18_0 : verifiedNodes 0xffffffffffffffff target 6 group18_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 31 [], .cut 31 [], .cut 19 [3075], .cut 29 [3076], .cut 30 [], .cut 43 [], .cut 28 [], .cut 28 [], .cut 24 [], .cut 29 [3076], .cut 43 [67], .cut 24 [], .cut 24 [], .cut 2 [], .cut 43 [], .cut 56 [], .cut 43 [67], .cut 56 [], .cut 43 [67], .cut 26 [], .cut 27 [3108], .cut 26 [], .cut 34 [3109], .cut 20 [3108], .cut 40 [3075], .cut 20 [3108]] (by decide +kernel)

def nodeState19 : Position := ([0xffffffff, 0xffff0000ffff, 0xff00ff00ff00ff, 0xf0f0f0f0f0f0f0f, 0x3333333300000000, 0x5050505050500000, 0x5555555555555555], 5787213827046113280, 1085102592571150095, 6148914691236495360, 3)

def group19_0States : List Position := (readCodes 2 0x251250).map (stepNumber 0xffffffffffffffff nodeState19)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group19_0 : verifiedNodes 0xffffffffffffffff target 5 group19_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 19 [3075], .cut 18 [3109]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound19 : excluded 0xffffffffffffffff target 6 nodeState19 :=
  joinSelected (ps := (group19_0States ++ [])) (codes := (readCodes 26 0x71e82414582314582392792782341600500504541545a71571545a15600070d70d023000b8db8d)) (by decide) (by decide) (by decide +kernel) (verified_append group19_0 (show verifiedNodes 0xffffffffffffffff target 5 [] from True.intro))

def group18_1States : List Position := (readCodes 1 0x563).map (stepNumber 0xffffffffffffffff nodeState18)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group18_1 : verifiedNodes 0xffffffffffffffff target 6 group18_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 56 []] (by decide +kernel)

def nodeState20 : Position := ([0xffffffff, 0xffff0000ffff, 0xff00ff00ff00ff, 0xf0f0f0f0f0f0f0f, 0x3333333300000000, 0x5050505050505050, 0x5555555555550000], 5787213827046133840, 1085102592571150095, 6148914691236517205, 3)

def group20_0States : List Position := (readCodes 3 0x165251250).map (stepNumber 0xffffffffffffffff nodeState20)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group20_0 : verifiedNodes 0xffffffffffffffff target 5 group20_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 28 [], .cut 57 [], .cut 20 [3108]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound20 : excluded 0xffffffffffffffff target 6 nodeState20 :=
  joinSelected (ps := (group20_0States ++ [])) (codes := (readCodes 25 0x14561a00014582461a82361a82314592714500514534514514d145000145156145000145024)) (by decide) (by decide) (by decide +kernel) (verified_append group20_0 (show verifiedNodes 0xffffffffffffffff target 5 [] from True.intro))

def group18_2States : List Position := (readCodes 8 0xb65765764564754654554454).map (stepNumber 0xffffffffffffffff nodeState18)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group18_2 : verifiedNodes 0xffffffffffffffff target 6 group18_2States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 43 [], .cut 56 [], .cut 29 [3076], .cut 58 [], .cut 56 [], .cut 56 [], .cut 28 [], .cut 28 []] (by decide +kernel)


end SixInput128114.RootEleven
