import ElevenBranch68

namespace SixInput128114.RootEleven
open SynthesisBounds TableRestriction

def group201_1States : List Position := (readCodes 13 0x663563463772572762662562462b71871b61761).map (stepNumber 0xffffffffffffffff nodeState201)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group201_1 : verifiedNodes 0xffffffffffffffff target 7 group201_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 14 [], .cut 31 [], .cut 31 [], .cut 31 [], .cut 80 [], .cut 69 [], .cut 69 [], .cut 94 [], .cut 69 [], .cut 81 [2112, 2054], .cut 104 [], .cut 69 [], .cut 69 []] (by decide +kernel)

def nodeState204 : Position := ([0xafafafaf, 0xffffffff, 0xffff0000ffff, 0xff00ff00ff00ff, 0xf0f0f0f0f0f0f0f, 0x3333333333333333, 0x5000500050005000, 0x5555555555555555], 5764695485306654720, 71777214294589695, 5787213827046133840, 3)

def group204_0States : List Position := (readCodes 3 0x265165160).map (stepNumber 0xffffffffffffffff nodeState204)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group204_0 : verifiedNodes 0xffffffffffffffff target 6 group204_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 65 [], .cut 14 [], .cut 83 []] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound204 : excluded 0xffffffffffffffff target 7 nodeState204 :=
  joinSelected (ps := (group204_0States ++ [])) (codes := (readCodes 32 0xb2e61a61c61a69a82300000082341641661a456bab4584564564d641a41a92645a71515670d70d156905b0db0d905000)) (by decide) (by decide) (by decide +kernel) (verified_append group204_0 (show verifiedNodes 0xffffffffffffffff target 6 [] from True.intro))

def group201_2States : List Position := (readCodes 1 0x573).map (stepNumber 0xffffffffffffffff nodeState201)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group201_2 : verifiedNodes 0xffffffffffffffff target 7 group201_2States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 69 []] (by decide +kernel)

def nodeState205 : Position := ([0xafafafaf, 0xffffffff, 0xffff0000ffff, 0xff00ff00ff00ff, 0xf0f0f0f0f0f0f0f, 0x3333333333333333, 0x5050505050505050, 0x5500550055005500], 6124988953138320640, 71777214294589695, 6148914691236517205, 3)

def group205_0States : List Position := (readCodes 1 0x176).map (stepNumber 0xffffffffffffffff nodeState205)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group205_0 : verifiedNodes 0xffffffffffffffff target 6 group205_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 14 []] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound205 : excluded 0xffffffffffffffff target 7 nodeState205 :=
  joinSelected (ps := (group205_0States ++ [])) (codes := (readCodes 34 0x92661a00061a61a61c61a69a82392792682341661e61a416bab41841641649671515670d70d156905b0db0d90561ae3a61ae3a)) (by decide) (by decide) (by decide +kernel) (verified_append group205_0 (show verifiedNodes 0xffffffffffffffff target 6 [] from True.intro))

def group201_3States : List Position := (readCodes 12 0xb76776765665565465a74674974474964564).map (stepNumber 0xffffffffffffffff nodeState201)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group201_3 : verifiedNodes 0xffffffffffffffff target 7 group201_3States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 69 [], .cut 69 [], .cut 14 [], .cut 69 [], .cut 14 [], .cut 69 [], .cut 83 [], .cut 14 [], .cut 69 [], .cut 14 [], .cut 14 [], .cut 14 []] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound201 : excluded 0xffffffffffffffff target 8 nodeState201 :=
  joinSelected (ps := (group201_0States ++ ([nodeState202] ++ (group201_1States ++ ([nodeState204] ++ (group201_2States ++ ([nodeState205] ++ (group201_3States ++ [])))))))) (codes := (readCodes 240 0x92686461a61a82369c61c82361a61a86469c69a82300082392700092792700092782300082300000041600061a61a456000456000000bab4d88234584569274564568234564d89274d645a00041a71561a71571500071545a61a45a45a00045a71500071571500071545a00045a797823795715a2b715715823715797a2b71771545671545aa6e45a45a456456715a6e71515600015670d61a70d70d00070d15661a15615600015670d00070d70d00070d15600015678f82378d70dc3370d70d82370d78fc3370f70d86670d25a45605625a86625a70d45670d70dba7705156715705156ba715670d71570d00061a61a905e3a90590561a905000e3ae3a00000000000061a61a000e3ae3a00061a61a000e3ae3a00000000000000000000082382300000000000082382300045645600086686600045645600086686600045a45a00071571500045a45a00071571500015615600070d70d00015615600070d70d0000000a3)) (by decide) (by decide) (by decide +kernel) (verified_append group201_0 (verified_append (show verifiedNodes 0xffffffffffffffff target 7 [nodeState202] from ⟨nodeBound202, True.intro⟩) (verified_append group201_1 (verified_append (show verifiedNodes 0xffffffffffffffff target 7 [nodeState204] from ⟨nodeBound204, True.intro⟩) (verified_append group201_2 (verified_append (show verifiedNodes 0xffffffffffffffff target 7 [nodeState205] from ⟨nodeBound205, True.intro⟩) (verified_append group201_3 (show verifiedNodes 0xffffffffffffffff target 7 [] from True.intro))))))))

def group187_2States : List Position := (readCodes 1 0x750).map (stepNumber 0xffffffffffffffff nodeState187)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group187_2 : verifiedNodes 0xffffffffffffffff target 8 group187_2States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 61 []] (by decide +kernel)

def nodeState206 : Position := ([0xffffffff, 0xffff0000ffff, 0xff00ff00ff00ff, 0xf0f0f0f0f0f0f0f, 0x3333333333333333, 0x5050505000000000, 0x5050505050505050, 0x5555555555555555], 5787213825698693120, 4294967295, 5787213827046133840, 3)

def group206_0States : List Position := (readCodes 12 0x561461751a51651251951551151451950550).map (stepNumber 0xffffffffffffffff nodeState206)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group206_0 : verifiedNodes 0xffffffffffffffff target 7 group206_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 14 [], .cut 31 [], .cut 31 [], .cut 72 [3074], .cut 19 [], .cut 31 [], .cut 73 [3074], .cut 40 [], .cut 31 [], .cut 19 [], .cut 31 [], .cut 70 [3074, 3077]] (by decide +kernel)

def nodeState207 : Position := ([0xffffffff, 0xafaf0000afaf, 0xffff0000ffff, 0xff00ff00ff00ff, 0xf0f0f0f0f0f0f0f, 0x3333333333333333, 0x5050505000000000, 0x5555555555555555], 193166154182575, 281470681808895, 5787213827046133840, 2)

def group207_0States : List Position := (readCodes 5 0x372371161331131).map (stepNumber 0xffffffffffffffff nodeState207)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group207_0 : verifiedNodes 0xffffffffffffffff target 6 group207_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 54 [], .cut 65 [], .cut 94 [], .cut 31 [], .cut 31 []] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound207 : excluded 0xffffffffffffffff target 7 nodeState207 :=
  joinSelected (ps := (group207_0States ++ [])) (codes := (readCodes 60 0xd3661a61c61a69a823927927823416415415455fbb41741541549541a715715716715ba7ba771579571571571741545a41561500070d70d61a00061a1451450008239278239270050058664150007150007151564b30a30a34b3)) (by decide) (by decide) (by decide +kernel) (verified_append group207_0 (show verifiedNodes 0xffffffffffffffff target 6 [] from True.intro))


end SixInput128114.RootEleven
