import ElevenBranch65

namespace SixInput128114.RootEleven
open SynthesisBounds TableRestriction

def group188_3States : List Position := (readCodes 30 0xb76776765665565465a74674974474964564773573763663563463772572762662562462761a61661261961561).map (stepNumber 0xffffffffffffffff nodeState188)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group188_3 : verifiedNodes 0xffffffffffffffff target 7 group188_3States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 14 [], .cut 31 [], .cut 16 [], .cut 28 [], .cut 31 [], .cut 31 [], .cut 31 [], .cut 94 [], .cut 80 [], .cut 31 [], .cut 25 [1088, 2054], .cut 31 [], .cut 31 [], .cut 54 [], .cut 54 [], .cut 31 [], .cut 54 [], .cut 31 [], .cut 88 [2117], .cut 31 [], .cut 31 [], .cut 31 [], .cut 14 [], .cut 31 [], .cut 31 [], .cut 31 [], .cut 31 [], .cut 31 [], .cut 31 [], .cut 31 []] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound188 : excluded 0xffffffffffffffff target 8 nodeState188 :=
  joinSelected (ps := (group188_0States ++ ([nodeState189] ++ (group188_1States ++ ([nodeState191] ++ (group188_2States ++ ([nodeState192] ++ (group188_3States ++ [])))))))) (codes := (readCodes 228 0x92686461a61a82369c61c82361a61a86469c69a82300082392700092792700092782300082300000041600061a61a456000456000000bab4d88234584569274564568234564d89274d645a00041a71561a71571500071545a61a45a45a00045a71500071571500071545a00045a797823795715a2b715715823715797a2b71771545671545aa6e45a45a456456715a6e71515600015670d61a70d70d00070d15661a15615600015670d00070d70d00070d15600015678f82378d70dc3370d70d82370d78fc3370f70d86670d25a45605625a86625a70d45670d70dba7705156715705156ba715670d71570d0e461a61a0a3e3a0a30a361a61a0e4e3ae1a0a30000a300000000000000000000000000000000000000000000000082382300000000000082382300000000000071571500045a45a00071571500045a45a00070d70d00015615600070d70d000156156000000905)) (by decide) (by decide) (by decide +kernel) (verified_append group188_0 (verified_append (show verifiedNodes 0xffffffffffffffff target 7 [nodeState189] from ⟨nodeBound189, True.intro⟩) (verified_append group188_1 (verified_append (show verifiedNodes 0xffffffffffffffff target 7 [nodeState191] from ⟨nodeBound191, True.intro⟩) (verified_append group188_2 (verified_append (show verifiedNodes 0xffffffffffffffff target 7 [nodeState192] from ⟨nodeBound192, True.intro⟩) (verified_append group188_3 (show verifiedNodes 0xffffffffffffffff target 7 [] from True.intro))))))))

def group187_1States : List Position := (readCodes 1 0x550).map (stepNumber 0xffffffffffffffff nodeState187)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group187_1 : verifiedNodes 0xffffffffffffffff target 8 group187_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 55 []] (by decide +kernel)

def nodeState194 : Position := ([0xffffffff, 0xffff0000ffff, 0xff00ff00ff00ff, 0xf0f0f0f0f0f0f0f, 0x3333333333333333, 0x5050505050505050, 0x50505050ffffffff, 0x5555555555555555], 5787213829993660415, 4294967295, 5787213827046133840, 1)

def group194_0States : List Position := (readCodes 8 0xb70870b60760b50750350650).map (stepNumber 0xffffffffffffffff nodeState194)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group194_0 : verifiedNodes 0xffffffffffffffff target 7 group194_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 14 [], .cut 18 [], .cut 18 [], .cut 31 [], .cut 31 [], .cut 31 [], .cut 31 [], .cut 31 []] (by decide +kernel)

def nodeState195 : Position := ([0xffffffff, 0x505000005050, 0xffff0000ffff, 0xff00ff00ff00ff, 0xf0f0f0f0f0f0f0f, 0x3333333333333333, 0x50505050ffffffff, 0x5555555555555555], 88304527626320, 281470681808895, 5787213827046133840, 0)

def group195_0States : List Position := (readCodes 1 0x361).map (stepNumber 0xffffffffffffffff nodeState195)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group195_0 : verifiedNodes 0xffffffffffffffff target 6 group195_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 94 []] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound195 : excluded 0xffffffffffffffff target 7 nodeState195 :=
  joinSelected (ps := (group195_0States ++ [])) (codes := (readCodes 64 0x61ad3661ae3a61a61c61a69a82392792782341641541545586641541586641741541549541a715715716c7a715715c7a79571571571741545a41561515621a155155a7a156156a7a145000927823927823005ba7715ba771570dd15905905d15)) (by decide) (by decide) (by decide +kernel) (verified_append group195_0 (show verifiedNodes 0xffffffffffffffff target 6 [] from True.intro))

def group194_1States : List Position := (readCodes 12 0x652552452771571761661561461751651551).map (stepNumber 0xffffffffffffffff nodeState194)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group194_1 : verifiedNodes 0xffffffffffffffff target 7 group194_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 69 [], .cut 69 [], .cut 81 [2112, 1030], .cut 40 [], .cut 19 [], .cut 14 [], .cut 19 [], .cut 69 [], .cut 81 [2112, 1030], .cut 65 [], .cut 69 [], .cut 65 []] (by decide +kernel)

def nodeState196 : Position := ([0xffffffff, 0xffff0000ffff, 0xff00ff00ff00ff, 0xf0f0f0f0f0f0f0f, 0x3333333333333333, 0x5000500050005000, 0x50505050ffffffff, 0x5555555555555555], 5764695485306654720, 71777214294589695, 5787213827046133840, 3)

def group196_0States : List Position := (readCodes 3 0x365254154).map (stepNumber 0xffffffffffffffff nodeState196)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group196_0 : verifiedNodes 0xffffffffffffffff target 6 group196_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 14 [], .cut 83 [], .cut 104 []] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound196 : excluded 0xffffffffffffffff target 7 nodeState196 :=
  joinSelected (ps := (group196_0States ++ [])) (codes := (readCodes 48 0x145926145e3a34d0001451c514514782392792782382300000082341600500504586600500586620d00700500508514534514545ac7a45a45ac7a71515670d70d156905b0db0d905)) (by decide) (by decide) (by decide +kernel) (verified_append group196_0 (show verifiedNodes 0xffffffffffffffff target 6 [] from True.intro))

def group194_2States : List Position := (readCodes 5 0x572762662562462).map (stepNumber 0xffffffffffffffff nodeState194)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group194_2 : verifiedNodes 0xffffffffffffffff target 7 group194_2States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 84 [], .cut 82 [], .cut 84 [], .cut 82 [], .cut 69 []] (by decide +kernel)

def nodeState197 : Position := ([0xffffffff, 0xffff0000ffff, 0xff00ff00ff00ff, 0xf0f0f0f0f0f0f0f, 0x3333333333333333, 0x5050505050505050, 0x50505050ffffffff, 0x5500550055005500], 6124988953138320640, 71777214294589695, 6148914691236517205, 3)

def group197_0States : List Position := (readCodes 1 0x175).map (stepNumber 0xffffffffffffffff nodeState197)


end SixInput128114.RootEleven
