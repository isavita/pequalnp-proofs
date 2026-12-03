import ElevenBranch59

namespace SixInput128114.RootEleven
open SynthesisBounds TableRestriction

def group174_0States : List Position := (readCodes 8 0x265065360160350250150050).map (stepNumber 0xffffffffffffffff nodeState174)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group174_0 : verifiedNodes 0xffffffffffffffff target 6 group174_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 28 [], .cut 27 [], .cut 29 [], .cut 65 [], .cut 22 [], .cut 33 [], .cut 83 [], .cut 14 []] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound174 : excluded 0xffffffffffffffff target 7 nodeState174 :=
  joinSelected (ps := (group174_0States ++ [])) (codes := (readCodes 82 0x61a61c61a69a61ab2e61ab2e82300082300041641661a4564584564564d6bab41a41a92645a45c45a45a4da71545645aa6615670d70d15678d70d70d70f70d15615670d70d05625a70d70d15615670d61a90590592661a92614514500082300082300000000000000500545686645ac7a45ac7a15670d15670d0a3)) (by decide) (by decide) (by decide +kernel) (verified_append group174_0 (show verifiedNodes 0xffffffffffffffff target 6 [] from True.intro))

def group173_1States : List Position := (readCodes 32 0xa64664264964564164864464064b54a54654254954854454054963563762a62662262962562162462761661561461760).map (stepNumber 0xffffffffffffffff nodeState173)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group173_1 : verifiedNodes 0xffffffffffffffff target 7 group173_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 14 [], .cut 54 [], .cut 13 [], .cut 15 [], .cut 13 [], .cut 26 [], .cut 27 [], .cut 27 [], .cut 82 [], .cut 85 [], .cut 26 [], .cut 69 [], .cut 27 [], .cut 84 [], .cut 84 [], .cut 127 [3074], .cut 82 [], .cut 43 [], .cut 22 [], .cut 12 [], .cut 82 [], .cut 22 [], .cut 43 [], .cut 26 [], .cut 26 [], .cut 84 [], .cut 29 [], .cut 27 [], .cut 29 [], .cut 85 [], .cut 82 [], .cut 69 []] (by decide +kernel)

def group173_2States : List Position := (readCodes 17 0xb76776765665565465b74a74674274974874474074b64764364).map (stepNumber 0xffffffffffffffff nodeState173)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group173_2 : verifiedNodes 0xffffffffffffffff target 7 group173_2States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 34 [], .cut 27 [], .cut 82 [], .cut 85 [], .cut 82 [], .cut 31 [], .cut 29 [], .cut 85 [], .cut 82 [], .cut 29 [], .cut 82 [], .cut 33 [], .cut 22 [], .cut 33 [], .cut 22 [], .cut 20 [], .cut 20 []] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound173 : excluded 0xffffffffffffffff target 8 nodeState173 :=
  joinSelected (ps := (group173_0States ++ ([nodeState174] ++ (group173_1States ++ (group173_2States ++ []))))) (codes := (readCodes 102 0x14586461a61a82369c61c82361a61a86469c69a82300082392700092792700092782300082300061a61a00000000000061a61a00000000000000000000000000000000000000000000000082382300000000000082382300000000000000000545a00045a00000000000000000045a00045a15600015670d00070d70d00070d1560001560a30000a39050009059050009050a30000a3)) (by decide) (by decide) (by decide +kernel) (verified_append group173_0 (verified_append (show verifiedNodes 0xffffffffffffffff target 7 [nodeState174] from ⟨nodeBound174, True.intro⟩) (verified_append group173_1 (verified_append group173_2 (show verifiedNodes 0xffffffffffffffff target 7 [] from True.intro)))))

def group170_3States : List Position := (readCodes 12 0xf54b54e54a54654254d54954c54854454054).map (stepNumber 0xffffffffffffffff nodeState170)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group170_3 : verifiedNodes 0xffffffffffffffff target 8 group170_3States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 127 [], .cut 92 [], .cut 45 [], .cut 79 [], .cut 128 [], .cut 27 [], .cut 129 [], .cut 92 [], .cut 47 [], .cut 79 [], .cut 45 [], .cut 27 []] (by decide +kernel)

def nodeState175 : Position := ([0xffffffff, 0xffff0000ffff, 0xff00ff00ff00ff, 0x555055505550555, 0xf0f0f0f0f0f0f0f, 0x3333333333333333, 0x5555555555555555], 384219205929862485, 1152657617789587455, 6148914691236517205, 0)

def group175_0States : List Position := (readCodes 32 0x843f32732e32a32632d32932532132c32432f31731e31a31631231d31931531131c31431f30730e30630d30530c30430).map (stepNumber 0xffffffffffffffff nodeState175)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group175_0 : verifiedNodes 0xffffffffffffffff target 7 group175_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 85 [], .cut 31 [], .cut 14 [], .cut 85 [], .cut 4 [], .cut 85 [], .cut 14 [], .cut 31 [], .cut 85 [], .cut 31 [], .cut 59 [], .cut 19 [], .cut 85 [], .cut 58 [], .cut 50 [], .cut 2 [], .cut 85 [], .cut 85 [], .cut 19 [], .cut 31 [], .cut 26 [], .cut 84 [], .cut 12 [], .cut 27 [], .cut 85 [], .cut 27 [], .cut 29 [], .cut 85 [], .cut 84 [], .cut 34 [], .cut 34 [], .cut 20 []] (by decide +kernel)

def group175_1States : List Position := (readCodes 22 0xf65e65d65c65f63b63763f53b53e53a53d53953c53853f43b43e43a43d43943c43).map (stepNumber 0xffffffffffffffff nodeState175)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group175_1 : verifiedNodes 0xffffffffffffffff target 7 group175_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 82 [], .cut 85 [], .cut 85 [], .cut 26 [], .cut 84 [], .cut 29 [], .cut 84 [], .cut 43 [], .cut 31 [], .cut 22 [], .cut 79 [], .cut 22 [], .cut 79 [], .cut 43 [], .cut 31 [], .cut 34 [], .cut 34 [], .cut 34 [], .cut 31 [], .cut 79 [], .cut 84 [], .cut 79 []] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound175 : excluded 0xffffffffffffffff target 8 nodeState175 :=
  joinSelected (ps := (group175_0States ++ (group175_1States ++ []))) (codes := (readCodes 100 0x86434d34d0008233cf3cd00082334d34d0008643cf34f00000000014500000082382300000086486400000082382300000086486400000000500500000045620d00000000500500000045645600045a00071500000000071500000000000000045a00045a00070d00070d00000000000000000000000000070d00070d000b0d000b0d000905000905000905000905000b0d000b0d)) (by decide) (by decide) (by decide +kernel) (verified_append group175_0 (verified_append group175_1 (show verifiedNodes 0xffffffffffffffff target 7 [] from True.intro)))

def group170_4States : List Position := (readCodes 11 0xf65e65d65c65f64b64e64a64d64964c64).map (stepNumber 0xffffffffffffffff nodeState170)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group170_4 : verifiedNodes 0xffffffffffffffff target 8 group170_4States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 85 [], .cut 121 [], .cut 27 [], .cut 51 [], .cut 85 [], .cut 111 [], .cut 27 [], .cut 109 [], .cut 79 [], .cut 109 [], .cut 79 []] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound170 : excluded 0xffffffffffffffff target 9 nodeState170 :=
  joinSelected (ps := (group170_0States ++ (group170_1States ++ ([nodeState171] ++ (group170_2States ++ ([nodeState173] ++ (group170_3States ++ ([nodeState175] ++ (group170_4States ++ []))))))))) (codes := (readCodes 160 0x8641451450008231c71c50008231451450008641c714700000014514500000034d34d00000014514500000034d34d00000082382300000000000000000082382300000000000000045661a41600000514500500000561a00500045614504500008782300700000592700500000582300500008792708500000000020d00045a14514500000034d34d00000014514500045a34d34d0004dc82345c00045aa2b45a00045a82345a0004dca2b4da00000000071500000000500500045a00045a00070d00070d00015600015600015600015600070d00070d000b0d000b0d000905000905000905000905000b0d000b0d)) (by decide) (by decide) (by decide +kernel) (verified_append group170_0 (verified_append group170_1 (verified_append (show verifiedNodes 0xffffffffffffffff target 8 [nodeState171] from ⟨nodeBound171, True.intro⟩) (verified_append group170_2 (verified_append (show verifiedNodes 0xffffffffffffffff target 8 [nodeState173] from ⟨nodeBound173, True.intro⟩) (verified_append group170_3 (verified_append (show verifiedNodes 0xffffffffffffffff target 8 [nodeState175] from ⟨nodeBound175, True.intro⟩) (verified_append group170_4 (show verifiedNodes 0xffffffffffffffff target 8 [] from True.intro)))))))))


end SixInput128114.RootEleven
