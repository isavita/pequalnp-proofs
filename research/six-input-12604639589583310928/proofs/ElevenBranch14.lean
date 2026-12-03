import ElevenBranch13

namespace SixInput128114.RootEleven
open SynthesisBounds TableRestriction

def group45_3States : List Position := (readCodes 24 0xb75a75975875b65a65965865b54754753653553453b72772971571b61a61961861b51751).map (stepNumber 0xffffffffffffffff nodeState45)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group45_3 : verifiedNodes 0xffffffffffffffff target 7 group45_3States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 2 [], .cut 37 [2052], .cut 33 [], .cut 22 [], .cut 22 [], .cut 33 [], .cut 13 [], .cut 13 [], .cut 13 [], .cut 51 [1060], .cut 84 [], .cut 58 [], .cut 84 [], .cut 58 [], .cut 80 [], .cut 80 [], .cut 43 [], .cut 58 [], .cut 58 [], .cut 43 [], .cut 51 [1060], .cut 29 [], .cut 29 [], .cut 61 [3200]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound45 : excluded 0xffffffffffffffff target 8 nodeState45 :=
  joinSelected (ps := (group45_0States ++ ([nodeState46] ++ (group45_1States ++ ([nodeState47] ++ (group45_2States ++ ([nodeState48] ++ (group45_3States ++ [])))))))) (codes := (readCodes 180 0x86461a61a82369c61c82361a61a86469c69a00061a61a000d36d3600061a61a000d36d3600082382300092792700082382300092792745661a41600571e00500561a00545671e45508782300700592700500582300508792708500000086645ad3641a71561a715715d3671545a61a716797823795715a2b715715823715797a2b717ba7000ba7715000715715000715ba7000ba771500500545a20d00d45a00500571520d20500000021a0000001450008648640008238230008648640008238230000000000000000000000000000000000000000000000000050050000000000000050050000000000007157150000000000007157150000001560a30000a30e40000e40e40000e40a30000a3)) (by decide) (by decide) (by decide +kernel) (verified_append group45_0 (verified_append (show verifiedNodes 0xffffffffffffffff target 7 [nodeState46] from ⟨nodeBound46, True.intro⟩) (verified_append group45_1 (verified_append (show verifiedNodes 0xffffffffffffffff target 7 [nodeState47] from ⟨nodeBound47, True.intro⟩) (verified_append group45_2 (verified_append (show verifiedNodes 0xffffffffffffffff target 7 [nodeState48] from ⟨nodeBound48, True.intro⟩) (verified_append group45_3 (show verifiedNodes 0xffffffffffffffff target 7 [] from True.intro))))))))

def group36_4States : List Position := (readCodes 2 0xc32f61).map (stepNumber 0xffffffffffffffff nodeState36)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group36_4 : verifiedNodes 0xffffffffffffffff target 8 group36_4States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 81 [1093], .cut 14 []] (by decide +kernel)

def nodeState49 : Position := ([0xffffffff, 0xffff0000ffff, 0xff00ff00ff00ff, 0xf0f0f0f0f0f0f0f, 0xf0f0f0fffffffff, 0xfff0fff0fff0fff, 0x3333333333333333, 0x5555555555555555], 1152657617789587455, 71777214294589695, 1085102592571150095, 1)

def group49_0States : List Position := (readCodes 32 0x454054b53753b43743a72972b52752b42742342642542842442042b32632751651551451b50750350650550850450050).map (stepNumber 0xffffffffffffffff nodeState49)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group49_0 : verifiedNodes 0xffffffffffffffff target 7 group49_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 85 [], .cut 14 [], .cut 82 [], .cut 18 [], .cut 82 [], .cut 18 [], .cut 18 [], .cut 82 [], .cut 15 [], .cut 82 [], .cut 82 [], .cut 13 [], .cut 82 [], .cut 20 [], .cut 85 [], .cut 26 [], .cut 14 [], .cut 27 [], .cut 26 [], .cut 27 [], .cut 27 [], .cut 82 [], .cut 20 [], .cut 20 [], .cut 82 [], .cut 65 [], .cut 82 [], .cut 14 [], .cut 82 [], .cut 82 [], .cut 85 [], .cut 14 []] (by decide +kernel)

def group49_1States : List Position := (readCodes 30 0xb75a75975875b65a65665265965865465065b74a74974874b64a64964864b54754354a54654254954554154854).map (stepNumber 0xffffffffffffffff nodeState49)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group49_1 : verifiedNodes 0xffffffffffffffff target 7 group49_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 82 [], .cut 18 [], .cut 18 [], .cut 27 [], .cut 27 [], .cut 82 [], .cut 27 [], .cut 18 [], .cut 18 [], .cut 26 [], .cut 33 [], .cut 22 [], .cut 22 [], .cut 33 [], .cut 54 [], .cut 84 [], .cut 84 [], .cut 14 [], .cut 83 [], .cut 82 [], .cut 33 [], .cut 22 [], .cut 14 [], .cut 82 [], .cut 22 [], .cut 33 [], .cut 85 [], .cut 82 [], .cut 85 [], .cut 82 []] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound49 : excluded 0xffffffffffffffff target 8 nodeState49 :=
  joinSelected (ps := (group49_0States ++ (group49_1States ++ []))) (codes := (readCodes 171 0x8641451458231c71c58231451458641c714700014514500034d34d00014514500034d34d00082382300000000000082382300000000000014514500092692600014514500092692600082382300092792700082382300092792700000000000000000000000000000000000045661a41600514500500561a00545614504508782300700592700500582300508792708500000020d00000086645a14514500034d34d00014514545a34d34d4dc82345c45aa2b45a45a82345a4dca2b4da00000071500000000045a00045a45a00045a00000000000000500545a00045a70d00070d15600015615600015670d00070d0000000000a30000a30a30000a3000000000)) (by decide) (by decide) (by decide +kernel) (verified_append group49_0 (verified_append group49_1 (show verifiedNodes 0xffffffffffffffff target 7 [] from True.intro)))

def group36_5States : List Position := (readCodes 17 0xe62d62c62f52e52d52c52f42742e42642d42542c42442f32e32).map (stepNumber 0xffffffffffffffff nodeState36)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group36_5 : verifiedNodes 0xffffffffffffffff target 8 group36_5States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 65 [], .cut 14 [], .cut 3 [], .cut 65 [], .cut 86 [], .cut 18 [], .cut 3 [], .cut 18 [], .cut 7 [], .cut 65 [], .cut 65 [], .cut 14 [], .cut 14 [], .cut 65 [], .cut 65 [], .cut 87 [1093], .cut 65 []] (by decide +kernel)

def nodeState50 : Position := ([0xffffffff, 0xffff0000ffff, 0xff00ff00ff00ff, 0xf0f0f0f0f0f0f0f, 0xf0f0f0fffffffff, 0x3333333333333333, 0x5500550055005500, 0x5555555555555555], 6124988953138320640, 71777214294589695, 6148914691236517205, 3)

def group50_0States : List Position := (readCodes 32 0x364a64664264964564164864464064b54a54954854773573763663563463b43743962562761661561461760660560460).map (stepNumber 0xffffffffffffffff nodeState50)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group50_0 : verifiedNodes 0xffffffffffffffff target 7 group50_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 82 [], .cut 24 [], .cut 65 [], .cut 82 [], .cut 82 [], .cut 13 [], .cut 15 [], .cut 82 [], .cut 82 [], .cut 82 [], .cut 82 [], .cut 65 [], .cut 20 [], .cut 82 [], .cut 20 [], .cut 82 [], .cut 82 [], .cut 82 [], .cut 43 [], .cut 79 [], .cut 79 [], .cut 43 [], .cut 34 [], .cut 82 [], .cut 34 [], .cut 18 [], .cut 18 [], .cut 84 [], .cut 84 [], .cut 65 [], .cut 84 [], .cut 34 []] (by decide +kernel)

def group50_1States : List Position := (readCodes 12 0xb76776765665565465b74a74974874b64764).map (stepNumber 0xffffffffffffffff nodeState50)


end SixInput128114.RootEleven
