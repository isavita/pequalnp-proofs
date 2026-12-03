import ElevenBranch10

namespace SixInput128114.RootEleven
open SynthesisBounds TableRestriction

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound39 : excluded 0xffffffffffffffff target 7 nodeState39 :=
  joinSelected (ps := (group39_0States ++ ([nodeState40] ++ (group39_1States ++ [])))) (codes := (readCodes 168 0x6461a61a023fc002302361a61a064fc006416661a61a905d3690590561a905166d36d16000023b8d90592790590502390500092792745661a41600571e00500561a00545671e45500002302300592700500502300500092716400000006645ad3641a71561a715715d3671545a61a716ba702302371522b715715023715ba722b223ba7905905715b0db05715905905ba7b0d90d71500500545a20d00d45a00500571520d20500000021a000000145000064064000023023000064064000023023000166166000905905000166166000905905000000000000005005000000000000005005000000000000715715000000000000715715000000156)) (by decide) (by decide) (by decide +kernel) (verified_append group39_0 (verified_append (show verifiedNodes 0xffffffffffffffff target 6 [nodeState40] from ⟨nodeBound40, True.intro⟩) (verified_append group39_1 (show verifiedNodes 0xffffffffffffffff target 6 [] from True.intro))))

def group37_2States : List Position := (readCodes 32 0xc43843f52e52d52c52f42b42e42d42c42842f32b32732f51e51d51c51f41e41d41c41f31e31d31c31f21e21d21c21f50).map (stepNumber 0xffffffffffffffff nodeState37)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group37_2 : verifiedNodes 0xffffffffffffffff target 7 group37_2States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 81 [1093, 1094], .cut 22 [], .cut 21 [], .cut 21 [], .cut 22 [], .cut 65 [], .cut 18 [1061], .cut 18 [1061], .cut 21 [], .cut 21 [], .cut 22 [], .cut 22 [], .cut 21 [], .cut 65 [], .cut 21 [], .cut 65 [], .cut 21 [], .cut 12 [], .cut 37 [1061], .cut 14 [], .cut 12 [], .cut 22 [], .cut 18 [1061], .cut 22 [], .cut 12 [], .cut 22 [], .cut 22 [], .cut 12 [], .cut 22 [], .cut 12 [], .cut 12 [], .cut 24 []] (by decide +kernel)

def group37_3States : List Position := (readCodes 12 0xf54e54d54c54f53e53d53c53f43b43e43d43).map (stepNumber 0xffffffffffffffff nodeState37)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group37_3 : verifiedNodes 0xffffffffffffffff target 7 group37_3States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 18 [1061], .cut 22 [], .cut 45 [], .cut 18 [1061], .cut 37 [1061], .cut 18 [1061], .cut 37 [1061], .cut 18 [1061], .cut 12 [], .cut 22 [], .cut 12 [], .cut 22 []] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound37 : excluded 0xffffffffffffffff target 8 nodeState37 :=
  joinSelected (ps := (group37_0States ++ ([nodeState38] ++ (group37_1States ++ ([nodeState39] ++ (group37_2States ++ (group37_3States ++ []))))))) (codes := (readCodes 228 0x64145145000023bb0023000023145145000064bb0063000166145145000905926905000905145145000166926d16000000023b8d00090592790500090502390500000092792700045661a41600000514500500000561a00500045614504500000002302300000592700500000502300500000092716400000000006600045a14514500071534d34500071514514500045a34d14d000ba702302300071522b715000715023715000ba722b223000ba7905905000715b0db05000715905905000ba7b0d90d00071500500500045a20d00d00045a00500500071520d20500015614514500070d61a70d00070d14514500015661a15500000002302300070d43370d00070d02370d00000043342300000090590500070dd15d0500070d905905000000d1591500070d00500500025a41501500025a00500500070d41540500070dba7705000156715705000156ba715600070d71570d)) (by decide) (by decide) (by decide +kernel) (verified_append group37_0 (verified_append (show verifiedNodes 0xffffffffffffffff target 7 [nodeState38] from ⟨nodeBound38, True.intro⟩) (verified_append group37_1 (verified_append (show verifiedNodes 0xffffffffffffffff target 7 [nodeState39] from ⟨nodeBound39, True.intro⟩) (verified_append group37_2 (verified_append group37_3 (show verifiedNodes 0xffffffffffffffff target 7 [] from True.intro)))))))

def group36_1States : List Position := (readCodes 17 0xd31c31f21e21d21c21f60e60d60c60f50750e50a50d50950550).map (stepNumber 0xffffffffffffffff nodeState36)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group36_1 : verifiedNodes 0xffffffffffffffff target 8 group36_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 55 [], .cut 12 [], .cut 14 [], .cut 12 [], .cut 14 [], .cut 55 [], .cut 14 [], .cut 55 [], .cut 14 [], .cut 55 [], .cut 14 [], .cut 65 [], .cut 35 [1093], .cut 5 [1093], .cut 65 [], .cut 14 [], .cut 42 [3141]] (by decide +kernel)

def nodeState41 : Position := ([0xffffffff, 0xf0f00000f0f0, 0xffff0000ffff, 0xff00ff00ff00ff, 0xf0f0f0f0f0f0f0f, 0xf0f0f0fffffffff, 0x3333333333333333, 0x5555555555555555], 264913582878960, 281470681808895, 1085102592571150095, 2)

def group41_0States : List Position := (readCodes 32 0xb61a61961861b51751351a51651251951551151851451051941541b31a31931831b21721710a10610210910510110410).map (stepNumber 0xffffffffffffffff nodeState41)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group41_0 : verifiedNodes 0xffffffffffffffff target 7 group41_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 14 [], .cut 18 [], .cut 18 [], .cut 13 [], .cut 13 [], .cut 13 [], .cut 13 [], .cut 18 [], .cut 20 [], .cut 20 [], .cut 65 [], .cut 82 [], .cut 82 [], .cut 13 [], .cut 13 [], .cut 13 [], .cut 16 [], .cut 13 [], .cut 14 [], .cut 18 [], .cut 19 [], .cut 18 [], .cut 18 [], .cut 13 [], .cut 18 [], .cut 13 [], .cut 13 [], .cut 13 [], .cut 33 [], .cut 22 [], .cut 22 [], .cut 33 []] (by decide +kernel)

def group41_1States : List Position := (readCodes 28 0xb65a65965865b54754753653553453643443a72972b52752352652552852452052b42742b71a71971871).map (stepNumber 0xffffffffffffffff nodeState41)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group41_1 : verifiedNodes 0xffffffffffffffff target 7 group41_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 2 [], .cut 13 [], .cut 2 [], .cut 13 [], .cut 13 [], .cut 20 [], .cut 2 [], .cut 13 [], .cut 14 [], .cut 19 [], .cut 13 [], .cut 13 [], .cut 19 [], .cut 13 [], .cut 13 [], .cut 2 [], .cut 13 [], .cut 65 [2082], .cut 71 [], .cut 82 [], .cut 71 [], .cut 82 [], .cut 13 [], .cut 14 [], .cut 33 [], .cut 22 [], .cut 22 [], .cut 33 []] (by decide +kernel)

def nodeState42 : Position := ([0xffffffff, 0xf0f00000f0f0, 0xffff0000ffff, 0xff00ff00ff00ff, 0x505050555555555, 0xf0f0f0f0f0f0f0f, 0x3333333333333333, 0x5555555555555555], 361700865537824085, 1085102596613472255, 6148914691236517205, 0)

def group42_0States : List Position := (readCodes 6 0x242142341241141041).map (stepNumber 0xffffffffffffffff nodeState42)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group42_0 : verifiedNodes 0xffffffffffffffff target 6 group42_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 41 [], .cut 19 [], .cut 41 [], .cut 19 [], .cut 19 [], .cut 41 []] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound42 : excluded 0xffffffffffffffff target 7 nodeState42 :=
  joinSelected (ps := (group42_0States ++ [])) (codes := (readCodes 29 0x86482382386414582386482386441545641545645a71571545a25a00000025a0000000000009059050a30e4)) (by decide) (by decide) (by decide +kernel) (verified_append group42_0 (show verifiedNodes 0xffffffffffffffff target 6 [] from True.intro))


end SixInput128114.RootEleven
