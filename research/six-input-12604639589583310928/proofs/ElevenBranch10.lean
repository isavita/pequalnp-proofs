import ElevenBranch9

namespace SixInput128114.RootEleven
open SynthesisBounds TableRestriction

def group0_0States : List Position := (readCodes 8 0xc30f20e20d20c20f10e10d10).map (stepNumber 0xffffffffffffffff nodeState0)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group0_0 : verifiedNodes 0xffffffffffffffff target 9 group0_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 72 [], .cut 63 [], .cut 73 [], .cut 74 [], .cut 75 [], .cut 76 [], .cut 77 [], .cut 78 []] (by decide +kernel)

def nodeState36 : Position := ([0xffffffff, 0xffff0000ffff, 0xff00ff00ff00ff, 0xf0f0f0f0f0f0f0f, 0xf0f0f0fffffffff, 0x3333333333333333, 0x5555555555555555], 1085102596613472255, 4294967295, 1085102592571150095, 1)

def group36_0States : List Position := (readCodes 8 0xc50f40b40740f30b30e30630).map (stepNumber 0xffffffffffffffff nodeState36)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group36_0 : verifiedNodes 0xffffffffffffffff target 8 group36_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 37 [], .cut 14 [], .cut 12 [], .cut 14 [], .cut 12 [], .cut 12 [], .cut 14 [], .cut 14 []] (by decide +kernel)

def nodeState37 : Position := ([0xffff0000ffff, 0xff00ff00ff00ff, 0xf0f0f0f0f0f0f0f, 0xf0f0f0fffffffff, 0x33333333ffffffff, 0x5555555555555555], 3689348818177884159, 4294967295, 3689348814741910323, 1)

def group37_0States : List Position := (readCodes 20 0xf40b40e40d40c40840f30b30e30d30c30830f20e20d20c20f10e10d10c10).map (stepNumber 0xffffffffffffffff nodeState37)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group37_0 : verifiedNodes 0xffffffffffffffff target 7 group37_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 65 [], .cut 21 [], .cut 21 [], .cut 65 [], .cut 22 [], .cut 12 [], .cut 12 [], .cut 22 [], .cut 37 [1061], .cut 37 [1061], .cut 18 [1061], .cut 18 [1061], .cut 37 [1061], .cut 37 [1061], .cut 12 [], .cut 12 [], .cut 22 [], .cut 22 [], .cut 12 [], .cut 12 []] (by decide +kernel)

def nodeState38 : Position := ([0x555500005555, 0xffff0000ffff, 0xff00ff00ff00ff, 0xf0f0f0f0f0f0f0f, 0xf0f0f0fffffffff, 0x33333333ffffffff, 0x5555555555555555], 93823560602965, 281470681808895, 6148914691236517205, 0)

def group38_0States : List Position := (readCodes 30 0xb54854b53853b43743761a61961561b60760b50a50950850b40a40940840b30a30930830b20a20920820b10710).map (stepNumber 0xffffffffffffffff nodeState38)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group38_0 : verifiedNodes 0xffffffffffffffff target 6 group38_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 2 [], .cut 12 [2050], .cut 26 [1059], .cut 79 [1059], .cut 79 [1059], .cut 26 [1059], .cut 20 [1060], .cut 12 [2], .cut 12 [2], .cut 20 [1060], .cut 2 [], .cut 18 [1061], .cut 18 [1061], .cut 37 [4, 1094], .cut 12 [2], .cut 22 [], .cut 22 [], .cut 12 [2], .cut 13 [1059], .cut 13 [1059], .cut 13 [1059], .cut 51 [1060, 1061], .cut 2 [], .cut 13 [1059], .cut 80 [], .cut 80 [], .cut 12 [2], .cut 12 [2], .cut 56 [], .cut 43 []] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound38 : excluded 0xffffffffffffffff target 7 nodeState38 :=
  joinSelected (ps := (group38_0States ++ [])) (codes := (readCodes 174 0x6461a61a023fc002302361a61a064fc006416661a61a905d3690590561a905166d36d16000023b8d90592790590502390500092792745661a41600571e00500561a00545671e45500002302300592700500502300500092716400000006645ad3641a71561a715715d3671545a61a716ba702302371522b715715023715ba722b223ba7905905715b0db05715905905ba7b0d90d71500500545a20d00d45a00500571520d20515600015600061a61a000000155000000145000023023000064064000023023000064064000905905000d15d15000905905000d15d15000005005000415415000005005000415415000ba7ba7000715715000ba7ba700071571500000070d)) (by decide) (by decide) (by decide +kernel) (verified_append group38_0 (show verifiedNodes 0xffffffffffffffff target 6 [] from True.intro))

def group37_1States : List Position := (readCodes 1 0xd50).map (stepNumber 0xffffffffffffffff nodeState37)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group37_1 : verifiedNodes 0xffffffffffffffff target 7 group37_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 25 [1093, 1094]] (by decide +kernel)

def nodeState39 : Position := ([0xaaaa0000aaaa, 0xffff0000ffff, 0xff00ff00ff00ff, 0xf0f0f0f0f0f0f0f, 0xf0f0f0fffffffff, 0x33333333ffffffff, 0x5555555555555555], 187647121205930, 281470681808895, 6148914691236517205, 2)

def group39_0States : List Position := (readCodes 11 0x830b20720320a20920520120820b10710).map (stepNumber 0xffffffffffffffff nodeState39)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group39_0 : verifiedNodes 0xffffffffffffffff target 6 group39_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 2 [], .cut 12 [2], .cut 26 [1059], .cut 21 [], .cut 2 [], .cut 79 [1059], .cut 79 [1059], .cut 65 [], .cut 2 [], .cut 26 [1059], .cut 20 [1060]] (by decide +kernel)

def nodeState40 : Position := ([0xffff0000ffff, 0xff00ff00ff00ff, 0xf0f0f0fffffffff, 0xf0fafaf0f0fafaf, 0x33333333ffffffff, 0x5555555555555555], 1085279201626402735, 187647121205930, 1085102592571150095, 1)

def group40_0States : List Position := (readCodes 14 0xb43843b42842632432750550b40840b20820a10910).map (stepNumber 0xffffffffffffffff nodeState40)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group40_0 : verifiedNodes 0xffffffffffffffff target 5 group40_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 21 [2049], .cut 21 [2049], .cut 2 [], .cut 37 [2052, 3168, 1127], .cut 12 [2050], .cut 12 [2050], .cut 13 [1059], .cut 13 [1059], .cut 16 [1061], .cut 28 [], .cut 43 [], .cut 43 [], .cut 12 [2050], .cut 12 [2050]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound40 : excluded 0xffffffffffffffff target 6 nodeState40 :=
  joinSelected (ps := (group40_0States ++ [])) (codes := (readCodes 180 0x6461a61a023fc002302361a61a064fc006345661a41600571e00500561a00545671e04500002302300592700500502300500092792706661a61a905d3690590561a905066d36d16000023b8d90592790590502390500092792790500500506600006606600500590500090545ad3641a71561a715715d3671545a61a716ba702302371522b715715023715ba722b22371500500545a20d00d45a00500571520d205ba7905905715b0db05715905905ba7b0d90d25a00021a70d61a70d70d00070d25a61a25a00002302370d43370d70d02370d00043342370d00500525a41501525a00500570d41540500090590570dd15d0570d905905000d1591570dba7705000715705000ba7ba770d71570d)) (by decide) (by decide) (by decide +kernel) (verified_append group40_0 (show verifiedNodes 0xffffffffffffffff target 5 [] from True.intro))

def group39_1States : List Position := (readCodes 24 0xb54854b53853b43743b61761960560b50a50950850b40a40940840b30730330a30930530).map (stepNumber 0xffffffffffffffff nodeState39)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group39_1 : verifiedNodes 0xffffffffffffffff target 6 group39_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 2 [], .cut 12 [2050], .cut 12 [2050], .cut 22 [], .cut 12 [2050], .cut 20 [1060], .cut 2 [], .cut 18 [1061], .cut 18 [1061], .cut 37 [2052, 1094], .cut 12 [2050], .cut 22 [], .cut 22 [], .cut 12 [2050], .cut 13 [1059], .cut 13 [1059], .cut 13 [1059], .cut 51 [1060, 1061], .cut 80 [], .cut 80 [], .cut 12 [2050], .cut 12 [2050], .cut 43 [], .cut 43 []] (by decide +kernel)


end SixInput128114.RootEleven
