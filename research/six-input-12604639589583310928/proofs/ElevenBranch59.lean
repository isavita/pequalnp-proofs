import ElevenBranch58

namespace SixInput128114.RootEleven
open SynthesisBounds TableRestriction

def group0_8States : List Position := (readCodes 2 0xc32f51).map (stepNumber 0xffffffffffffffff nodeState0)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group0_8 : verifiedNodes 0xffffffffffffffff target 9 group0_8States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 81 [], .cut 117 []] (by decide +kernel)

def nodeState170 : Position := ([0xffffffff, 0xffff0000ffff, 0xff00ff00ff00ff, 0xf0f0f0f0f0f0f0f, 0xfff0fff0fff0fff, 0x3333333333333333, 0x5555555555555555], 1152657617789587455, 71777214294589695, 1085102592571150095, 1)

def group170_0States : List Position := (readCodes 32 0xe62a62d62962c62f52e52d52c52f42b42742f32b32e32632f41741e41641d41541c41441f40740e40640d40540c40440).map (stepNumber 0xffffffffffffffff nodeState170)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group170_0 : verifiedNodes 0xffffffffffffffff target 8 group170_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 76 [], .cut 85 [], .cut 86 [], .cut 27 [], .cut 92 [], .cut 27 [], .cut 55 [], .cut 85 [], .cut 8 [], .cut 58 [], .cut 17 [], .cut 27 [], .cut 92 [], .cut 27 [], .cut 62 [], .cut 58 [], .cut 3 [], .cut 82 [], .cut 12 [], .cut 27 [], .cut 12 [], .cut 12 [], .cut 27 [], .cut 79 [], .cut 27 [], .cut 79 [], .cut 27 [], .cut 85 [], .cut 7 [], .cut 27 [], .cut 100 [1091], .cut 85 []] (by decide +kernel)

def group170_1States : List Position := (readCodes 9 0xc63f53e53d53c53f43b43743f62).map (stepNumber 0xffffffffffffffff nodeState170)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group170_1 : verifiedNodes 0xffffffffffffffff target 8 group170_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 27 [], .cut 3 [], .cut 3 [], .cut 82 [], .cut 82 [], .cut 79 [], .cut 79 [], .cut 21 [], .cut 82 []] (by decide +kernel)

def nodeState171 : Position := ([0xffffffff, 0xffff0000ffff, 0xff00ff00ff00ff, 0xf0f0f0f0f0f0f0f, 0xfff0fff0fff0fff, 0x3333333333333333, 0x5555555555555555, 0x5f5f5f5f5f5f5f5f], 6872316419617283935, 1085102592571150095, 6148914691236517205, 1)

def nodeState172 : Position := ([0x5f5f5f5f, 0xffffffff, 0xffff0000ffff, 0xff00ff00ff00ff, 0xf0f0f0f0f0f0f0f, 0xfff0fff0fff0fff, 0x3333333333333333, 0x5555555555555555], 1600085855, 4294967295, 6872316419617283935, 0)

def group172_0States : List Position := (readCodes 8 0x265065360160350250150050).map (stepNumber 0xffffffffffffffff nodeState172)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group172_0 : verifiedNodes 0xffffffffffffffff target 6 group172_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 28 [], .cut 27 [], .cut 34 [], .cut 65 [], .cut 22 [], .cut 33 [], .cut 43 [], .cut 14 []] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound172 : excluded 0xffffffffffffffff target 7 nodeState172 :=
  joinSelected (ps := (group172_0States ++ [])) (codes := (readCodes 78 0x61a61c61a69a61ab2e61ab2e82300082300061a00500504500700500508520d41a41a92645a45c45a45a4da71500545a20515670d70d15678d70d70d70f70d15615670d00501500540570d15615670d14514561a92600082300082300000000000000545600586645ac7a45ac7a70d15670d156905)) (by decide) (by decide) (by decide +kernel) (verified_append group172_0 (show verifiedNodes 0xffffffffffffffff target 6 [] from True.intro))

def group171_0States : List Position := (readCodes 32 0x264964864464064b54a54654254954854454054b73773b63663b72772372672572872472072771671571471770670570).map (stepNumber 0xffffffffffffffff nodeState171)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group171_0 : verifiedNodes 0xffffffffffffffff target 7 group171_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 84 [], .cut 84 [], .cut 14 [], .cut 53 [], .cut 84 [], .cut 84 [], .cut 13 [], .cut 85 [], .cut 26 [], .cut 84 [], .cut 27 [], .cut 26 [], .cut 27 [], .cut 27 [], .cut 84 [], .cut 20 [], .cut 84 [], .cut 82 [], .cut 84 [], .cut 43 [], .cut 82 [], .cut 43 [], .cut 22 [], .cut 12 [], .cut 82 [], .cut 22 [], .cut 43 [], .cut 85 [], .cut 82 [], .cut 84 [], .cut 29 [], .cut 29 []] (by decide +kernel)

def group171_1States : List Position := (readCodes 25 0xb76776b75775375675575875475075b74774374a74674274974574174874474074b64a64664).map (stepNumber 0xffffffffffffffff nodeState171)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group171_1 : verifiedNodes 0xffffffffffffffff target 7 group171_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 84 [], .cut 29 [], .cut 84 [], .cut 85 [], .cut 82 [], .cut 84 [], .cut 29 [], .cut 27 [], .cut 29 [], .cut 29 [], .cut 26 [], .cut 29 [], .cut 34 [], .cut 27 [], .cut 84 [], .cut 109 [], .cut 33 [], .cut 84 [], .cut 22 [], .cut 84 [], .cut 79 [], .cut 22 [], .cut 84 [], .cut 20 [], .cut 20 []] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound171 : excluded 0xffffffffffffffff target 8 nodeState171 :=
  joinSelected (ps := ([nodeState172] ++ (group171_0States ++ (group171_1States ++ [])))) (codes := (readCodes 108 0x14500000000082300082382300082300000000086461a61a82369c61c82361a61a86469c69a00000000000000000000000000000000000000061a61a00000000000061a61a00000000000082382300000000000082382300000000000000045600061a61a00500000500000000045a00045a45a00045a00000000015600015670d00070d70d00070d156000156166000166905000905905000905166000166)) (by decide) (by decide) (by decide +kernel) (verified_append (show verifiedNodes 0xffffffffffffffff target 7 [nodeState172] from ⟨nodeBound172, True.intro⟩) (verified_append group171_0 (verified_append group171_1 (show verifiedNodes 0xffffffffffffffff target 7 [] from True.intro))))

def group170_2States : List Position := (readCodes 1 0xe63).map (stepNumber 0xffffffffffffffff nodeState170)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group170_2 : verifiedNodes 0xffffffffffffffff target 8 group170_2States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 82 []] (by decide +kernel)

def nodeState173 : Position := ([0xffffffff, 0xffff0000ffff, 0xff00ff00ff00ff, 0xf0f0f0f0f0f0f0f, 0xfff0fff0fff0fff, 0x3333333333333333, 0x5050505050505050, 0x5555555555555555], 5787213827046133840, 1085102592571150095, 6148914691236517205, 3)

def group173_0States : List Position := (readCodes 2 0x560460).map (stepNumber 0xffffffffffffffff nodeState173)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group173_0 : verifiedNodes 0xffffffffffffffff target 7 group173_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 54 [], .cut 14 []] (by decide +kernel)

def nodeState174 : Position := ([0xafafafaf, 0xffffffff, 0xffff0000ffff, 0xff00ff00ff00ff, 0xf0f0f0f0f0f0f0f, 0xfff0fff0fff0fff, 0x3333333333333333, 0x5555555555555555], 2947526575, 4294967295, 5787213827046133840, 2)


end SixInput128114.RootEleven
