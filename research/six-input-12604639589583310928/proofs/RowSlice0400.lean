import RowSlice0399

namespace SixInput128114
open SynthesisBounds TableRestriction

namespace Rowsffffffffcccccccch11
def group949_1States : List Position := (readCodes 23 0xc61f51751e51a51651251d51951551151c51451f41e41d41c41f31e31d31c31f21e21).map (stepNumber 0xffffffffcccccccc nodeState949)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group949_1 : verifiedNodes 0xffffffffcccccccc target 8 group949_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 3 [3077], .cut 3 [3077], .cut 6 [3077], .cut 13 [3077], .cut 6 [3077], .cut 6 [3077], .cut 48 [3077], .cut 48 [3077], .cut 19 [3077], .cut 48 [3077], .cut 2 [], .cut 2 [3077], .cut 7 [], .cut 7 [], .cut 72 [], .cut 72 [], .cut 2 [], .cut 2 [], .cut 72 [], .cut 72 [], .cut 7 [], .cut 7 [3077], .cut 33 [3077]] (by decide +kernel)

def nodeState961 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x3333333300000000, 0x5555555500000000, 0x5555555544444444, 0x5555ffff4444cccc], 6149102338071383244, 281470681795788, 6148914690950186052, 1)

def group961_0States : List Position := (readCodes 15 0x672572472752652552452b71771b61661770670570470).map (stepNumber 0xffffffffcccccccc nodeState961)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group961_0 : verifiedNodes 0xffffffffcccccccc target 7 group961_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 0 [3077], .cut 36 [], .cut 36 [2176], .cut 36 [], .cut 15 [3077], .cut 34 [3077], .cut 1 [3076, 3110], .cut 34 [3077], .cut 41 [1028], .cut 9 [1028], .cut 41 [1028], .cut 9 [1028], .cut 3 [3, 3110], .cut 45 [1029], .cut 3 [2051, 3110]] (by decide +kernel)

def nodeState962 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x3333333300000000, 0x5500ff004400cc00, 0x5555555500000000, 0x5555555544444444], 6125175869829860352, 71777214291247308, 6149102338071383244, 3)

def group962_0States : List Position := (readCodes 4 0x365265165065).map (stepNumber 0xffffffffcccccccc nodeState962)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group962_0 : verifiedNodes 0xffffffffcccccccc target 6 group962_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 41 [3077], .cut 41 [1028, 3076], .cut 9 [1028, 4], .cut 8 [3]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound962 : excluded 0xffffffffcccccccc target 7 nodeState962 :=
  joinSelected (ps := (group962_0States ++ [])) (codes := (readCodes 46 0x9263cf1c73cf1c70000000000008641c78231c7864823823864823a2ba2b8234980870870c7087babbab08708728f28f0870878668230877971d878f78f1d80e42ec2ec0e4)) (by decide) (by decide) (by decide +kernel) (verified_append group962_0 (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro))

def group961_1States : List Position := (readCodes 1 0x453).map (stepNumber 0xffffffffcccccccc nodeState961)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group961_1 : verifiedNodes 0xffffffffcccccccc target 7 group961_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 26 [1028]] (by decide +kernel)

def nodeState963 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x3333333300000000, 0x5555555544444444, 0x5555ffff4444cccc, 0x5f5f5f5f0c0c0c0c], 6872316418219314188, 1085102592520621068, 6148914689804861440, 1)

def group963_0States : List Position := (readCodes 6 0x74363063353271171).map (stepNumber 0xffffffffcccccccc nodeState963)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group963_0 : verifiedNodes 0xffffffffcccccccc target 6 group963_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 7 [2052, 2149], .cut 2 [2116, 1061], .cut 27 [3076, 2150], .cut 6 [2, 3110, 1028], .cut 27 [2117], .cut 64 [34, 1061]] (by decide +kernel)

def nodeState964 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x4c4c4c4c0c0c0c0c, 0x5555555544444444, 0x5555ffff4444cccc], 5497853134615874572, 3689348813882916864, 6872316418219314188, 3)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound964 : excluded 0xffffffffcccccccc target 6 nodeState964 :=
  joinSelected (ps := []) (codes := (readCodes 25 0x69cc74823823c748631c78231c70870878238667974dc4dc79778fc2382378f9070a3b8f907)) (by decide) (by decide) (by decide +kernel) (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro)

def group963_1States : List Position := (readCodes 5 0x376276176076175).map (stepNumber 0xffffffffcccccccc nodeState963)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group963_1 : verifiedNodes 0xffffffffcccccccc target 6 group963_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 1 [1028, 1059], .cut 46 [2117], .cut 27 [], .cut 27 [2117], .cut 6 [2050]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound963 : excluded 0xffffffffcccccccc target 7 nodeState963 :=
  joinSelected (ps := (group963_0States ++ ([nodeState964] ++ (group963_1States ++ [])))) (codes := (readCodes 42 0x1c79260001c769c000823823000c74823823c748241c78231c7087000babbab0000001c7bab1c77974dc4dc79778f00000078f1e80a3b8fb8f)) (by decide) (by decide) (by decide +kernel) (verified_append group963_0 (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState964] from ⟨nodeBound964, True.intro⟩) (verified_append group963_1 (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro))))

def group961_2States : List Position := (readCodes 25 0xb76776b75775375b65765774674574474764564754654554454773673573473763563753653).map (stepNumber 0xffffffffcccccccc nodeState961)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group961_2 : verifiedNodes 0xffffffffcccccccc target 7 group961_2States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 26 [1028], .cut 72 [1152], .cut 27 [1029, 3109], .cut 18 [1152], .cut 6 [2, 3110], .cut 27 [1029], .cut 6 [2050, 3110], .cut 27 [1029], .cut 1 [1, 1061], .cut 66 [1028, 3110], .cut 1 [2049, 1061], .cut 64 [3077, 1061], .cut 66 [3077, 1061], .cut 64 [3077, 1061], .cut 48 [3077], .cut 48 [3077, 1061], .cut 48 [3077], .cut 16 [1027, 3109], .cut 72 [1152], .cut 1 [5, 1061], .cut 15 [5], .cut 72 [1152], .cut 15 [5], .cut 1 [2052, 3110], .cut 15 [3077]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound961 : excluded 0xffffffffcccccccc target 8 nodeState961 :=
  joinSelected (ps := (group961_0States ++ ([nodeState962] ++ (group961_1States ++ ([nodeState963] ++ (group961_2States ++ [])))))) (codes := (readCodes 174 0x69c000000000000000926c74000c74823000823823000823c74000c748640008648231c71c78230008238641c71c78640008648230008238230008238640008644d80004d80870000870870000874d80004d84d80004d80871c70870870000874d81c70c7087000087bab000babbab000bab0870000870878230878669278668668238230879270874dc0004dc7970007977970007974dc0004dc4dc1c71c77973cf3c77971c71c74dc3cf1cf797000797ba7000ba7ba7000ba7797000797797823797c7aa2b82bc7a823823797a2b7977970870874dc28f08f4dc08708779728f2870000001d80001c71c778f00078f4f40004f40e40000e40e40000e44f40004f4)) (by decide) (by decide) (by decide +kernel) (verified_append group961_0 (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState962] from ⟨nodeBound962, True.intro⟩) (verified_append group961_1 (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState963] from ⟨nodeBound963, True.intro⟩) (verified_append group961_2 (show verifiedNodes 0xffffffffcccccccc target 7 [] from True.intro))))))

def group949_2States : List Position := (readCodes 3 0xc32f61e61).map (stepNumber 0xffffffffcccccccc nodeState949)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group949_2 : verifiedNodes 0xffffffffcccccccc target 8 group949_2States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 15 [3077], .cut 34 [3077], .cut 50 [3077]] (by decide +kernel)

def nodeState965 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0xfff0fff0ccc0ccc, 0x3333333300000000, 0x5555555500000000, 0x5555555544444444], 1152657617735912652, 71777214291247308, 1085102592520621068, 1)

def group965_0States : List Position := (readCodes 25 0x463b43743a72972762a62662262962562162462b42742b32632741641541441740640540440).map (stepNumber 0xffffffffcccccccc nodeState965)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group965_0 : verifiedNodes 0xffffffffcccccccc target 7 group965_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 51 [3077], .cut 9 [3077], .cut 137 [2115], .cut 9 [3077], .cut 3 [68, 3110], .cut 13 [3077], .cut 3 [2116, 3110], .cut 13 [3077], .cut 8 [3077], .cut 38 [3077], .cut 1 [3139, 3110], .cut 38 [3077], .cut 8 [3], .cut 9 [2115], .cut 9 [2115], .cut 72 [1091], .cut 8 [2051], .cut 8 [2051], .cut 56 [1091, 3110], .cut 193 [3077], .cut 77 [1029], .cut 56 [1091, 3110], .cut 1 [2115, 3110], .cut 8 [3077], .cut 26 [1091]] (by decide +kernel)

def nodeState966 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xfff0fff0ccc0ccc, 0x3333333300000000, 0x5555555544444444, 0x5f5f5f5f0c0c0c0c], 6872316418219314188, 1085102592520621068, 6148914689804861440, 1)

def group966_0States : List Position := (readCodes 6 0x943443b62662862462).map (stepNumber 0xffffffffcccccccc nodeState966)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group966_0 : verifiedNodes 0xffffffffcccccccc target 6 group966_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 8 [], .cut 8 [3077, 1027], .cut 8 [], .cut 68 [3077, 1027], .cut 1 [1091, 3110, 1028], .cut 1 [1091, 3110, 1028]] (by decide +kernel)

def nodeState967 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xccc0ccc0ccc0ccc, 0x5555555544444444, 0x5f5f5f5f0c0c0c0c], 922126094231669964, 1152657617735912652, 3689348813882916864, 2)

def group967_0States : List Position := (readCodes 4 0xb53853730530).map (stepNumber 0xffffffffcccccccc nodeState967)

end Rowsffffffffcccccccch11

end SixInput128114
