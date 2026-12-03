import RowSlice0412

namespace SixInput128114
open SynthesisBounds TableRestriction

namespace Rowsffffffffcccccccch11
def group1035_0States : List Position := (readCodes 25 0x654554454773673573473953553752652552452b51751351651551851451051750650550450).map (stepNumber 0xffffffffcccccccc nodeState1035)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group1035_0 : verifiedNodes 0xffffffffcccccccc target 7 group1035_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 62 [1028], .cut 120 [2176], .cut 73 [], .cut 72 [1152], .cut 6 [4, 1061], .cut 6 [4, 1061], .cut 34 [2112], .cut 26 [1028], .cut 6 [2052, 1061], .cut 34 [], .cut 34 [], .cut 34 [2112], .cut 8 [1028], .cut 97 [3139], .cut 8 [1028], .cut 97 [1091], .cut 1 [1028, 1059], .cut 27 [3076], .cut 6 [2, 3107], .cut 27 [], .cut 6 [2050, 3107], .cut 27 [], .cut 64 [1028], .cut 16 [1027, 3106], .cut 64 [1028]] (by decide +kernel)

def group1035_1States : List Position := (readCodes 16 0xb76776b75775375b65765774674574474764664564464754).map (stepNumber 0xffffffffcccccccc nodeState1035)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group1035_1 : verifiedNodes 0xffffffffcccccccc target 7 group1035_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 64 [3074, 1061], .cut 64 [3074, 1061], .cut 66 [3074, 1061], .cut 64 [3074, 1061], .cut 64 [3074, 1061], .cut 48 [3074], .cut 48 [3074, 1061], .cut 48 [3074], .cut 16 [1027, 3106], .cut 26 [1028], .cut 1 [2, 1061], .cut 26 [2052], .cut 26 [2052], .cut 15 [2], .cut 1 [2052, 3107], .cut 15 [3074]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound1035 : excluded 0xffffffffcccccccc target 8 nodeState1035 :=
  joinSelected (ps := (group1035_0States ++ (group1035_1States ++ []))) (codes := (readCodes 96 0x69c0000000000000001c7c74000c74823000823823000823c74000c748640008248230008238230008238640008638230008239270009279270009278230008234d80004d88660008668660008664d80004d80000000874dc0004dc7970007977970007974dc0004dc00000000078f00078f78f00078f0000000000a30000a3b8f000b8fb8f000b8f0a30000a3)) (by decide) (by decide) (by decide +kernel) (verified_append group1035_0 (verified_append group1035_1 (show verifiedNodes 0xffffffffcccccccc target 7 [] from True.intro)))

def group1018_3States : List Position := (readCodes 23 0xf65b65765f64764e64664d64564c64464f54e54d54c54f63763e63663d63563c63463).map (stepNumber 0xffffffffcccccccc nodeState1018)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group1018_3 : verifiedNodes 0xffffffffcccccccc target 8 group1018_3States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 6 [2], .cut 45 [], .cut 27 [], .cut 27 [3076], .cut 6 [2050], .cut 45 [], .cut 27 [], .cut 45 [], .cut 64 [1028], .cut 66 [1028], .cut 64 [1028], .cut 64 [1028], .cut 48 [], .cut 48 [1028], .cut 48 [1028], .cut 48 [1028], .cut 48 [], .cut 48 [1028], .cut 16 [1027], .cut 16 [1027], .cut 1 [2052], .cut 15 [], .cut 15 []] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound1018 : excluded 0xffffffffcccccccc target 9 nodeState1018 :=
  joinSelected (ps := (group1018_0States ++ ([nodeState1019] ++ (group1018_1States ++ ([nodeState1025] ++ (group1018_2States ++ ([nodeState1028] ++ ([nodeState1035] ++ (group1018_3States ++ []))))))))) (codes := (readCodes 176 0x69c000c74000c74000823000823000823000823000c74000c740008649268240008231c71c70008239268230008641c71c70004d80004d80000870000870000870000870004d80004d80004d80004d80000871c70870000870000870004d81c70c70000878230870008669278660008668238230000879270870004dc0004dc0007970007970007970007970004dc0004dc0004dc1c71c70007973cf3c70007971c71c70004dc3cf1cf000797823797000c7aa2b82b000c7a823823000797a2b7970007970870870004dc28f08f0004dc08708700079728f2870000000001d80000001c71c700078f00078f0004f40004f4000b8f000b8f000b8f000b8f0004f40004f4)) (by decide) (by decide) (by decide +kernel) (verified_append group1018_0 (verified_append (show verifiedNodes 0xffffffffcccccccc target 8 [nodeState1019] from ⟨nodeBound1019, True.intro⟩) (verified_append group1018_1 (verified_append (show verifiedNodes 0xffffffffcccccccc target 8 [nodeState1025] from ⟨nodeBound1025, True.intro⟩) (verified_append group1018_2 (verified_append (show verifiedNodes 0xffffffffcccccccc target 8 [nodeState1028] from ⟨nodeBound1028, True.intro⟩) (verified_append (show verifiedNodes 0xffffffffcccccccc target 8 [nodeState1035] from ⟨nodeBound1035, True.intro⟩) (verified_append group1018_3 (show verifiedNodes 0xffffffffcccccccc target 8 [] from True.intro)))))))))

def group0_6States : List Position := (readCodes 3 0xc32f51e51).map (stepNumber 0xffffffffcccccccc nodeState0)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group0_6 : verifiedNodes 0xffffffffcccccccc target 9 group0_6States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 15 [], .cut 34 [], .cut 50 []] (by decide +kernel)

def nodeState1036 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0xfff0fff0ccc0ccc, 0x3333333300000000, 0x5555555544444444], 1152657617735912652, 71777214291247308, 1085102592520621068, 1)

def group1036_0States : List Position := (readCodes 25 0xd52c52f42b42742f32b32e32632f41741e41641d41541c41441f40740e40640d40540c40440).map (stepNumber 0xffffffffcccccccc nodeState1036)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group1036_0 : verifiedNodes 0xffffffffcccccccc target 8 group1036_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 51 [], .cut 78 [], .cut 9 [], .cut 9 [2115], .cut 69 [], .cut 55 [], .cut 9 [], .cut 55 [], .cut 3 [68], .cut 102 [], .cut 13 [], .cut 13 [2146], .cut 3 [2116], .cut 4 [1091], .cut 13 [], .cut 55 [], .cut 8 [], .cut 8 [], .cut 38 [], .cut 80 [], .cut 1 [3139], .cut 38 [], .cut 80 [], .cut 1 [1091], .cut 1 [1091]] (by decide +kernel)

def group1036_1States : List Position := (readCodes 18 0xe63d63c63f53e53d53c53f43b43743f62e62a62d62962c62f52e52).map (stepNumber 0xffffffffcccccccc nodeState1036)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group1036_1 : verifiedNodes 0xffffffffcccccccc target 8 group1036_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 40 [1091], .cut 1 [1091], .cut 41 [1091], .cut 77 [], .cut 80 [], .cut 56 [1091], .cut 56 [1091], .cut 193 [], .cut 1 [2115], .cut 8 [], .cut 8 [], .cut 24 [1091], .cut 24 [1091], .cut 25 [1091], .cut 24 [1091], .cut 26 [1091], .cut 27 [1091], .cut 38 []] (by decide +kernel)

def nodeState1037 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0xfff0fff0ccc0ccc, 0x3333333300000000, 0x5050505040404040, 0x5555555544444444], 5787213826776645696, 1085102592520621068, 6148914690950186052, 3)

def group1037_0States : List Position := (readCodes 2 0x560460).map (stepNumber 0xffffffffcccccccc nodeState1037)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group1037_0 : verifiedNodes 0xffffffffcccccccc target 7 group1037_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 62 [1091], .cut 120 [1122]] (by decide +kernel)

def nodeState1038 : Position := ([0x8c8c8c8c, 0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0xfff0fff0ccc0ccc, 0x3333333300000000, 0x5555555544444444], 2358021260, 3435973836, 5787213826776645696, 2)

def group1038_0States : List Position := (readCodes 4 0x350250150050).map (stepNumber 0xffffffffcccccccc nodeState1038)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group1038_0 : verifiedNodes 0xffffffffcccccccc target 6 group1038_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 8 [69], .cut 27 [1091], .cut 27 [], .cut 8 [3141]] (by decide +kernel)

def nodeState1039 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0xfff0fff0ccc0ccc, 0x333333338c8c8c8c, 0x5555555544444444], 3689348816240938124, 2358021260, 3689348813882916864, 1)

def group1039_0States : List Position := (readCodes 2 0x254054).map (stepNumber 0xffffffffcccccccc nodeState1039)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group1039_0 : verifiedNodes 0xffffffffcccccccc target 5 group1039_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 161 [36], .cut 161 [3108]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound1039 : excluded 0xffffffffcccccccc target 6 nodeState1039 :=
  joinSelected (ps := (group1039_0States ++ [])) (codes := (readCodes 77 0x69c8231c71c769cb2e69cb2e82300082300049849869c4d80870874d8923bab49c49c9264dc8234dc4dca237974d84dca661d878f78f1d878f1d81d878f78f1d81d878f78f0d82dc78f78f1d81d878f69cb8fb8fd18b8f0a3907907b8f1e61e6b8fb8f0e64d8b8fb8f1e64dcb8f78fb8f78fa5c)) (by decide) (by decide) (by decide +kernel) (verified_append group1039_0 (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro))

def group1038_1States : List Position := (readCodes 1 0x65).map (stepNumber 0xffffffffcccccccc nodeState1038)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group1038_1 : verifiedNodes 0xffffffffcccccccc target 6 group1038_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 1 [3074, 2054]] (by decide +kernel)

def nodeState1040 : Position := ([0x8c8c8c8c, 0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xccc0ccc0ccc0ccc, 0xf0f0f0f0c0c0c0c, 0x5555555544444444], 922126094231669964, 1152657617735912652, 3689348813882916864, 2)

def group1040_0States : List Position := (readCodes 3 0x141340140).map (stepNumber 0xffffffffcccccccc nodeState1040)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group1040_0 : verifiedNodes 0xffffffffcccccccc target 5 group1040_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 27 [1091, 2112], .cut 161 [3108], .cut 9 [3074, 2054]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound1040 : excluded 0xffffffffcccccccc target 6 nodeState1040 :=
  joinSelected (ps := (group1040_0States ++ [])) (codes := (readCodes 24 0x69c82369c8244d88234d88667977974dc82b78f1d81d878f907907000b0f000823000823)) (by decide) (by decide) (by decide +kernel) (verified_append group1040_0 (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro))

end Rowsffffffffcccccccch11

end SixInput128114
