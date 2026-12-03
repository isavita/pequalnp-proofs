import RowSlice0417

namespace SixInput128114
open SynthesisBounds TableRestriction

namespace Rowsffffffffcccccccch11
def group1062_2States : List Position := (readCodes 1 0xb65).map (stepNumber 0xffffffffcccccccc nodeState1062)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group1062_2 : verifiedNodes 0xffffffffcccccccc target 6 group1062_2States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 229 [2, 2115]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound1062 : excluded 0xffffffffcccccccc target 7 nodeState1062 :=
  joinSelected (ps := (group1062_0States ++ ([nodeState1063] ++ (group1062_1States ++ (group1062_2States ++ []))))) (codes := (readCodes 66 0x3cf4d869c4980871c708708769c0874d81c70c70870000870000000000000000000870000870000008234dc0004dc0000000000000000004dc0004dc1d80001d878f00078f78f00078f1d80001d80a30000a3b0f000b0fb0f000b0f0a30000a3)) (by decide) (by decide) (by decide +kernel) (verified_append group1062_0 (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState1063] from ⟨nodeBound1063, True.intro⟩) (verified_append group1062_1 (verified_append group1062_2 (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro)))))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound1042 : excluded 0xffffffffcccccccc target 8 nodeState1042 :=
  joinSelected (ps := (group1042_0States ++ ([nodeState1043] ++ (group1042_1States ++ ([nodeState1055] ++ ([nodeState1057] ++ (group1042_2States ++ ([nodeState1059] ++ ([nodeState1061] ++ (group1042_3States ++ ([nodeState1062] ++ []))))))))))) (codes := (readCodes 80 0x8641c71c70008233cf3cf0008231c71c70008643cf3cf00092708708700082386628f000823087087000927866866000c7a8237970004dca2b7970004dc8234dc000c7aa2b82b00078f82378f0001d8c331d80001d88231d800078fc3378f000b0f0009070000a38239070000a30000a3000b0f823b0f)) (by decide) (by decide) (by decide +kernel) (verified_append group1042_0 (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState1043] from ⟨nodeBound1043, True.intro⟩) (verified_append group1042_1 (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState1055] from ⟨nodeBound1055, True.intro⟩) (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState1057] from ⟨nodeBound1057, True.intro⟩) (verified_append group1042_2 (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState1059] from ⟨nodeBound1059, True.intro⟩) (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState1061] from ⟨nodeBound1061, True.intro⟩) (verified_append group1042_3 (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState1062] from ⟨nodeBound1062, True.intro⟩) (show verifiedNodes 0xffffffffcccccccc target 7 [] from True.intro)))))))))))

def group1036_3States : List Position := (readCodes 17 0xf65e65d65c65f64b64e64a64d64964c64864f54b54e54a54654).map (stepNumber 0xffffffffcccccccc nodeState1036)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group1036_3 : verifiedNodes 0xffffffffcccccccc target 8 group1036_3States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 55 [], .cut 16 [1058], .cut 16 [1058], .cut 1 [], .cut 1 [1091], .cut 79 [], .cut 55 [], .cut 27 [], .cut 27 [1091], .cut 27 [], .cut 38 [], .cut 55 [], .cut 55 [], .cut 64 [1091], .cut 66 [1091], .cut 64 [1091], .cut 64 [1091]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound1036 : excluded 0xffffffffcccccccc target 9 nodeState1036 :=
  joinSelected (ps := (group1036_0States ++ (group1036_1States ++ ([nodeState1037] ++ (group1036_2States ++ ([nodeState1042] ++ (group1036_3States ++ []))))))) (codes := (readCodes 160 0x8649268240008231c71c70008239268230008641c71c70000001c71c70000003cf3cf0000001c71c70000003cf3cf0000008238230000000000000000008238230000000000000004d869c4980000871c708700008769c0870004d81c70c700008782308700086692786600086682382300008792708700000000028f0004dc1c71c70000003cf3cf0000001c71c70004dc3cf3cf0004dc8234dc000c7aa2b82b000c7a8238230004dca2b4dc0000000007970000000870870004dc0004dc00078f00078f0001d80001d80001d80001d800078f00078f000b8f000b8f0000a30000a30000a30000a3000b8f000b8f)) (by decide) (by decide) (by decide +kernel) (verified_append group1036_0 (verified_append group1036_1 (verified_append (show verifiedNodes 0xffffffffcccccccc target 8 [nodeState1037] from ⟨nodeBound1037, True.intro⟩) (verified_append group1036_2 (verified_append (show verifiedNodes 0xffffffffcccccccc target 8 [nodeState1042] from ⟨nodeBound1042, True.intro⟩) (verified_append group1036_3 (show verifiedNodes 0xffffffffcccccccc target 8 [] from True.intro)))))))

def group0_7States : List Position := (readCodes 1 0xe32).map (stepNumber 0xffffffffcccccccc nodeState0)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group0_7 : verifiedNodes 0xffffffffcccccccc target 9 group0_7States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 8 []] (by decide +kernel)

def nodeState1064 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf000f000c000c00, 0xf0f0f0f0c0c0c0c, 0x3333333300000000, 0x5555555544444444], 1080880403444665344, 71777214291247308, 1085102592520621068, 3)

def group1064_0States : List Position := (readCodes 25 0xf52e52a52d52952c52d32932532f31731e31631d31531c31431f30730e30630d30530c30430).map (stepNumber 0xffffffffcccccccc nodeState1064)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group1064_0 : verifiedNodes 0xffffffffcccccccc target 8 group1064_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 12 [], .cut 12 [3139], .cut 9 [], .cut 38 [], .cut 12 [], .cut 38 [], .cut 9 [], .cut 9 [67], .cut 3 [68], .cut 6 [3139], .cut 103 [], .cut 38 [], .cut 3 [2116], .cut 6 [3139], .cut 6 [3139], .cut 6 [3139], .cut 1 [1091], .cut 38 [], .cut 80 [], .cut 1 [3139], .cut 1 [3139], .cut 1 [3139], .cut 40 [3139], .cut 40 [3139], .cut 1 [3139]] (by decide +kernel)

def group1064_1States : List Position := (readCodes 25 0xf63b63e63a63d63963c63863f53b53e53a53d53953c53853f43b43743f62b62e62d62c62862).map (stepNumber 0xffffffffcccccccc nodeState1064)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group1064_1 : verifiedNodes 0xffffffffcccccccc target 8 group1064_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 41 [3139], .cut 41 [3139], .cut 184 [], .cut 56 [3139], .cut 77 [], .cut 80 [], .cut 50 [], .cut 1 [67], .cut 50 [], .cut 1 [], .cut 1 [3139], .cut 16 [3106], .cut 16 [3106], .cut 1 [3139], .cut 1 [3139], .cut 1 [], .cut 1 [3139], .cut 26 [], .cut 26 [3139], .cut 104 [], .cut 38 [], .cut 46 [], .cut 99 [], .cut 26 [], .cut 38 []] (by decide +kernel)

def group1064_2States : List Position := (readCodes 7 0xe64d64c64f54e54d54c54).map (stepNumber 0xffffffffcccccccc nodeState1064)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group1064_2 : verifiedNodes 0xffffffffcccccccc target 8 group1064_2States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 24 [3139], .cut 24 [3139], .cut 25 [3139], .cut 24 [3139], .cut 26 [3139], .cut 27 [3139], .cut 99 []] (by decide +kernel)

def nodeState1065 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf000f000c000c00, 0xf0f0f0f0c0c0c0c, 0x3333333300000000, 0x5050505040404040, 0x5555555544444444], 5787213826776645696, 1085102592520621068, 6148914690950186052, 3)

def group1065_0States : List Position := (readCodes 2 0x560460).map (stepNumber 0xffffffffcccccccc nodeState1065)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group1065_0 : verifiedNodes 0xffffffffcccccccc target 7 group1065_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 62 [3139], .cut 120 [2146]] (by decide +kernel)

def nodeState1066 : Position := ([0x8c8c8c8c, 0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf000f000c000c00, 0xf0f0f0f0c0c0c0c, 0x3333333300000000, 0x5555555544444444], 2358021260, 3435973836, 5787213826776645696, 2)

def group1066_0States : List Position := (readCodes 6 0x340240140040330130).map (stepNumber 0xffffffffcccccccc nodeState1066)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group1066_0 : verifiedNodes 0xffffffffcccccccc target 6 group1066_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 68 [3], .cut 8 [3139], .cut 8 [69], .cut 9 [3074, 2054], .cut 12 [2053], .cut 50 [3141]] (by decide +kernel)

def nodeState1067 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf000f000c000c00, 0xf0f0f0f0c0c0c0c, 0x333333338c8c8c8c, 0x5555555544444444], 3689348816240938124, 2358021260, 3689348813882916864, 1)

def group1067_0States : List Position := (readCodes 2 0x230130).map (stepNumber 0xffffffffcccccccc nodeState1067)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group1067_0 : verifiedNodes 0xffffffffcccccccc target 5 group1067_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 9 [3074, 2054, 1120], .cut 12 [2053, 1088]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound1067 : excluded 0xffffffffcccccccc target 6 nodeState1067 :=
  joinSelected (ps := (group1067_0States ++ [])) (codes := (readCodes 77 0x69c8231c71c749849869c4d80870874d892369c92669c926a2b823a2b823bab92679779769c797a2b8237974e04d87974dc1d878f78f1d878f1d81d878f78f0d82dc78f78f2dc2dc78f7877871d878f69cb8fb8fd18b8f0a3907907b8f0e64d8b8fb8f000000b8fb87b87797b8f78fb8f78fa5c)) (by decide) (by decide) (by decide +kernel) (verified_append group1067_0 (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound1066 : excluded 0xffffffffcccccccc target 7 nodeState1066 :=
  joinSelected (ps := (group1066_0States ++ ([nodeState1067] ++ []))) (codes := (readCodes 79 0x82469c82369c49849869c4d84d88668234d869c92669c926a2b823a2b823bab92679779769c797a2b8237974e04d87974dc1d878f78f1d878f83382378f78f0d82dc78f78f2dc2dc78f7877871d878f69cb8fb8f92669c9261c71c70000870874d88660000000000000007970007971d878f1d878f0a3)) (by decide) (by decide) (by decide +kernel) (verified_append group1066_0 (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState1067] from ⟨nodeBound1067, True.intro⟩) (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro)))

end Rowsffffffffcccccccch11

end SixInput128114
