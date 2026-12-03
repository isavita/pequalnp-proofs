import RowSlice0410

namespace SixInput128114
open SynthesisBounds TableRestriction

namespace Rowsffffffffcccccccch11
def group1019_3States : List Position := (readCodes 25 0xb76776775675575475b74774374a74674274974574174874474074b64a64964864b54a54654).map (stepNumber 0xffffffffcccccccc nodeState1019)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group1019_3 : verifiedNodes 0xffffffffcccccccc target 7 group1019_3States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 55 [1028], .cut 16 [1058, 1060], .cut 1 [1028], .cut 79 [1028], .cut 27 [3076], .cut 27 [3076], .cut 97 [1091], .cut 38 [], .cut 38 [], .cut 45 [1091], .cut 27 [], .cut 27 [1091], .cut 27 [3076], .cut 27 [3076], .cut 195 [1091], .cut 27 [3076], .cut 27 [1091], .cut 27 [1091], .cut 45 [1091], .cut 48 [1091], .cut 48 [1091, 1061], .cut 48 [1091], .cut 16 [1058, 1060], .cut 1 [2052, 1124], .cut 15 [1091]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound1019 : excluded 0xffffffffcccccccc target 8 nodeState1019 :=
  joinSelected (ps := (group1019_0States ++ (group1019_1States ++ ([nodeState1020] ++ (group1019_2States ++ ([nodeState1022] ++ (group1019_3States ++ []))))))) (codes := (readCodes 171 0x69cc74000c74823000823823000823c74000c748649268248231c71c78239268238641c71c70000000000000000000000000000000000000001c71c70003cf3cf0001c71c70003cf3cf0008238230000000000008238230000000004d80004d80870000870870000874d80004d84d80004d80871c70870870000874d81c70c708782308786692786686682382308792708700000028f4dc0004dc0000000000000000004dc0004dc4dc1c71c70003cf3cf0001c71c74dc3cf3cf4dc8234dcc7aa2b82bc7a8238234dca2b4dc0000007970000870874dc0004dc78f00078f00000000000000000078f00078fb8f000b8f0a30000a30a30000a3b8f000b8f)) (by decide) (by decide) (by decide +kernel) (verified_append group1019_0 (verified_append group1019_1 (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState1020] from ⟨nodeBound1020, True.intro⟩) (verified_append group1019_2 (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState1022] from ⟨nodeBound1022, True.intro⟩) (verified_append group1019_3 (show verifiedNodes 0xffffffffcccccccc target 7 [] from True.intro)))))))

def group1018_1States : List Position := (readCodes 16 0xe62662d62562c62462f52e52d52c52f42e42d42c42f32e32).map (stepNumber 0xffffffffcccccccc nodeState1018)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group1018_1 : verifiedNodes 0xffffffffcccccccc target 8 group1018_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 8 [1028], .cut 95 [], .cut 1 [1028], .cut 1 [1028], .cut 40 [1028], .cut 1 [1028], .cut 41 [1028], .cut 96 [], .cut 56 [1028], .cut 97 [], .cut 3 [3], .cut 98 [1028], .cut 45 [], .cut 45 [], .cut 3 [2051], .cut 56 [1028]] (by decide +kernel)

def nodeState1025 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x3333333300000000, 0x5500ff004400cc00, 0x5555555544444444], 6125175869829860352, 71777214291247308, 6149102338071383244, 3)

def group1025_0States : List Position := (readCodes 25 0xc53453f43e43d43c43d52952552f51751e51651d51551c51451f50750e50650d50550c50450).map (stepNumber 0xffffffffcccccccc nodeState1025)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group1025_0 : verifiedNodes 0xffffffffcccccccc target 7 group1025_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 0 [2149], .cut 141 [], .cut 36 [3173], .cut 141 [], .cut 0 [101], .cut 141 [], .cut 36 [1125], .cut 9 [1028, 4], .cut 1 [2148], .cut 3 [1028, 3076], .cut 3 [1028, 3076], .cut 3 [1028, 3076], .cut 1 [100], .cut 3 [1028, 3076], .cut 41 [3076], .cut 34 [2148], .cut 56 [1028], .cut 45 [], .cut 80 [1027], .cut 24 [1028, 3076], .cut 24 [1028, 3076], .cut 25 [1028, 3076], .cut 24 [1028, 3076], .cut 99 [], .cut 158 []] (by decide +kernel)

def group1025_1States : List Position := (readCodes 10 0xe63d63563c63f53753e53653d53553).map (stepNumber 0xffffffffcccccccc nodeState1025)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group1025_1 : verifiedNodes 0xffffffffcccccccc target 7 group1025_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 27 [2115], .cut 158 [], .cut 99 [], .cut 158 [], .cut 27 [1091], .cut 77 [], .cut 26 [1028, 3076], .cut 27 [3076, 1028], .cut 27 [3076, 1028], .cut 222 []] (by decide +kernel)

def nodeState1026 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x3333333300000000, 0x5050505040404040, 0x5500ff004400cc00], 5787213826776645696, 1085102592520621068, 6148914690950186052, 3)

def group1026_0States : List Position := (readCodes 6 0x765565953553a52952).map (stepNumber 0xffffffffcccccccc nodeState1026)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group1026_0 : verifiedNodes 0xffffffffcccccccc target 6 group1026_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 77 [1026], .cut 184 [3074, 1061, 3077], .cut 1 [1028, 3076, 1092], .cut 27 [3076, 1028], .cut 184 [3074, 1061], .cut 225 [2052]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound1026 : excluded 0xffffffffcccccccc target 7 nodeState1026 :=
  joinSelected (ps := (group1026_0States ++ [])) (codes := (readCodes 75 0x1c70001c73cf69c3cf3cf0003cf1c769c1c7823e3a823a2b69c69ca2be3aa2b82369c69c8239268239271c71c79279269268231c71c700000008749c1c71c70003cf3cf0001c71c749c3cf3cf1d81c71c778fd3678f78f1c71c71d8d361d70a31c71c7b8f926b8fb8f1c71c70a39260a3)) (by decide) (by decide) (by decide +kernel) (verified_append group1026_0 (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro))

def nodeState1027 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x3333333300000000, 0x5050505040404040, 0x5500ff004400cc00, 0x5555555544444444], 5787213826776645696, 1085102592520621068, 6148914690950186052, 3)

def group1027_0States : List Position := (readCodes 8 0x176076365265165065252152).map (stepNumber 0xffffffffcccccccc nodeState1027)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group1027_0 : verifiedNodes 0xffffffffcccccccc target 6 group1027_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 106 [3139], .cut 8 [1028, 3076], .cut 8 [3074], .cut 8 [1028, 3076], .cut 8 [], .cut 38 [2052], .cut 1 [3074, 3108], .cut 3 [3074, 1061]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound1027 : excluded 0xffffffffcccccccc target 7 nodeState1027 :=
  joinSelected (ps := (group1027_0States ++ [])) (codes := (readCodes 34 0x69c69c0000001c7000000000000824823823863823a2ba2b8238239279278230874dc0000004dc1d878f78f1d80a3b8fb8f0a3)) (by decide) (by decide) (by decide +kernel) (verified_append group1027_0 (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro))

def group1025_2States : List Position := (readCodes 20 0xf65b65e65a65d65965c65865f64e64d64c64f54754e54654d54554c54454).map (stepNumber 0xffffffffcccccccc nodeState1025)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group1025_2 : verifiedNodes 0xffffffffcccccccc target 7 group1025_2States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 1 [], .cut 1 [1028, 3076], .cut 16 [1027, 3075], .cut 16 [1027, 3075], .cut 1 [], .cut 1 [1028, 3076], .cut 1 [1028, 3076], .cut 1 [1028, 3076], .cut 64 [1028, 3076], .cut 66 [1028, 3076], .cut 64 [1028, 3076], .cut 64 [1028, 3076], .cut 1 [3075], .cut 98 [1028], .cut 3 [1028], .cut 3 [1028, 3076], .cut 3 [2052], .cut 15 [3075], .cut 1 [3], .cut 41 [1028, 3076]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound1025 : excluded 0xffffffffcccccccc target 8 nodeState1025 :=
  joinSelected (ps := (group1025_0States ++ (group1025_1States ++ ([nodeState1026] ++ ([nodeState1027] ++ (group1025_2States ++ [])))))) (codes := (readCodes 132 0x3cf3cf0000001c71c70000003cf3cf0000001c71c70008649268240008231c71c70008239268230008641c71c7000823000823000a2b000a2b000a2b000a2b0008230008230004d80004980000871c70870000870000870004d81c70c700008700008700028f00028f00028f00028f0000870000870000878230870008669278660008668238230000879270870000000007970001d80001d800078f00078f00078f00078f0001d80001d80000a30000a3000b8f000b8f000b8f000b8f0000a30000a3)) (by decide) (by decide) (by decide +kernel) (verified_append group1025_0 (verified_append group1025_1 (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState1026] from ⟨nodeBound1026, True.intro⟩) (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState1027] from ⟨nodeBound1027, True.intro⟩) (verified_append group1025_2 (show verifiedNodes 0xffffffffcccccccc target 7 [] from True.intro))))))

def group1018_2States : List Position := (readCodes 9 0xe53d53553c53f43e43d43c43f62).map (stepNumber 0xffffffffcccccccc nodeState1018)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group1018_2 : verifiedNodes 0xffffffffcccccccc target 8 group1018_2States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 45 [], .cut 24 [1028], .cut 24 [1028], .cut 25 [1028], .cut 24 [1028], .cut 26 [1028], .cut 27 [3076], .cut 27 [3076], .cut 101 []] (by decide +kernel)

def nodeState1028 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x3333333300000000, 0x5050505040404040, 0x5555ffff4444cccc], 5787213826776645696, 1085102592520621068, 6148914690950186052, 3)

def group1028_0States : List Position := (readCodes 2 0xd50c50).map (stepNumber 0xffffffffcccccccc nodeState1028)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group1028_0 : verifiedNodes 0xffffffffcccccccc target 7 group1028_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 73 [2112], .cut 59 [2176]] (by decide +kernel)

def nodeState1029 : Position := ([0x8c8c8c8c, 0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x3333333300000000, 0x5050505040404040, 0x5555ffff4444cccc], 2358021260, 3435973836, 5787213826776645696, 2)

end Rowsffffffffcccccccch11

end SixInput128114
