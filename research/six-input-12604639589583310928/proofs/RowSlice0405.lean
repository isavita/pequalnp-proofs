import RowSlice0404

namespace SixInput128114
open SynthesisBounds TableRestriction

namespace Rowsffffffffcccccccch11
def group0_4States : List Position := (readCodes 1 0xc21).map (stepNumber 0xffffffffcccccccc nodeState0)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group0_4 : verifiedNodes 0xffffffffcccccccc target 9 group0_4States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 3 []] (by decide +kernel)

def nodeState989 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xffffff00cccccc, 0xf0f0f0f0c0c0c0c, 0x3333333300000000, 0x5555555544444444], 72057589756382412, 281470681795788, 71777214291247308, 1)

def group989_0States : List Position := (readCodes 25 0xa51d51951c51f41e41a41d41941c41f31b31731f21b21e21621f30730e30630d30530c30430).map (stepNumber 0xffffffffcccccccc nodeState989)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group989_0 : verifiedNodes 0xffffffffcccccccc target 8 group989_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 0 [], .cut 43 [], .cut 7 [], .cut 7 [2148], .cut 0 [], .cut 0 [1124], .cut 7 [], .cut 43 [], .cut 3 [1124], .cut 3 [1124], .cut 3 [1124], .cut 3 [1124], .cut 1 [3172], .cut 3 [1124], .cut 3 [1124], .cut 6 [1124], .cut 13 [1124], .cut 13 [1124], .cut 6 [1124], .cut 6 [1124], .cut 6 [1124], .cut 48 [1124], .cut 48 [1124], .cut 48 [1124], .cut 19 [1124]] (by decide +kernel)

def group989_1States : List Position := (readCodes 12 0xc42f32b32732f61e61a61d61961c61f51e51).map (stepNumber 0xffffffffcccccccc nodeState989)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group989_1 : verifiedNodes 0xffffffffcccccccc target 8 group989_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 19 [1124], .cut 48 [1124], .cut 33 [1124], .cut 45 [], .cut 45 [], .cut 15 [1124], .cut 15 [1124], .cut 34 [1124], .cut 1 [2148], .cut 3 [1124], .cut 3 [1124], .cut 50 [1124]] (by decide +kernel)

def nodeState990 : Position := ([0xcccccccc, 0xffff0000cccc, 0xffffff00cccccc, 0xf0f0f0f0c0c0c0c, 0xfff0fff0ccc0ccc, 0x3333333300000000, 0x5555555544444444], 1152657617735912652, 71777214291247308, 1085102592520621068, 1)

def group990_0States : List Position := (readCodes 25 0x842442042f32b32e32632d32c32832432f41b41e41641d41c41841441f40740e40d40540c40).map (stepNumber 0xffffffffcccccccc nodeState990)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group990_0 : verifiedNodes 0xffffffffcccccccc target 7 group990_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 78 [1124], .cut 9 [2179], .cut 9 [2179, 2148], .cut 69 [1091], .cut 9 [2179], .cut 55 [1124], .cut 3 [68, 1157], .cut 4 [1091], .cut 4 [1091], .cut 13 [1124, 2179], .cut 3 [2116, 1157], .cut 4 [1091], .cut 43 [1091], .cut 43 [1091], .cut 43 [1091], .cut 6 [67, 1124], .cut 43 [1091], .cut 13 [1124, 2179], .cut 43 [1091], .cut 43 [1091], .cut 6 [3139, 1124], .cut 38 [1124], .cut 6 [], .cut 6 [1124], .cut 6 [1091]] (by decide +kernel)

def group990_1States : List Position := (readCodes 25 0xd63c63f53e53d53c53f43b43743f62e62a62d62962c62f52e52d52c52f42b42e42642d42c42).map (stepNumber 0xffffffffcccccccc nodeState990)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group990_1 : verifiedNodes 0xffffffffcccccccc target 7 group990_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 6 [1124, 1124], .cut 13 [1124, 2179], .cut 3 [2116, 1157], .cut 4 [1091], .cut 6 [3139, 1124], .cut 38 [1124], .cut 1 [1124, 1124], .cut 1 [1124, 1124], .cut 16 [1091, 1091], .cut 1 [1124, 1124], .cut 43 [1091], .cut 45 [1091], .cut 45 [1091], .cut 77 [], .cut 43 [1091], .cut 34 [1124, 1124], .cut 1 [2115, 1157], .cut 8 [1124], .cut 8 [1124], .cut 24 [1124, 1124], .cut 24 [1124, 1124], .cut 25 [1124, 1124], .cut 24 [1124, 1124], .cut 26 [1124, 1124], .cut 27 [1124, 1124]] (by decide +kernel)

def group990_2States : List Position := (readCodes 1 0xe63).map (stepNumber 0xffffffffcccccccc nodeState990)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group990_2 : verifiedNodes 0xffffffffcccccccc target 7 group990_2States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 89 [1091]] (by decide +kernel)

def nodeState991 : Position := ([0xcccccccc, 0xffff0000cccc, 0xffffff00cccccc, 0xf0f0f0f0c0c0c0c, 0xfff0fff0ccc0ccc, 0x3333333300000000, 0x5050505040404040, 0x5555555544444444], 5787213826776645696, 1085102592520621068, 6148914690950186052, 3)

def group991_0States : List Position := (readCodes 4 0x262162261161).map (stepNumber 0xffffffffcccccccc nodeState991)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group991_0 : verifiedNodes 0xffffffffcccccccc target 6 group991_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 34 [1124, 1124], .cut 6 [2052, 1157, 1157], .cut 34 [1091, 1157], .cut 77 [1026]] (by decide +kernel)

def nodeState992 : Position := ([0xcccccccc, 0xffff0000cccc, 0xffffff00cccccc, 0xccc0ccc0ccc0ccc, 0xf0f0f0f0c0c0c0c, 0x5050505040404040, 0x5555555544444444], 922126094231669964, 1152657617735912652, 3689348813882916864, 2)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound992 : excluded 0xffffffffcccccccc target 6 nodeState992 :=
  joinSelected (ps := []) (codes := (readCodes 25 0x1c769c82369c8248239279278234d88234d88667977974dcc7a8231d81d83d89079070a390f)) (by decide) (by decide) (by decide +kernel) (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro)

def group991_1States : List Position := (readCodes 3 0x74364064).map (stepNumber 0xffffffffcccccccc nodeState991)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group991_1 : verifiedNodes 0xffffffffcccccccc target 6 group991_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 8 [1124], .cut 8 [1124, 3107], .cut 26 [1124, 36]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound991 : excluded 0xffffffffcccccccc target 7 nodeState991 :=
  joinSelected (ps := (group991_0States ++ ([nodeState992] ++ (group991_1States ++ [])))) (codes := (readCodes 34 0x1c782469c82369c82392792782369cba769c000000ba7ba7000823000823b270874dc0000004dc1d80000001d80a3b8fb8f0a3)) (by decide) (by decide) (by decide +kernel) (verified_append group991_0 (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState992] from ⟨nodeBound992, True.intro⟩) (verified_append group991_1 (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro))))

def group990_3States : List Position := (readCodes 4 0xd54954c54454).map (stepNumber 0xffffffffcccccccc nodeState990)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group990_3 : verifiedNodes 0xffffffffcccccccc target 7 group990_3States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 1 [1124, 1124], .cut 1 [1124, 1124], .cut 1 [1124, 1124], .cut 1 [1124, 1124]] (by decide +kernel)

def nodeState993 : Position := ([0xcccccccc, 0xffff0000cccc, 0xffffff00cccccc, 0xccc0ccc0ccc0ccc, 0xf0f0f0f0c0c0c0c, 0x5555555544444444], 922126094231669964, 1152657617735912652, 3689348813882916864, 2)

def group993_0States : List Position := (readCodes 5 0x730e30d30530c30).map (stepNumber 0xffffffffcccccccc nodeState993)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group993_0 : verifiedNodes 0xffffffffcccccccc target 6 group993_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 51 [1124, 2115], .cut 9 [2179], .cut 55 [1124], .cut 69 [1091, 2112], .cut 9 [2179, 1094]] (by decide +kernel)

def nodeState994 : Position := ([0xcccccccc, 0xffff0000cccc, 0xffffff00cccccc, 0xccc0ccc00000000, 0xccc0ccc0ccc0ccc, 0xf0f0f0f0c0c0c0c, 0x5555555544444444], 922126094016970752, 3435973836, 922126094231669964, 3)

def group994_0States : List Position := (readCodes 8 0x163353153232132341231131).map (stepNumber 0xffffffffcccccccc nodeState994)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group994_0 : verifiedNodes 0xffffffffcccccccc target 5 group994_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 7 [2148, 1124, 2144], .cut 53 [1155, 1124, 2144], .cut 82 [1091, 64, 3079], .cut 7 [1091, 2112, 2214], .cut 53 [1155, 1124, 2144], .cut 8 [1124, 3170], .cut 25 [1124, 102, 1157, 2176], .cut 36 [1124, 1124, 2144]] (by decide +kernel)

def nodeState995 : Position := ([0xcccccccc, 0xffff0000cccc, 0xffffff00cccccc, 0xccc0ccc0ccc0ccc, 0xf0f0f0f0c0c0c0c, 0x5111511144444444], 5841539326277862468, 922126094016970752, 6148914690950186052, 3)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound995 : excluded 0xffffffffcccccccc target 5 nodeState995 :=
  joinSelected (ps := []) (codes := (readCodes 24 0x4980870870c71c73c71c71cf08708f0878661c749c1c74dc1c769c1c71d71c790f1c7f20)) (by decide) (by decide) (by decide +kernel) (show verifiedNodes 0xffffffffcccccccc target 4 [] from True.intro)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound994 : excluded 0xffffffffcccccccc target 6 nodeState994 :=
  joinSelected (ps := (group994_0States ++ ([nodeState995] ++ []))) (codes := (readCodes 63 0x4980870870c71c73c71c71cf08708f0878660001c70001c70000870000878231c749c1c74dc0874dc0876977977974dcc7a4dc0000004dc1c769c1c71d70870970874870001d81d83d81d80000001d878f1c790f1c7f2008786608780f0a3)) (by decide) (by decide) (by decide +kernel) (verified_append group994_0 (verified_append (show verifiedNodes 0xffffffffcccccccc target 5 [nodeState995] from ⟨nodeBound995, True.intro⟩) (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro)))

def group993_1States : List Position := (readCodes 14 0xf43e43d43c43f32e32d32c32f31b31e31d31c31831).map (stepNumber 0xffffffffcccccccc nodeState993)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group993_1 : verifiedNodes 0xffffffffcccccccc target 6 group993_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 102 [1124, 2115], .cut 102 [1124, 2115], .cut 43 [1091, 2112], .cut 43 [1091, 2112], .cut 82 [1091, 64], .cut 82 [1091, 64], .cut 43 [1091, 2112], .cut 43 [1091, 2112], .cut 43 [1091, 2112], .cut 38 [1124, 2116], .cut 25 [1124, 1124, 2144], .cut 24 [1124, 1124, 2144], .cut 8 [1124, 3170], .cut 24 [1124, 1124, 2144]] (by decide +kernel)

end Rowsffffffffcccccccch11

end SixInput128114
