import RowSlice0427

namespace SixInput128114
open SynthesisBounds TableRestriction

namespace Rowsffffffffcccccccch11
def group0_10States : List Position := (readCodes 6 0xd53c53f43e43d43c43).map (stepNumber 0xffffffffcccccccc nodeState0)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group0_10 : verifiedNodes 0xffffffffcccccccc target 9 group0_10States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 24 [], .cut 24 [], .cut 25 [], .cut 24 [], .cut 26 [], .cut 27 []] (by decide +kernel)

def nodeState1116 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xa0a0a0a08080808, 0xf0f0f0f0c0c0c0c, 0x3333333300000000, 0x5555555544444444], 723401728347080712, 1085102592520621068, 6148914690950186052, 2)

def group1116_0States : List Position := (readCodes 25 0x743f32732e32632d32532c32432f31731e31631d31531c31431f30730e30630d30530c30430).map (stepNumber 0xffffffffcccccccc nodeState1116)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group1116_0 : verifiedNodes 0xffffffffcccccccc target 8 group1116_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 12 [], .cut 12 [2050], .cut 36 [], .cut 46 [], .cut 12 [], .cut 46 [], .cut 36 [], .cut 36 [64], .cut 6 [], .cut 6 [2050], .cut 170 [], .cut 46 [], .cut 6 [], .cut 6 [2050], .cut 6 [2050], .cut 6 [2050], .cut 56 [], .cut 56 [2050], .cut 171 [], .cut 46 [], .cut 56 [], .cut 193 [2050], .cut 46 [], .cut 46 [], .cut 26 []] (by decide +kernel)

def group1116_1States : List Position := (readCodes 20 0xf65e65d65c65f64b64764d63963563f53b53e53a53d53953c53853f43b43).map (stepNumber 0xffffffffcccccccc nodeState1116)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group1116_1 : verifiedNodes 0xffffffffcccccccc target 8 group1116_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 1 [2], .cut 26 [], .cut 64 [34], .cut 66 [2050], .cut 16 [2049], .cut 16 [2049], .cut 66 [2050], .cut 66 [2050], .cut 64 [3106], .cut 66 [2050], .cut 27 [], .cut 1 [1026], .cut 27 [], .cut 26 [], .cut 26 [], .cut 26 [], .cut 64 [2050], .cut 66 [2050], .cut 64 [2050], .cut 64 [2050]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound1116 : excluded 0xffffffffcccccccc target 9 nodeState1116 :=
  joinSelected (ps := (group1116_0States ++ (group1116_1States ++ []))) (codes := (readCodes 92 0x8649268640008231c71c70008239268230008641c71c700000000049800000000069c0000008648640000008238230000008648640000008238230000000004d80007970007970004dc0004dc0004dc0004dc00079700079700078f00078f0002dc0002dc0002dc0002dc00078f00078f000b8f000b8f0000e40000e40000e40000e4000b8f000b8f)) (by decide) (by decide) (by decide +kernel) (verified_append group1116_0 (verified_append group1116_1 (show verifiedNodes 0xffffffffcccccccc target 8 [] from True.intro)))

def nodeState1117 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x3333333300000000, 0x5050505040404040, 0x5555555544444444], 5787213826776645696, 1085102592520621068, 6148914690950186052, 3)

def group1117_0States : List Position := (readCodes 1 0x450).map (stepNumber 0xffffffffcccccccc nodeState1117)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group1117_0 : verifiedNodes 0xffffffffcccccccc target 8 group1117_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 62 []] (by decide +kernel)

def nodeState1118 : Position := ([0x40404040, 0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x3333333300000000, 0x5050505040404040, 0x5555555544444444], 1077952576, 3435973836, 5787213826776645696, 0)

def group1118_0States : List Position := (readCodes 7 0x830b20a20920820b10710).map (stepNumber 0xffffffffcccccccc nodeState1118)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group1118_0 : verifiedNodes 0xffffffffcccccccc target 7 group1118_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 62 [3074], .cut 26 [2053], .cut 33 [3074], .cut 34 [2112], .cut 34 [2112], .cut 33 [3074], .cut 8 [3074]] (by decide +kernel)

def nodeState1119 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xff00ff40cc40cc, 0xf0f0f0f0c0c0c0c, 0x3333333300000000, 0x5050505040404040, 0x5555555544444444], 71777215365005516, 1077952576, 71777214291247308, 1)

def group1119_0States : List Position := (readCodes 4 0x362062260160).map (stepNumber 0xffffffffcccccccc nodeState1119)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group1119_0 : verifiedNodes 0xffffffffcccccccc target 6 group1119_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 18 [1120], .cut 62 [], .cut 8 [3074, 6, 1184], .cut 77 [1125]] (by decide +kernel)

def nodeState1120 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff40cc40cc, 0xf0f0f0f0c0c0c0c, 0x3333333300000000, 0x5050505040404040, 0x5500550044004400], 6124988952853103616, 71777214291247308, 6148914690950186052, 3)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound1120 : excluded 0xffffffffcccccccc target 6 nodeState1120 :=
  joinSelected (ps := []) (codes := (readCodes 45 0x1c71cf7971c7823797a2b7978231c79261c749879769c79708749882682349879769c79749c1c73c71c749c49ca2b82349c49849c498a661d878f7877877972ab7970a3)) (by decide) (by decide) (by decide +kernel) (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro)

def group1119_1States : List Position := (readCodes 6 0x373173363263163063).map (stepNumber 0xffffffffcccccccc nodeState1119)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group1119_1 : verifiedNodes 0xffffffffcccccccc target 6 group1119_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 8 [3074, 6], .cut 184 [3074], .cut 8 [], .cut 9 [], .cut 1 [3074, 1060], .cut 68 [3074]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound1119 : excluded 0xffffffffcccccccc target 7 nodeState1119 :=
  joinSelected (ps := (group1119_0States ++ ([nodeState1120] ++ (group1119_1States ++ [])))) (codes := (readCodes 99 0x1c782469c82369c82392792782349869c4d80874d88668234d800069c00069c000000000000823a2b823a2b4d8a6e4d8a6e00079779769c000797797000797a2b823797797a6e4d87974dc1d878f78f1d81d878f78f1d878f83382378f78f0d82dc78f2dc78f78f2dc7877871d878f69c0a369c0e30a30000000a39074d80a34d81e4b8fb8f0a32ab7970a37972ab78f0a378f4a3)) (by decide) (by decide) (by decide +kernel) (verified_append group1119_0 (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState1120] from ⟨nodeBound1120, True.intro⟩) (verified_append group1119_1 (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro))))

def group1118_1States : List Position := (readCodes 5 0x940540140b30a30).map (stepNumber 0xffffffffcccccccc nodeState1118)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group1118_1 : verifiedNodes 0xffffffffcccccccc target 7 group1118_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 69 [3074], .cut 8 [3074], .cut 27 [1093], .cut 62 [3074], .cut 27 [1093]] (by decide +kernel)

def nodeState1121 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x3333333340404040, 0x5050505040404040, 0x5555555544444444], 3689348814960869440, 1077952576, 3689348813882916864, 1)

def group1121_0States : List Position := (readCodes 13 0x452761561751651551451750650550450740540).map (stepNumber 0xffffffffcccccccc nodeState1121)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group1121_0 : verifiedNodes 0xffffffffcccccccc target 6 group1121_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 1 [1061, 3107], .cut 1 [3074], .cut 1 [3074, 6, 1120], .cut 18 [1056], .cut 62 [], .cut 72 [2112, 1088], .cut 33 [3074, 6, 1120], .cut 73 [], .cut 62 [], .cut 34 [2112, 6, 1120], .cut 73 [2112], .cut 34 [2112, 6, 1120], .cut 8 [3074, 6, 1120]] (by decide +kernel)

def nodeState1122 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x3333333340404040, 0x50ff50ff40cc40cc, 0x5555555544444444], 5836472699329462476, 71777214291247308, 5787213826776645696, 1)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound1122 : excluded 0xffffffffcccccccc target 6 nodeState1122 :=
  joinSelected (ps := []) (codes := (readCodes 37 0x92669c92669c1c71c782369ca2b823823a2b49849869c4d8a6e4d84d8bab4d886608708792679779769c4dc2dc78f78f2dc2ab9079072ab)) (by decide) (by decide) (by decide +kernel) (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro)

def group1121_1States : List Position := (readCodes 1 0x652).map (stepNumber 0xffffffffcccccccc nodeState1121)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group1121_1 : verifiedNodes 0xffffffffcccccccc target 6 group1121_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 184 [3074, 6, 1120]] (by decide +kernel)

def nodeState1123 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x3333333340404040, 0x5000500040004000, 0x5555555544444444], 5764695485038215168, 71777214291247308, 5787213826776645696, 3)

def group1123_0States : List Position := (readCodes 2 0x254154).map (stepNumber 0xffffffffcccccccc nodeState1123)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group1123_0 : verifiedNodes 0xffffffffcccccccc target 5 group1123_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 9 [3074, 6, 1120], .cut 8 []] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound1123 : excluded 0xffffffffcccccccc target 6 nodeState1123 :=
  joinSelected (ps := (group1123_0States ++ [])) (codes := (readCodes 31 0xb2e1c71c782369c82300000082349849869c4d8bab4d886608708749c49c9264dc7971d878f78f1d8907b0fb0f907)) (by decide) (by decide) (by decide +kernel) (verified_append group1123_0 (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro))

def nodeState1124 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x3333333340404040, 0x5050505040404040, 0x55ff55ff44cc44cc], 6196766167144350924, 71777214291247308, 6148914690950186052, 1)

end Rowsffffffffcccccccch11

end SixInput128114
