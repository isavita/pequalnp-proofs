import RowSlice0435

namespace SixInput128114
open SynthesisBounds TableRestriction

namespace Rowsffffffffcccccccch11
def group1167_0States : List Position := (readCodes 2 0x251151).map (stepNumber 0xffffffffcccccccc nodeState1167)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group1167_0 : verifiedNodes 0xffffffffcccccccc target 5 group1167_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 73 [133, 1094], .cut 62 [133, 1094]] (by decide +kernel)

def nodeState1169 : Position := ([0xcccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x333333338c8c8c8c, 0x5050505040404040, 0x5555ffff4444cccc], 6149102338071383244, 281470681795788, 6148914690950186052, 1)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound1169 : excluded 0xffffffffcccccccc target 5 nodeState1169 :=
  joinSelected (ps := []) (codes := (readCodes 35 0x91869c9179174e34a39171c71c749849869c4d87ab4a39174d891749c7977974dc4dc7977974dc7974dc9177977974dc4d87971d8)) (by decide) (by decide) (by decide +kernel) (show verifiedNodes 0xffffffffcccccccc target 4 [] from True.intro)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound1167 : excluded 0xffffffffcccccccc target 6 nodeState1167 :=
  joinSelected (ps := ([nodeState1168] ++ (group1167_0States ++ ([nodeState1169] ++ [])))) (codes := (readCodes 74 0xd1869cd17d17863823d17d1782349869c4d8bab823d174d8d1749c7977974dc4dc7977974dc7974dcd177977974dc4d8797a1c69c00069ca5c000000a5c917917a5cd178584d8a5c4d885c797b977971e6b8fb8f69c1e6b8fb8f1e6b8fd17907907b8f4d8000b8fb87b871e6b8f78f)) (by decide) (by decide) (by decide +kernel) (verified_append (show verifiedNodes 0xffffffffcccccccc target 5 [nodeState1168] from ⟨nodeBound1168, True.intro⟩) (verified_append group1167_0 (verified_append (show verifiedNodes 0xffffffffcccccccc target 5 [nodeState1169] from ⟨nodeBound1169, True.intro⟩) (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro))))

def group1166_0States : List Position := (readCodes 2 0x930b10).map (stepNumber 0xffffffffcccccccc nodeState1166)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group1166_0 : verifiedNodes 0xffffffffcccccccc target 6 group1166_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 2 [3074, 2054, 1120], .cut 59 [1056]] (by decide +kernel)

def nodeState1170 : Position := ([0xc0c0c0c0, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x333333338c8c8c8c, 0x5050505040404040, 0x5555555544444444], 3233857728, 3435973836, 1085102592520621068, 2)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound1170 : excluded 0xffffffffcccccccc target 6 nodeState1170 :=
  joinSelected (ps := []) (codes := (readCodes 74 0x92669c0a369c0e30a39279270a30a669c0e6bab0a30e60a392749c7977974dc4dc7977974dc7974dc4dc7977974dc4dc7971d878f78f1d81d878f78f1d878f1d81d878f78f2dc2dc78f7877871d878f1e6b8fb8f69c1e6b8fb8f1e6b8f0a39079074d8b87b87797b8f78fb8f78f2dc)) (by decide) (by decide) (by decide +kernel) (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro)

def group1166_1States : List Position := (readCodes 10 0x751651551451750650550450740540).map (stepNumber 0xffffffffcccccccc nodeState1166)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group1166_1 : verifiedNodes 0xffffffffcccccccc target 6 group1166_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 1 [1061, 3107], .cut 1 [3074], .cut 62 [1061], .cut 120 [1026, 1088], .cut 1 [3074, 2054, 1120], .cut 18 [3232, 1088], .cut 33 [3074, 2054, 1120], .cut 73 [1061], .cut 62 [1061], .cut 34 [2112, 2054, 1120]] (by decide +kernel)

def nodeState1171 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x333333338c8c8c8c, 0x5050505040404040, 0x5555ffff4444cccc], 6149102338071383244, 281470681795788, 6148914690950186052, 1)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound1171 : excluded 0xffffffffcccccccc target 6 nodeState1171 :=
  joinSelected (ps := []) (codes := (readCodes 39 0xd3669c82369cc738239271c71c749849869c4d8bab8234d84d892749c7977974dc4dc7977974dc7974dc4dc7977974dc4d87971d869cb8fb8fe1c)) (by decide) (by decide) (by decide +kernel) (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro)

def group1166_2States : List Position := (readCodes 2 0x452761).map (stepNumber 0xffffffffcccccccc nodeState1166)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group1166_2 : verifiedNodes 0xffffffffcccccccc target 6 group1166_2States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 34 [2112, 2054, 1120], .cut 8 [3074, 2054, 1120]] (by decide +kernel)

def nodeState1172 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x333333338c8c8c8c, 0x50ff50ff40cc40cc, 0x5555555544444444], 5836472699329462476, 71777214291247308, 5787213826776645696, 1)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound1172 : excluded 0xffffffffcccccccc target 6 nodeState1172 :=
  joinSelected (ps := []) (codes := (readCodes 37 0x92669c92669c69c8231c71c7a2b823823a2b49849869c4d8a6e4d84d8bab0870874d892392679779769c4dc2dc78f78f2dc3eeb8fb8f3ee)) (by decide) (by decide) (by decide +kernel) (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro)

def group1166_3States : List Position := (readCodes 1 0x652).map (stepNumber 0xffffffffcccccccc nodeState1166)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group1166_3 : verifiedNodes 0xffffffffcccccccc target 6 group1166_3States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 184 [3074, 2054, 1120]] (by decide +kernel)

def nodeState1173 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x333333338c8c8c8c, 0x5000500040004000, 0x5555555544444444], 5764695485038215168, 71777214291247308, 5787213826776645696, 3)

def group1173_0States : List Position := (readCodes 2 0x254154).map (stepNumber 0xffffffffcccccccc nodeState1173)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group1173_0 : verifiedNodes 0xffffffffcccccccc target 5 group1173_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 135 [1061], .cut 1 [3074, 2054, 1120]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound1173 : excluded 0xffffffffcccccccc target 6 nodeState1173 :=
  joinSelected (ps := (group1173_0States ++ [])) (codes := (readCodes 31 0xb2e69c8231c71c782300000082349849869c4d8bab0870874d892349c49c9264dc7971d878f78f1d81e6b8fb8f1e6)) (by decide) (by decide) (by decide +kernel) (verified_append group1173_0 (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro))

def nodeState1174 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x333333338c8c8c8c, 0x5050505040404040, 0x55ff55ff44cc44cc], 6196766167144350924, 71777214291247308, 6148914690950186052, 1)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound1174 : excluded 0xffffffffcccccccc target 6 nodeState1174 :=
  joinSelected (ps := []) (codes := (readCodes 27 0xb2e69c82369ca6b8239271c71c769c498498a6ebab82349849892749c29c78f78f2dc69cb8fb8fe1c)) (by decide) (by decide) (by decide +kernel) (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro)

def nodeState1175 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x333333338c8c8c8c, 0x5050505040404040, 0x5500550044004400], 6124988952853103616, 71777214291247308, 6148914690950186052, 3)

def group1175_0States : List Position := (readCodes 1 0x165).map (stepNumber 0xffffffffcccccccc nodeState1175)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group1175_0 : verifiedNodes 0xffffffffcccccccc target 5 group1175_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 41 [3074, 2054, 1120]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound1175 : excluded 0xffffffffcccccccc target 6 nodeState1175 :=
  joinSelected (ps := (group1175_0States ++ [])) (codes := (readCodes 30 0x92669c00069c69ca2b69c8238239271c71c74986a069c498bab8234984989277971d878f78f1d869cb8fb8fe1c)) (by decide) (by decide) (by decide +kernel) (verified_append group1175_0 (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro))

def group1166_4States : List Position := (readCodes 16 0xb65765664464754654554454a63663963463953553b43843).map (stepNumber 0xffffffffcccccccc nodeState1166)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group1166_4 : verifiedNodes 0xffffffffcccccccc target 6 group1166_4States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 59 [1056], .cut 214 [69, 1088], .cut 27 [69, 1088], .cut 27 [69, 1088], .cut 26 [2053, 1088], .cut 27 [69, 1088], .cut 26 [2053, 1088], .cut 26 [2053, 1088], .cut 64 [3074, 2054, 1120], .cut 120 [1026, 1088], .cut 64 [3074, 2054, 1120], .cut 64 [3074, 2054, 1120], .cut 234 [2053, 1088], .cut 59 [1056], .cut 26 [2053, 1088], .cut 26 [2053, 1088]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound1166 : excluded 0xffffffffcccccccc target 7 nodeState1166 :=
  joinSelected (ps := ([nodeState1167] ++ (group1166_0States ++ ([nodeState1170] ++ (group1166_1States ++ ([nodeState1171] ++ (group1166_2States ++ ([nodeState1172] ++ (group1166_3States ++ ([nodeState1173] ++ ([nodeState1174] ++ ([nodeState1175] ++ (group1166_4States ++ []))))))))))))) (codes := (readCodes 231 0x92686469c69c82300082382369c69c86400086382300082392700092792700092782300082300000049800069c69c4d80004d8000000bab0008238234d89274d84d88234d80009279274dc00049c79769c7977970007974dc69c4dc4dc0004dc7970007977970007974dc0004dc7978237974dca2b4dc4dc8234dc797a2b7977974d87974dca6e4dc4dc4d84d8797a6e7971d80001d878f69c78f78f00078f1d869c1d81d80001d878f00078f78f00078f1d80001d878f82378f1d8c331d81d88231d878fc3378f78f86678f2dc4d80d82dc8662dc78f4d878f78fba77871d87977871d8ba71d878f79778f1e669c69cb8fe3ab8fb8f69cb8f1e6e3ae1c1e60001e6b8f000b8fb8f000b8f1e60001e6b8f000b8f1e68230a31e6000907b8f823907b8f4d8b8f0008660e60004d84d8b8f866b8fb8f797b871e6ba7b871e6797797b8fba7b8f00078f78fb8fa7ab8fb8f78f78f000a7aa5c)) (by decide) (by decide) (by decide +kernel) (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState1167] from ⟨nodeBound1167, True.intro⟩) (verified_append group1166_0 (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState1170] from ⟨nodeBound1170, True.intro⟩) (verified_append group1166_1 (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState1171] from ⟨nodeBound1171, True.intro⟩) (verified_append group1166_2 (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState1172] from ⟨nodeBound1172, True.intro⟩) (verified_append group1166_3 (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState1173] from ⟨nodeBound1173, True.intro⟩) (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState1174] from ⟨nodeBound1174, True.intro⟩) (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState1175] from ⟨nodeBound1175, True.intro⟩) (verified_append group1166_4 (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro)))))))))))))

end Rowsffffffffcccccccch11

end SixInput128114
