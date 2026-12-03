import RowSlice0429

namespace SixInput128114
open SynthesisBounds TableRestriction

namespace Rowsffffffffcccccccch11
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound1130 : excluded 0xffffffffcccccccc target 7 nodeState1130 :=
  joinSelected (ps := (group1130_0States ++ [])) (codes := (readCodes 34 0x92669c00069c82369ca2b69c8239279268234986a069c498bab4988268234987971d878f78f1d869c2ab69c0a300069c00069c)) (by decide) (by decide) (by decide +kernel) (verified_append group1130_0 (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro))

def group1118_4States : List Position := (readCodes 12 0xb76776765665565465a74674974474964564).map (stepNumber 0xffffffffcccccccc nodeState1118)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group1118_4 : verifiedNodes 0xffffffffcccccccc target 7 group1118_4States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 27 [2117], .cut 27 [2117], .cut 26 [5], .cut 27 [2117], .cut 26 [5], .cut 26 [5], .cut 64 [3074, 6], .cut 16 [3073, 5], .cut 64 [3074, 6], .cut 64 [3074, 6], .cut 26 [5], .cut 26 [5]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound1118 : excluded 0xffffffffcccccccc target 8 nodeState1118 :=
  joinSelected (ps := (group1118_0States ++ ([nodeState1119] ++ (group1118_1States ++ ([nodeState1121] ++ (group1118_2States ++ ([nodeState1126] ++ (group1118_3States ++ ([nodeState1127] ++ ([nodeState1129] ++ ([nodeState1130] ++ (group1118_4States ++ [])))))))))))) (codes := (readCodes 219 0x926864e3a82482369c69c823e3a82386469c69c82300082392700092792700092782300082300000049800069c69c4d80004d8000000bab4d88234d88669278668668238234d89274d84dc00049c79769c7977970007974dc69c4dc4dc0004dc7970007977970007974dc0004dc797823797c7aa2b82bc7a823823797a2b7977974d87974dca6e4dc4dc4d84d8797a6e7971d80001d878f69c78f78f00078f1d869c1d81d80001d878f00078f78f00078f1d80001d878f82378fa7ac33833a7a82382378fc3378f78f86678f2dc4d80d82dc8662dc78f4d878f78fba77871d87977871d8ba71d878f79778f0e469c69c0a3e3a0a30a369c69c0e4e3a0e30a30000a30000000000000000000000000000000000000000000000000000000007977970004dc4dc0007977970004dc4dc00078f78f0001d81d800078f78f0001d81d8000000b8f)) (by decide) (by decide) (by decide +kernel) (verified_append group1118_0 (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState1119] from ⟨nodeBound1119, True.intro⟩) (verified_append group1118_1 (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState1121] from ⟨nodeBound1121, True.intro⟩) (verified_append group1118_2 (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState1126] from ⟨nodeBound1126, True.intro⟩) (verified_append group1118_3 (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState1127] from ⟨nodeBound1127, True.intro⟩) (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState1129] from ⟨nodeBound1129, True.intro⟩) (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState1130] from ⟨nodeBound1130, True.intro⟩) (verified_append group1118_4 (show verifiedNodes 0xffffffffcccccccc target 7 [] from True.intro))))))))))))

def group1117_1States : List Position := (readCodes 2 0xd50550).map (stepNumber 0xffffffffcccccccc nodeState1117)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group1117_1 : verifiedNodes 0xffffffffcccccccc target 8 group1117_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 120 [], .cut 59 []] (by decide +kernel)

def nodeState1131 : Position := ([0x8c8c8c8c, 0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x3333333300000000, 0x5555555544444444], 2358021260, 3435973836, 5787213826776645696, 2)

def group1131_0States : List Position := (readCodes 6 0x920c20820f10b10710).map (stepNumber 0xffffffffcccccccc nodeState1131)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group1131_0 : verifiedNodes 0xffffffffcccccccc target 7 group1131_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 62 [], .cut 26 [5], .cut 62 [], .cut 33 [133], .cut 130 [69], .cut 34 [1157]] (by decide +kernel)

def nodeState1132 : Position := ([0x8c8c8c8c, 0xcccccccc, 0xffff0000cccc, 0xffff8c8ccccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x3333333300000000, 0x5555555544444444], 281473039781068, 2358021260, 281470681795788, 1)

def group1132_0States : List Position := (readCodes 2 0x330220).map (stepNumber 0xffffffffcccccccc nodeState1132)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group1132_0 : verifiedNodes 0xffffffffcccccccc target 6 group1132_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 34 [2181, 1190], .cut 33 [3205]] (by decide +kernel)

def nodeState1133 : Position := ([0xcccccccc, 0xffff0000cccc, 0xffff8c8ccccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x333333338c8c8c8c, 0x5555555544444444], 3689348816240938124, 2358021260, 3689348813882916864, 1)

def group1133_0States : List Position := (readCodes 2 0x320020).map (stepNumber 0xffffffffcccccccc nodeState1133)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group1133_0 : verifiedNodes 0xffffffffcccccccc target 5 group1133_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 34 [2112, 2054, 1120], .cut 1 [3205, 3107, 2055, 1152]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound1133 : excluded 0xffffffffcccccccc target 6 nodeState1133 :=
  joinSelected (ps := (group1133_0States ++ [])) (codes := (readCodes 81 0x69c8231c71c749849869c4d80870874d892349c7977974dc7974dc4dc7977974dc4d879769cd3669cd36823c33823c334d8c764d8c764dc7974dc7971d829c9261d88231d81d8c330d80d82dc1d80dc7971d879778f69cb8fb8f1e6b8f0a3907907b8f0e64d8b8fb87b87797b8f000b8fb8f0001d8b8fb8fa5c)) (by decide) (by decide) (by decide +kernel) (verified_append group1133_0 (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro))

def group1132_1States : List Position := (readCodes 3 0x331031021).map (stepNumber 0xffffffffcccccccc nodeState1132)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group1132_1 : verifiedNodes 0xffffffffcccccccc target 6 group1132_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 0 [3074, 2054], .cut 34 [2112, 2054], .cut 1 [3074, 2054, 3271]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound1132 : excluded 0xffffffffcccccccc target 7 nodeState1132 :=
  joinSelected (ps := (group1132_0States ++ ([nodeState1133] ++ (group1132_1States ++ [])))) (codes := (readCodes 94 0x82469c82369c49849869c4d84d88668234d849c7977974dc79782b8237977974dc4d879769cd3669cd36823c33823c334d8c764d8c764dc7974dc7971d829c9261d81d8c338231d80d80d82dc1d80dc7971d879778f69cb8fb8f926907b8f8664d8b8fb87b87797b8f000b8fb8f0001d8b8fb8f00069c9261c71c70000870874d88664dc7974dc7970001d8000)) (by decide) (by decide) (by decide +kernel) (verified_append group1132_0 (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState1133] from ⟨nodeBound1133, True.intro⟩) (verified_append group1132_1 (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro))))

def group1131_1States : List Position := (readCodes 3 0xb20e20a20).map (stepNumber 0xffffffffcccccccc nodeState1131)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group1131_1 : verifiedNodes 0xffffffffcccccccc target 7 group1131_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 34 [2181], .cut 0 [3074, 2054], .cut 33 [3205]] (by decide +kernel)

def nodeState1134 : Position := ([0x8c8c8c8c, 0xcccccccc, 0xffff00004040, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x3333333300000000, 0x5555555544444444], 281470681759808, 2358021260, 281470681795788, 3)

def group1134_0States : List Position := (readCodes 1 0x120).map (stepNumber 0xffffffffcccccccc nodeState1134)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group1134_0 : verifiedNodes 0xffffffffcccccccc target 6 group1134_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 34 [1157]] (by decide +kernel)

def nodeState1135 : Position := ([0xcccccccc, 0xffff00004040, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x333333338c8c8c8c, 0x5555555544444444], 3689348816240938124, 2358021260, 3689348813882916864, 1)

def group1135_0States : List Position := (readCodes 2 0x20310).map (stepNumber 0xffffffffcccccccc nodeState1135)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group1135_0 : verifiedNodes 0xffffffffcccccccc target 5 group1135_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 1 [3205, 3107, 2055, 1152], .cut 5 [3074, 2054, 1120]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound1135 : excluded 0xffffffffcccccccc target 6 nodeState1135 :=
  joinSelected (ps := (group1135_0States ++ [])) (codes := (readCodes 81 0x69c82369c7a049849869c4d84974974d892349c7977974dc7974dc4dc7977974dc4d87971d829c9261d88231d81d8c330d80d82dc1d80dc7971d879792669c92669c823c33823c338664d88664d8ba7797ba779778f69cb8fb8fd18b8f823907907b8f8664d8b8fb87b87797b8f1d8b8fb8f000000b8fb8f1e6)) (by decide) (by decide) (by decide +kernel) (verified_append group1135_0 (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro))

def group1134_1States : List Position := (readCodes 3 0x31321021).map (stepNumber 0xffffffffcccccccc nodeState1134)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group1134_1 : verifiedNodes 0xffffffffcccccccc target 6 group1134_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 33 [3074, 2054], .cut 1 [3074, 2054, 3271], .cut 5 [3074, 2054]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound1134 : excluded 0xffffffffcccccccc target 7 nodeState1134 :=
  joinSelected (ps := (group1134_0States ++ ([nodeState1135] ++ (group1134_1States ++ [])))) (codes := (readCodes 92 0x82469c82369c49849869c4d84d88668234d849c7977974dc79782b8237977974dc4d87971d829c9261d81d8c338231d80d80d82dc1d80dc7971d879792669c92669c823c33823c338664d88664d8ba7797ba779778f69cb8fb8f926907b8f8664d8b8fb87b87797b8f1d8b8fb8f000000b8fb8f00069c92669c7a00004974974d88664dc7974dc797000)) (by decide) (by decide) (by decide +kernel) (verified_append group1134_0 (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState1135] from ⟨nodeBound1135, True.intro⟩) (verified_append group1134_1 (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro))))

end Rowsffffffffcccccccch11

end SixInput128114
