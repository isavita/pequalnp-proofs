import RowSlice0424

namespace SixInput128114
open SynthesisBounds TableRestriction

namespace Rowsffffffffcccccccch11
def group1097_2States : List Position := (readCodes 1 0x574).map (stepNumber 0xffffffffcccccccc nodeState1097)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group1097_2 : verifiedNodes 0xffffffffcccccccc target 7 group1097_2States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 27 [1027, 5]] (by decide +kernel)

def nodeState1100 : Position := ([0xcccccccc, 0xaaff000088cc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x3333333300000000, 0x5050505040404040, 0x5500550044004400], 5787213826776645696, 1085102592520621068, 6148914690950186052, 3)

def group1100_0States : List Position := (readCodes 1 0x176).map (stepNumber 0xffffffffcccccccc nodeState1100)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group1100_0 : verifiedNodes 0xffffffffcccccccc target 6 group1100_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 8 [3075, 2053]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound1100 : excluded 0xffffffffcccccccc target 7 nodeState1100 :=
  joinSelected (ps := (group1100_0States ++ [])) (codes := (readCodes 29 0x1c769c0001c782369ca2b69c8231c79261c70871c73c71c749c1c778f1c7d361c7d361c7d361c7b8f1c70a3)) (by decide) (by decide) (by decide +kernel) (verified_append group1100_0 (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro))

def group1097_3States : List Position := (readCodes 6 0xb76776765665565465).map (stepNumber 0xffffffffcccccccc nodeState1097)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group1097_3 : verifiedNodes 0xffffffffcccccccc target 7 group1097_3States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 1 [3075, 2053], .cut 16 [3074, 2052], .cut 1 [3075, 2053], .cut 1 [3075, 2053], .cut 41 [2052], .cut 3 [2052, 36]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound1097 : excluded 0xffffffffcccccccc target 8 nodeState1097 :=
  joinSelected (ps := (group1097_0States ++ (group1097_1States ++ ([nodeState1098] ++ (group1097_2States ++ ([nodeState1100] ++ (group1097_3States ++ []))))))) (codes := (readCodes 180 0x69c8649268248231c71c78239268238641c71c7823000823a2b000a2ba2b000a2b8230008234d80004980871c70870870000874d81c70c708700008728f00028f28f00028f0870000870878230878669278668668238230879270870000003c70001c71c74dc0004dc0000007974dc8234dcc7aa2ba2bc7a8238234dca2b4dc0000870874dc28f28f4dc08708700028f28f0001c71c778fd3678f78f1c71c7000d36d360000000000001c71c7000d36d360001c71c7000d36d36000000000000823823000a2ba2b000823823000a2ba2b00008708700028f28f00008708700028f28f0000000000004dc4dc0000000000004dc4dc0000001d8b8f000b8f0a30000a30a30000a3b8f000b8f)) (by decide) (by decide) (by decide +kernel) (verified_append group1097_0 (verified_append group1097_1 (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState1098] from ⟨nodeBound1098, True.intro⟩) (verified_append group1097_2 (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState1100] from ⟨nodeBound1100, True.intro⟩) (verified_append group1097_3 (show verifiedNodes 0xffffffffcccccccc target 7 [] from True.intro)))))))

def group1078_3States : List Position := (readCodes 16 0x753e53653d53553c53453f43e43d43c43d52952552f51751).map (stepNumber 0xffffffffcccccccc nodeState1078)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group1078_3 : verifiedNodes 0xffffffffcccccccc target 8 group1078_3States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 34 [], .cut 34 [2144], .cut 1 [1027], .cut 106 [], .cut 80 [], .cut 24 [3075], .cut 24 [3075], .cut 25 [3075], .cut 24 [3075], .cut 26 [], .cut 26 [3075], .cut 58 [], .cut 58 [], .cut 26 [], .cut 171 [], .cut 55 []] (by decide +kernel)

def nodeState1101 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x3333333300000000, 0x5000500040004000, 0x5500550044004400, 0x5555555544444444], 5764695485038215168, 1085102592520621068, 6124988952853103616, 3)

def group1101_0States : List Position := (readCodes 2 0x550450).map (stepNumber 0xffffffffcccccccc nodeState1101)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group1101_0 : verifiedNodes 0xffffffffcccccccc target 7 group1101_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 69 [3075], .cut 9 [3]] (by decide +kernel)

def nodeState1102 : Position := ([0x8ccc8ccc, 0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x3333333300000000, 0x5500550044004400, 0x5555555544444444], 2362215628, 3435973836, 5764695485038215168, 2)

def nodeState1103 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x333333338ccc8ccc, 0x5500550044004400, 0x5555555544444444], 3689348816245132492, 2362215628, 3689348813882916864, 1)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound1103 : excluded 0xffffffffcccccccc target 6 nodeState1103 :=
  joinSelected (ps := []) (codes := (readCodes 77 0x69c1c78231c7863823a2ba2b8234980870870c7087babbab08728f0870879233c71c74dcba78234dc4dca640874dc087a661c778f1c71d71d878f78f1d878f1d81d878f08709708748778f1d81d878f1c79071c7d18907b8fb8f907b8f907907b0f0870e6087807b8f907907b8fd07907907917)) (by decide) (by decide) (by decide +kernel) (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro)

def group1102_0States : List Position := (readCodes 6 0x361061360260160060).map (stepNumber 0xffffffffcccccccc nodeState1102)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group1102_0 : verifiedNodes 0xffffffffcccccccc target 6 group1102_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 26 [], .cut 41 [1029], .cut 8 [2053], .cut 26 [3075], .cut 112 [69], .cut 9 [3, 3075, 2055]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound1102 : excluded 0xffffffffcccccccc target 7 nodeState1102 :=
  joinSelected (ps := ([nodeState1103] ++ (group1102_0States ++ []))) (codes := (readCodes 83 0x69c8241c78231c7823a2ba2b8234980870870c7087babbab0870878668230873c71c74dcba74dca2b8234dc0874dc087a661c778f1c71d71d878f78f1d878f83382378f08709708748778f1d81d878f1c7b8f1c7926000b8fb8f0001c79261c792600000000000000008728f0878664dcc7a4dcc7a1d878f1d878f0a3)) (by decide) (by decide) (by decide +kernel) (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState1103] from ⟨nodeBound1103, True.intro⟩) (verified_append group1102_0 (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro)))

def group1101_1States : List Position := (readCodes 13 0x454773573953553952552152751651551451750).map (stepNumber 0xffffffffcccccccc nodeState1101)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group1101_1 : verifiedNodes 0xffffffffcccccccc target 7 group1101_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 9 [3], .cut 4 [3075], .cut 34 [2144], .cut 4 [3075], .cut 34 [2144], .cut 77 [], .cut 80 [3074], .cut 77 [], .cut 41 [1026], .cut 58 [], .cut 27 [1091, 1060], .cut 41 [3074], .cut 1 [3075]] (by decide +kernel)

def nodeState1104 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x5500550044004400, 0x5555555544444444, 0x7333733340004000], 8301105202128240640, 3689348813882916864, 5764695485038215168, 1)

def group1104_0States : List Position := (readCodes 8 0xb64a64964864b54754760560).map (stepNumber 0xffffffffcccccccc nodeState1104)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group1104_0 : verifiedNodes 0xffffffffcccccccc target 6 group1104_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 9 [3, 1094], .cut 9 [3], .cut 41 [3074, 1026], .cut 41 [3074, 1026], .cut 1 [3075, 3075, 1027], .cut 16 [3074, 3074], .cut 26 [3075, 1026], .cut 1 [3075, 3075, 1027]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound1104 : excluded 0xffffffffcccccccc target 7 nodeState1104 :=
  joinSelected (ps := (group1104_0States ++ [])) (codes := (readCodes 75 0x1c78231c79268648249268238231c78641c7000a2ba2b000823823000a2ba2b00082382300000069c08782308786692786686682328f0879270874dc8234dcc7aa2ba2bc7a8238234dca2b4dc1d88231d878fc3378f78f82378f1d8c331d80a30000a3b0f823b0fb0f0009070a3823907)) (by decide) (by decide) (by decide +kernel) (verified_append group1104_0 (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro))

def group1101_2States : List Position := (readCodes 18 0xb76776b75775375b65765365764664564464754a54654254954554).map (stepNumber 0xffffffffcccccccc nodeState1101)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group1101_2 : verifiedNodes 0xffffffffcccccccc target 7 group1101_2States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 16 [3074, 3074], .cut 55 [3075], .cut 1 [3075], .cut 1 [3075], .cut 1 [3075, 3075], .cut 1 [3075, 3075], .cut 1 [3075, 3075], .cut 16 [3074, 3074], .cut 1 [3075, 3075], .cut 1 [3075, 3075], .cut 41 [2], .cut 26 [3075], .cut 41 [2], .cut 41 [2], .cut 79 [], .cut 41 [2], .cut 41 [3074], .cut 41 [3074]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound1101 : excluded 0xffffffffcccccccc target 8 nodeState1101 :=
  joinSelected (ps := (group1101_0States ++ ([nodeState1102] ++ (group1101_1States ++ ([nodeState1104] ++ (group1101_2States ++ [])))))) (codes := (readCodes 87 0x69c0000000000000000008649268248231c71c78239268238641c71c7823000823a2b000a2ba2b000a2b8230008238230008230000000000000000008230008234d80004980871c70870870000874d81c70c700000028f0000000001d80001d878f00078f78f00078f1d80001d80a30000a3b8f000b8fb8f000b8f0a30000a3)) (by decide) (by decide) (by decide +kernel) (verified_append group1101_0 (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState1102] from ⟨nodeBound1102, True.intro⟩) (verified_append group1101_1 (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState1104] from ⟨nodeBound1104, True.intro⟩) (verified_append group1101_2 (show verifiedNodes 0xffffffffcccccccc target 7 [] from True.intro))))))

end Rowsffffffffcccccccch11

end SixInput128114
