import RowSlice0422

namespace SixInput128114
open SynthesisBounds TableRestriction

namespace Rowsffffffffcccccccch11
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound1079 : excluded 0xffffffffcccccccc target 8 nodeState1079 :=
  joinSelected (ps := (group1079_0States ++ ([nodeState1080] ++ (group1079_1States ++ ([nodeState1083] ++ (group1079_2States ++ ([nodeState1084] ++ (group1079_3States ++ (group1079_4States ++ ([nodeState1087] ++ (group1079_5States ++ ([nodeState1089] ++ (group1079_6States ++ []))))))))))))) (codes := (readCodes 219 0xb2e8649268248231c71c78239268238641c71c7823000823a2b000a2ba2b000a2b8230008234d80004980871c70870870000874d81c70c708700008728f00028f28f00028f0870000870878230878669278668668238230879270870000003c70001c71c74dc0004dc000000ba74dc8234dcc7aa2ba2bc7a8238234dca2b4dc0000870874dc28f28f4dc08708700028f28f1d81c71c778fd3678f78f1c71c71d8d361d71d80001d878f00078f78f00078f1d80001d878f82378fa7ac33833a7a82382378fc3378f78f0870872dc4970972dc08708778f49748778f00078f1d84dc1d81d80001d878f4dc78f0e41c71c70a39260a30a31c71c70e49260e30a30000a300000000000000000000000000000000000000000000000028f28f00008708700028f28f00008708700000000000078f78f0001d81d800078f78f0001d81d8000000b8f)) (by decide) (by decide) (by decide +kernel) (verified_append group1079_0 (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState1080] from ⟨nodeBound1080, True.intro⟩) (verified_append group1079_1 (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState1083] from ⟨nodeBound1083, True.intro⟩) (verified_append group1079_2 (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState1084] from ⟨nodeBound1084, True.intro⟩) (verified_append group1079_3 (verified_append group1079_4 (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState1087] from ⟨nodeBound1087, True.intro⟩) (verified_append group1079_5 (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState1089] from ⟨nodeBound1089, True.intro⟩) (verified_append group1079_6 (show verifiedNodes 0xffffffffcccccccc target 7 [] from True.intro)))))))))))))

def group1078_1States : List Position := (readCodes 3 0x650d50550).map (stepNumber 0xffffffffcccccccc nodeState1078)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group1078_1 : verifiedNodes 0xffffffffcccccccc target 8 group1078_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 9 [], .cut 182 [], .cut 112 []] (by decide +kernel)

def nodeState1090 : Position := ([0x88cc88cc, 0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x3333333300000000, 0x5500550044004400, 0x5555555544444444], 2295105740, 3435973836, 6124988952853103616, 2)

def group1090_0States : List Position := (readCodes 14 0xb40a40940840b30a30930830b20a20920820b10710).map (stepNumber 0xffffffffcccccccc nodeState1090)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group1090_0 : verifiedNodes 0xffffffffcccccccc target 7 group1090_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 112 [3075], .cut 41 [5], .cut 35 [3075], .cut 0 [3075], .cut 0 [3075], .cut 232 [3075], .cut 1 [101, 3108], .cut 187 [2053], .cut 41 [2053], .cut 1 [3173, 3108], .cut 12 [3075], .cut 58 [], .cut 112 [3075], .cut 12 [3075]] (by decide +kernel)

def nodeState1091 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x3333333388cc88cc, 0x5500550044004400, 0x5555555544444444], 3689348816178022604, 2295105740, 3689348813882916864, 1)

def group1091_0States : List Position := (readCodes 25 0x653553453a62662962462952552b42842b32832751651551451721521750650550450740540).map (stepNumber 0xffffffffcccccccc nodeState1091)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group1091_0 : verifiedNodes 0xffffffffcccccccc target 6 group1091_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 1 [1061, 3108], .cut 1 [3075], .cut 112 [], .cut 233 [1027, 1088], .cut 1 [3075, 2054, 1120], .cut 9 [3, 2054, 1120], .cut 42 [2149, 1088], .cut 3 [3075, 2054, 1120], .cut 4 [3075, 2054, 1120], .cut 97 [101, 1088], .cut 69 [1061], .cut 34 [2144, 2054, 1120], .cut 50 [2053, 1088, 3141], .cut 77 [101, 1088], .cut 81 [2053, 1088, 3141], .cut 209 [101, 1088], .cut 56 [2053, 1088], .cut 106 [101, 1088], .cut 41 [2053, 1088], .cut 106 [101, 1088], .cut 41 [2053, 1088], .cut 41 [2053, 1088], .cut 26 [3075, 2054, 1120], .cut 58 [5, 1088], .cut 171 [2052, 1088]] (by decide +kernel)

def nodeState1092 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x3333333388cc88cc, 0x5000500040004000, 0x5555555544444444], 5764695485038215168, 1085102592520621068, 6124988952853103616, 3)

def group1092_0States : List Position := (readCodes 2 0x254154).map (stepNumber 0xffffffffcccccccc nodeState1092)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group1092_0 : verifiedNodes 0xffffffffcccccccc target 5 group1092_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 68 [1061], .cut 1 [3075, 2054, 1120]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound1092 : excluded 0xffffffffcccccccc target 6 nodeState1092 :=
  joinSelected (ps := (group1092_0States ++ [])) (codes := (readCodes 23 0xb2e1c78231c769c8230000008234980870870c728fba71d878f78f1d8907b8fb8f907)) (by decide) (by decide) (by decide +kernel) (verified_append group1092_0 (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro))

def group1091_1States : List Position := (readCodes 1 0x563).map (stepNumber 0xffffffffcccccccc nodeState1091)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group1091_1 : verifiedNodes 0xffffffffcccccccc target 6 group1091_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 27 [1027, 6, 1120]] (by decide +kernel)

def nodeState1093 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x3333333388cc88cc, 0x5050505040404040, 0x5500550044004400], 5787213826776645696, 1085102592520621068, 6148914690950186052, 3)

def group1093_0States : List Position := (readCodes 1 0x165).map (stepNumber 0xffffffffcccccccc nodeState1093)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group1093_0 : verifiedNodes 0xffffffffcccccccc target 5 group1093_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 8 [2053, 1088, 3141]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound1093 : excluded 0xffffffffcccccccc target 6 nodeState1093 :=
  joinSelected (ps := (group1093_0States ++ [])) (codes := (readCodes 25 0x1c7b2e0001c7823a2b69c69c1c79271c78230871c73c71c749c1c778f1c71d71c79071c7d18)) (by decide) (by decide) (by decide +kernel) (verified_append group1093_0 (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro))

def group1091_2States : List Position := (readCodes 8 0xb65765664464754654554454).map (stepNumber 0xffffffffcccccccc nodeState1091)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group1091_2 : verifiedNodes 0xffffffffcccccccc target 6 group1091_2States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 1 [3075, 2054, 1120], .cut 233 [1027, 1088], .cut 1 [3075, 2054, 1120], .cut 1 [3075, 2054, 1120], .cut 202 [2053, 1088, 3141], .cut 92 [2053, 1088], .cut 41 [2053, 1088], .cut 41 [2053, 1088]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound1091 : excluded 0xffffffffcccccccc target 7 nodeState1091 :=
  joinSelected (ps := (group1091_0States ++ ([nodeState1092] ++ (group1091_1States ++ ([nodeState1093] ++ (group1091_2States ++ [])))))) (codes := (readCodes 231 0xb2e8641c71c78230008238231c71c7864000863823000823a2b000a2ba2b000a2b8230008234d80004980871c70870870000874d81c70c708700008728f00028f28f00028f08700008728f82328f08792708708782308728f92728f0000003c70001c71c74dc0004dc000000ba70008238234dca2b4dc4dc8234dc000a2ba640000870874dc28f28f4dc08708700028f28f1d81c71c778fd3678f78f1c71c71d8d361d71d80001d878f00078f78f00078f1d80001d878f82378f1d8c331d81d88231d878fc3378f78f0870872dc4970972dc08708778f49748778f00078f1d84dc1d81d80001d878f4dc78f1e61c71c79079269079071c71c71e6926d18907000907b8f000b8fb8f000b8f907000907b8f000b8f907823907907000907b8f823b0f9070870872ab8660e62ab087087907866807b8f4dcb8f907c7a9079074dc907b8fc7ab8fd1778fd07907a7a90790778f907d17a7a917)) (by decide) (by decide) (by decide +kernel) (verified_append group1091_0 (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState1092] from ⟨nodeBound1092, True.intro⟩) (verified_append group1091_1 (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState1093] from ⟨nodeBound1093, True.intro⟩) (verified_append group1091_2 (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro))))))

def group1090_1States : List Position := (readCodes 25 0x473963563b43843762662562462732532b71871b61761361b70a70970870960560160950550).map (stepNumber 0xffffffffcccccccc nodeState1090)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group1090_1 : verifiedNodes 0xffffffffcccccccc target 7 group1090_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 112 [3075], .cut 16 [3074, 2053], .cut 41 [1029], .cut 233 [1027], .cut 41 [1029], .cut 8 [3075], .cut 1 [3075, 1062], .cut 1 [2053, 3108], .cut 8 [3075], .cut 9 [3, 2054], .cut 9 [3, 2054], .cut 9 [3, 2054], .cut 112 [3075], .cut 182 [], .cut 42 [2149], .cut 3 [3075, 2054], .cut 4 [3075, 2054], .cut 97 [101], .cut 69 [], .cut 34 [2144, 2054], .cut 50 [2053, 3108], .cut 77 [101], .cut 56 [2053], .cut 106 [101], .cut 41 [2053]] (by decide +kernel)

def group1090_2States : List Position := (readCodes 6 0x664564464a73673973).map (stepNumber 0xffffffffcccccccc nodeState1090)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group1090_2 : verifiedNodes 0xffffffffcccccccc target 7 group1090_2States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 106 [101], .cut 41 [2053], .cut 41 [2053], .cut 26 [3075, 2054], .cut 58 [5], .cut 171 [2052]] (by decide +kernel)

end Rowsffffffffcccccccch11

end SixInput128114
