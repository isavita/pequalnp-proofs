import RowSlice0423

namespace SixInput128114
open SynthesisBounds TableRestriction

namespace Rowsffffffffcccccccch11
def nodeState1094 : Position := ([0x88cc88cc, 0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x3333333300000000, 0x5000500040004000, 0x5555555544444444], 5764695485038215168, 1085102592520621068, 6124988952853103616, 3)

def group1094_0States : List Position := (readCodes 1 0x160).map (stepNumber 0xffffffffcccccccc nodeState1094)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group1094_0 : verifiedNodes 0xffffffffcccccccc target 6 group1094_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 182 [3136]] (by decide +kernel)

def nodeState1095 : Position := ([0x88cc88cc, 0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x5555555544444444, 0x7333733340004000], 8301105202128240640, 3689348813882916864, 5764695485038215168, 1)

def group1095_0States : List Position := (readCodes 1 0x160).map (stepNumber 0xffffffffcccccccc nodeState1095)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group1095_0 : verifiedNodes 0xffffffffcccccccc target 5 group1095_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 68 [1061]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound1095 : excluded 0xffffffffcccccccc target 6 nodeState1095 :=
  joinSelected (ps := (group1095_0States ++ [])) (codes := (readCodes 21 0x1c78248231c708786628f0874dc82b8234dc1d878f78f1d82abb0fb0f823000)) (by decide) (by decide) (by decide +kernel) (verified_append group1095_0 (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro))

def group1094_1States : List Position := (readCodes 1 0x265).map (stepNumber 0xffffffffcccccccc nodeState1094)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group1094_1 : verifiedNodes 0xffffffffcccccccc target 6 group1094_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 1 [3075, 2054]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound1094 : excluded 0xffffffffcccccccc target 7 nodeState1094 :=
  joinSelected (ps := (group1094_0States ++ ([nodeState1095] ++ (group1094_1States ++ [])))) (codes := (readCodes 24 0xb2e8241c78231c78230000008234980870870c728fba71d878f78f1d82abb8fb8f2ab000)) (by decide) (by decide) (by decide +kernel) (verified_append group1094_0 (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState1095] from ⟨nodeBound1095, True.intro⟩) (verified_append group1094_1 (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro))))

def group1090_3States : List Position := (readCodes 1 0x574).map (stepNumber 0xffffffffcccccccc nodeState1090)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group1090_3 : verifiedNodes 0xffffffffcccccccc target 7 group1090_3States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 27 [1027, 6]] (by decide +kernel)

def nodeState1096 : Position := ([0x88cc88cc, 0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x3333333300000000, 0x5050505040404040, 0x5500550044004400], 5787213826776645696, 1085102592520621068, 6148914690950186052, 3)

def group1096_0States : List Position := (readCodes 1 0x176).map (stepNumber 0xffffffffcccccccc nodeState1096)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group1096_0 : verifiedNodes 0xffffffffcccccccc target 6 group1096_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 8 [2053, 3108]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound1096 : excluded 0xffffffffcccccccc target 7 nodeState1096 :=
  joinSelected (ps := (group1096_0States ++ [])) (codes := (readCodes 29 0x1c7b2e0001c7823a2ba2b8238231c79261c70871c73c71c749c1c778f1c71d71c7b8f1c79261c79261c7926)) (by decide) (by decide) (by decide +kernel) (verified_append group1096_0 (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro))

def group1090_4States : List Position := (readCodes 6 0xb76776765665565465).map (stepNumber 0xffffffffcccccccc nodeState1090)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group1090_4 : verifiedNodes 0xffffffffcccccccc target 7 group1090_4States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 1 [3075, 2054], .cut 16 [3074, 2053], .cut 1 [3075, 2054], .cut 1 [3075, 2054], .cut 41 [2053], .cut 41 [2053]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound1090 : excluded 0xffffffffcccccccc target 8 nodeState1090 :=
  joinSelected (ps := (group1090_0States ++ ([nodeState1091] ++ (group1090_1States ++ (group1090_2States ++ ([nodeState1094] ++ (group1090_3States ++ ([nodeState1096] ++ (group1090_4States ++ []))))))))) (codes := (readCodes 231 0xb2e8649268248231c71c78239268238641c71c7823000823a2b000a2ba2b000a2b8230008234d80004980871c70870870000874d81c70c708700008728f00028f28f00028f0870000870878230878669278668668238230879270870000003c70001c71c74dc0004dc000000ba74dc8234dcc7aa2ba2bc7a8238234dca2b4dc0000870874dc28f28f4dc08708700028f28f1d81c71c778fd3678f78f1c71c71d8d361d71d80001d878f00078f78f00078f1d80001d878f82378fa7ac33833a7a82382378fc3378f78f0870872dc4970972dc08708778f49748778f00078f1d84dc1d81d80001d878f4dc78f0001c71c7b8f926b8fb8f1c71c70009269260000000000001c71c70009269260001c71c700092692600000000000000000000008708700028f28f00008708700028f28f0004dc4dc000c7ac7a0004dc4dc000c7ac7a0001d81d800078f78f0001d81d800078f78f0000000a3)) (by decide) (by decide) (by decide +kernel) (verified_append group1090_0 (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState1091] from ⟨nodeBound1091, True.intro⟩) (verified_append group1090_1 (verified_append group1090_2 (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState1094] from ⟨nodeBound1094, True.intro⟩) (verified_append group1090_3 (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState1096] from ⟨nodeBound1096, True.intro⟩) (verified_append group1090_4 (show verifiedNodes 0xffffffffcccccccc target 7 [] from True.intro)))))))))

def group1078_2States : List Position := (readCodes 7 0x651d51551c51451f50750).map (stepNumber 0xffffffffcccccccc nodeState1078)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group1078_2 : verifiedNodes 0xffffffffcccccccc target 8 group1078_2States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 9 [], .cut 9 [3], .cut 3 [4], .cut 4 [3075], .cut 34 [], .cut 97 [], .cut 3 [2052]] (by decide +kernel)

def nodeState1097 : Position := ([0xcccccccc, 0xaaff000088cc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x3333333300000000, 0x5500550044004400, 0x5555555544444444], 188012193417420, 281470681795788, 6124988952853103616, 2)

def group1097_0States : List Position := (readCodes 25 0x961561161b51a51951851b41a41941841b31731331a31931531131831b21721710610510410).map (stepNumber 0xffffffffcccccccc nodeState1097)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group1097_0 : verifiedNodes 0xffffffffcccccccc target 7 group1097_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 35 [3075], .cut 36 [1120], .cut 10 [3075], .cut 36 [1120], .cut 4 [3075], .cut 3 [4, 3108], .cut 1 [100, 3108], .cut 15 [3075], .cut 4 [3075], .cut 15 [3075], .cut 3 [2052, 3108], .cut 1 [3172, 3108], .cut 3 [2052, 3108], .cut 1 [3172, 3108], .cut 6 [3075], .cut 58 [], .cut 6 [3075, 2053], .cut 6 [3075], .cut 1 [36, 3108], .cut 16 [3074, 2052], .cut 19 [3075, 2053], .cut 1 [3108, 3108], .cut 41 [1028], .cut 45 [1027], .cut 41 [1028]] (by decide +kernel)

def group1097_1States : List Position := (readCodes 20 0x664564464a73673973473963563b43843b72872b62762362b71a71971871).map (stepNumber 0xffffffffcccccccc nodeState1097)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group1097_1 : verifiedNodes 0xffffffffcccccccc target 7 group1097_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 3 [3075], .cut 1 [3075, 1061], .cut 1 [2052, 3108], .cut 3 [3075], .cut 34 [2144, 2053], .cut 34 [2144, 2053], .cut 34 [2144, 2053], .cut 33 [3075], .cut 34 [2144, 2053], .cut 50 [3075, 2053], .cut 77 [100], .cut 3 [2052, 1060], .cut 106 [100], .cut 41 [2052], .cut 106 [100], .cut 41 [2052], .cut 41 [2052], .cut 26 [3075, 2053], .cut 58 [4], .cut 171 [2051]] (by decide +kernel)

def nodeState1098 : Position := ([0xcccccccc, 0xaaff000088cc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x3333333300000000, 0x5000500040004000, 0x5555555544444444], 5764695485038215168, 1085102592520621068, 6124988952853103616, 3)

def group1098_0States : List Position := (readCodes 3 0x362062161).map (stepNumber 0xffffffffcccccccc nodeState1098)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group1098_0 : verifiedNodes 0xffffffffcccccccc target 6 group1098_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 79 [1028], .cut 4 [], .cut 34 [2144, 2053]] (by decide +kernel)

def nodeState1099 : Position := ([0xcccccccc, 0xaaff000088cc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x5555555544444444, 0x7333733340004000], 8301105202128240640, 3689348813882916864, 5764695485038215168, 1)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound1099 : excluded 0xffffffffcccccccc target 6 nodeState1099 :=
  joinSelected (ps := []) (codes := (readCodes 24 0x1c77a08231c708786628f0874dca2b79779782378f78fe2b823a2b823a2b0a3b0f907907)) (by decide) (by decide) (by decide +kernel) (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro)

def group1098_1States : List Position := (readCodes 1 0x265).map (stepNumber 0xffffffffcccccccc nodeState1098)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group1098_1 : verifiedNodes 0xffffffffcccccccc target 6 group1098_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 1 [3075, 2053]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound1098 : excluded 0xffffffffcccccccc target 7 nodeState1098 :=
  joinSelected (ps := (group1098_0States ++ ([nodeState1099] ++ (group1098_1States ++ [])))) (codes := (readCodes 24 0x7a08241c78231c78230000008234980870870c728f79700078f78f0000000a3b8fb8f0a3)) (by decide) (by decide) (by decide +kernel) (verified_append group1098_0 (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState1099] from ⟨nodeBound1099, True.intro⟩) (verified_append group1098_1 (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro))))

end Rowsffffffffcccccccch11

end SixInput128114
