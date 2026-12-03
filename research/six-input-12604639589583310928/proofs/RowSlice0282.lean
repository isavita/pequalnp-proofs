import RowSlice0281

namespace SixInput128114
open SynthesisBounds TableRestriction

namespace Rowsffffffffcccccccch11
def nodeState294 : Position := ([0xcccc, 0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x3333333300000000, 0x5050505040404040, 0x55ff55ff44cc44cc], 5787213826776645696, 1085102592520621068, 6148914690950186052, 3)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound294 : excluded 0xffffffffcccccccc target 7 nodeState294 :=
  joinSelected (ps := []) (codes := (readCodes 30 0x3cfa2c69c82369c8231c79261c769c498498a6e0871c77971c71cf1c79361c7d261c79261c79261c79261c7926)) (by decide) (by decide) (by decide +kernel) (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro)

def group288_2States : List Position := (readCodes 10 0xb76776775675575475774674574474).map (stepNumber 0xffffffffcccccccc nodeState288)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group288_2 : verifiedNodes 0xffffffffcccccccc target 7 group288_2States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 54 [133], .cut 27 [133], .cut 46 [133], .cut 27 [133], .cut 1 [133], .cut 1 [133, 1060], .cut 1 [133], .cut 16 [100, 1059], .cut 1 [133, 2084], .cut 56 [133]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound288 : excluded 0xffffffffcccccccc target 8 nodeState288 :=
  joinSelected (ps := (group288_0States ++ ([nodeState289] ++ (group288_1States ++ ([nodeState294] ++ (group288_2States ++ [])))))) (codes := (readCodes 108 0x3cfa6c000a6c823000823823000823a6c000a6c8649268248231c71c78239268238641c71c7a6e000a6e087000087087000087a6e000a6e4d80004980871c70870870000874d81c70c70878230878669278668668238230879270870000004dc0001c71c7797000797a7a000a7a000000000000000000a7a000a7a0000000004b30004b34b30004b3000000000000000000000000000000000000000000000)) (by decide) (by decide) (by decide +kernel) (verified_append group288_0 (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState289] from ⟨nodeBound289, True.intro⟩) (verified_append group288_1 (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState294] from ⟨nodeBound294, True.intro⟩) (verified_append group288_2 (show verifiedNodes 0xffffffffcccccccc target 7 [] from True.intro))))))

def group1_9States : List Position := (readCodes 1 0xe63).map (stepNumber 0xffffffffcccccccc nodeState1)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group1_9 : verifiedNodes 0xffffffffcccccccc target 8 group1_9States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 56 [133]] (by decide +kernel)

def nodeState295 : Position := ([0xcccc, 0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x3333333300000000, 0x5500550044004400, 0x5555555544444444], 6124988952853103616, 71777214291247308, 6148914690950186052, 3)

def group295_0States : List Position := (readCodes 3 0x860460060).map (stepNumber 0xffffffffcccccccc nodeState295)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group295_0 : verifiedNodes 0xffffffffcccccccc target 7 group295_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 4 [], .cut 4 [133], .cut 4 [3075]] (by decide +kernel)

def nodeState296 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x3333333300000000, 0x550055004400cccc, 0x5555555544444444], 6124988952853138636, 52428, 6124988952853103616, 1)

def nodeState297 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x33333333cccccccc, 0x550055004400cccc, 0x5555555544444444], 3689348817318890700, 3435973836, 3689348813882916864, 1)

def group297_0States : List Position := (readCodes 2 0x252121).map (stepNumber 0xffffffffcccccccc nodeState297)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group297_0 : verifiedNodes 0xffffffffcccccccc target 5 group297_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 42 [1061, 166, 1184], .cut 3 [1061]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound297 : excluded 0xffffffffcccccccc target 6 nodeState297 :=
  joinSelected (ps := (group297_0States ++ [])) (codes := (readCodes 69 0x1c769c1c79261c78231c7863823a2ba2b8234980870870c74970870874978230870879231c73c71c71cf4dc0007977978234dc4dca6408708f0872871c778f1c7d261d878f78fa7a82378f78fc2308749708768f78778700078f1c7b0f1c7d18907907b0fd17b8f)) (by decide) (by decide) (by decide +kernel) (verified_append group297_0 (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro))

def group296_0States : List Position := (readCodes 25 0xa62962752a52652252952552452b32832751651551451721a21921521121750650550450940).map (stepNumber 0xffffffffcccccccc nodeState296)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group296_0 : verifiedNodes 0xffffffffcccccccc target 6 group296_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 16 [100, 3107, 1025], .cut 34 [133], .cut 41 [1029], .cut 34 [2181], .cut 41 [3077], .cut 42 [133, 1152], .cut 42 [133, 1152], .cut 80 [100, 1056], .cut 3 [133, 3108, 1025], .cut 3 [133, 3108, 1025], .cut 36 [], .cut 41 [1028], .cut 36 [], .cut 41 [3076], .cut 50 [133, 3108, 1025], .cut 77 [133, 3200], .cut 3 [], .cut 15 [1027], .cut 106 [133, 3200], .cut 3 [], .cut 3 [], .cut 3 [133, 3108, 1025], .cut 3 [133, 3108, 1025], .cut 106 [133, 3200], .cut 41 [133, 1056]] (by decide +kernel)

def group296_1States : List Position := (readCodes 5 0x563753653553453).map (stepNumber 0xffffffffcccccccc nodeState296)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group296_1 : verifiedNodes 0xffffffffcccccccc target 6 group296_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 129 [3139], .cut 57 [2115], .cut 129 [67], .cut 57 [1091], .cut 27 [133, 1060, 3073]] (by decide +kernel)

def nodeState298 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x3333333300000000, 0x5050505040404040, 0x550055004400cccc], 5787213826776645696, 1085102592520621068, 6148914690950186052, 3)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound298 : excluded 0xffffffffcccccccc target 6 nodeState298 :=
  joinSelected (ps := []) (codes := (readCodes 25 0x7a01c71c769c82369ca2b69c8231c79261c70871c73c71c71cf1c778f1c7d261c7b8f1c7926)) (by decide) (by decide) (by decide +kernel) (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro)

def group296_2States : List Position := (readCodes 8 0xb65a65965865754654554454).map (stepNumber 0xffffffffcccccccc nodeState296)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group296_2 : verifiedNodes 0xffffffffcccccccc target 6 group296_2States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 1 [], .cut 16 [100, 3107, 1025], .cut 1 [], .cut 1 [133, 3108, 1025], .cut 3 [3075], .cut 41 [133, 1056], .cut 36 [128], .cut 3 [3]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound296 : excluded 0xffffffffcccccccc target 7 nodeState296 :=
  joinSelected (ps := ([nodeState297] ++ (group296_0States ++ (group296_1States ++ ([nodeState298] ++ (group296_2States ++ [])))))) (codes := (readCodes 243 0x1c71c700092669c0001c71c70009269268649268248231c71c78239268238641c71c7823000823a2b000a2ba2b000a2b8230008234d80004980871c70870870000874d81c70c74970004970870000870870000874970004970878230878669278668668238230879270874dc1c71c70003cf3c70001c71c74dc3cf1cf4dc0004dc0000000000000007974dc0007974dc8234dcc7aa2ba2bc7a8238234dca2b4dc0000870874dc28f08f4dc08708700028f287a7a1c71c778fd3678f78f1c71c7a7ad36d26a7a0001d878f00078f78f00078fa7a000a7a78f82378fa7ac33833a7a82382378fc3378f78f087087a7a497497a7a08708778f49768f78f0007870004dc78700000000078f4dc78f4f41c71c7b8f926b8fb8f1c71c74f49269264b30000a3b8f000b8fb8f000b8f4b30004b3000000b0fb8f0870872ab8668662ab087087b8f866b8fb8f4dcb874b3c7ab874b34dc4dcb8fc7ab8f4b378f78fb8fa7ab8fb8f78f78f4b3a7a4a3)) (by decide) (by decide) (by decide +kernel) (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState297] from ⟨nodeBound297, True.intro⟩) (verified_append group296_0 (verified_append group296_1 (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState298] from ⟨nodeBound298, True.intro⟩) (verified_append group296_2 (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro))))))

def group295_1States : List Position := (readCodes 1 0x560).map (stepNumber 0xffffffffcccccccc nodeState295)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group295_1 : verifiedNodes 0xffffffffcccccccc target 7 group295_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 5 [3075]] (by decide +kernel)

def nodeState299 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x3333333300000000, 0x5500550044004400, 0x550055004400cccc, 0x5555555544444444], 6124988952853138636, 52428, 6124988952853103616, 1)

def group299_0States : List Position := (readCodes 5 0x365262162152121).map (stepNumber 0xffffffffcccccccc nodeState299)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group299_0 : verifiedNodes 0xffffffffcccccccc target 6 group299_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 42 [133, 1152], .cut 106 [133, 3200], .cut 15 [3075, 1060], .cut 3 [3075], .cut 36 [128]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound299 : excluded 0xffffffffcccccccc target 7 nodeState299 :=
  joinSelected (ps := (group299_0States ++ [])) (codes := (readCodes 99 0x1c79261c79263cf0008241c78231c7823a2ba2b823823a2ba2b8234980870870c749708708749708728f28f0870878668230873c71c74dc4dc0000004dc0004dca2b8234dc08728f08728f1c778f1c7d261d878f78fa7aa7a78f78fa7a78f83382378f08749708768f78f4dc00078f1c7b8f1c79260a3b8fb8f4b34b3b8fb8f4b3b0f087866087b8fb8f4b34dcb8f78fb8f78f4a3)) (by decide) (by decide) (by decide +kernel) (verified_append group299_0 (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro))

end Rowsffffffffcccccccch11

end SixInput128114
