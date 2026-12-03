import RowSlice0282

namespace SixInput128114
open SynthesisBounds TableRestriction

namespace Rowsffffffffcccccccch11
def group295_2States : List Position := (readCodes 25 0x574764664564464963563762a62662262962562162462761661561461b60760360a60660260).map (stepNumber 0xffffffffcccccccc nodeState295)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group295_2 : verifiedNodes 0xffffffffcccccccc target 7 group295_2States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 36 [128], .cut 4 [133], .cut 35 [3075], .cut 4 [3075], .cut 5 [3075], .cut 4 [3075], .cut 69 [133], .cut 9 [133], .cut 112 [133], .cut 9 [133], .cut 3 [133, 37], .cut 34 [133], .cut 34 [133], .cut 97 [133], .cut 3 [133, 2085], .cut 3 [133, 2085], .cut 113 [3075], .cut 34 [133], .cut 1 [133, 1060], .cut 106 [133], .cut 26 [133], .cut 58 [133], .cut 26 [133], .cut 55 [133], .cut 27 [133, 1060]] (by decide +kernel)

def nodeState300 : Position := ([0xcccc, 0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x3333333300000000, 0x5050505040404040, 0x5500550044004400], 5787213826776645696, 1085102592520621068, 6148914690950186052, 3)

def group300_0States : List Position := (readCodes 1 0x176).map (stepNumber 0xffffffffcccccccc nodeState300)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group300_0 : verifiedNodes 0xffffffffcccccccc target 6 group300_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 8 [133, 3108]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound300 : excluded 0xffffffffcccccccc target 7 nodeState300 :=
  joinSelected (ps := (group300_0States ++ [])) (codes := (readCodes 29 0x1c73cf0001c782369ca2b69c8231c79261c70871c73c71c749c1c79361c7d261c79261c79261c79261c7926)) (by decide) (by decide) (by decide +kernel) (verified_append group300_0 (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro))

def group295_3States : List Position := (readCodes 6 0xb76776765665565465).map (stepNumber 0xffffffffcccccccc nodeState295)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group295_3 : verifiedNodes 0xffffffffcccccccc target 7 group295_3States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 1 [133], .cut 16 [100, 3107], .cut 1 [133], .cut 1 [133, 3108], .cut 41 [133], .cut 1 [133, 36]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound295 : excluded 0xffffffffcccccccc target 8 nodeState295 :=
  joinSelected (ps := (group295_0States ++ ([nodeState296] ++ (group295_1States ++ ([nodeState299] ++ (group295_2States ++ ([nodeState300] ++ (group295_3States ++ [])))))))) (codes := (readCodes 102 0x3cf8649268248231c71c78239268238641c71c7823000823a2b000a2ba2b000a2b8230008234d80004980871c70870870000874d81c70c708700008728f00028f28f00028f087000087087823087866927866866823823087927087000000797a7a000a7a000000000000000000a7a000a7a4b30004b36bb0006bb6bb0006bb4b30004b3000000000000000000000000000000000000)) (by decide) (by decide) (by decide +kernel) (verified_append group295_0 (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState296] from ⟨nodeBound296, True.intro⟩) (verified_append group295_1 (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState299] from ⟨nodeBound299, True.intro⟩) (verified_append group295_2 (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState300] from ⟨nodeBound300, True.intro⟩) (verified_append group295_3 (show verifiedNodes 0xffffffffcccccccc target 7 [] from True.intro))))))))

def group1_10States : List Position := (readCodes 7 0xe64d64c64f54e54d54c54).map (stepNumber 0xffffffffcccccccc nodeState1)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group1_10 : verifiedNodes 0xffffffffcccccccc target 8 group1_10States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 24 [133], .cut 24 [133], .cut 25 [133], .cut 24 [133], .cut 26 [133], .cut 27 [133], .cut 47 []] (by decide +kernel)

def nodeState301 : Position := ([0xcccc, 0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x3333333300000000, 0x5050505040404040, 0x5555555544444444], 5787213826776645696, 1085102592520621068, 6148914690950186052, 3)

def group301_0States : List Position := (readCodes 3 0x860460060).map (stepNumber 0xffffffffcccccccc nodeState301)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group301_0 : verifiedNodes 0xffffffffcccccccc target 7 group301_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 33 [], .cut 33 [133], .cut 33 [3074]] (by decide +kernel)

def nodeState302 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x3333333300000000, 0x505050504040cccc, 0x5555555544444444], 5787213826776681676, 52428, 5787213826776645696, 1)

def nodeState303 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x33333333cccccccc, 0x505050504040cccc, 0x5555555544444444], 3689348817318890700, 3435973836, 3689348813882916864, 1)

def group303_0States : List Position := (readCodes 1 0x50).map (stepNumber 0xffffffffcccccccc nodeState303)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group303_0 : verifiedNodes 0xffffffffcccccccc target 5 group303_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 34 [133, 1094]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound303 : excluded 0xffffffffcccccccc target 6 nodeState303 :=
  joinSelected (ps := (group303_0States ++ [])) (codes := (readCodes 69 0x1c769c1c769c1c78231c78638239279278234980870870c74d80870874978230870879271c73c71c71cf4dc7977974dc823797797a2308708f0872871c778f1c71d71d878f78fa7a82378f78fc2308709708778f787787ba778f1c79071c7e1c1e6907907000b8f)) (by decide) (by decide) (by decide +kernel) (verified_append group303_0 (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro))

def group302_0States : List Position := (readCodes 5 0x750650550450940).map (stepNumber 0xffffffffcccccccc nodeState302)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group302_0 : verifiedNodes 0xffffffffcccccccc target 6 group302_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 16 [100, 3106, 1025], .cut 34 [133], .cut 36 [3141], .cut 34 [2181], .cut 36 [1093]] (by decide +kernel)

def nodeState304 : Position := ([0xcccccccc, 0xff00ff00cc00cc, 0xffffff00cccccc, 0xf0f0f0f0c0c0c0c, 0x3333333300000000, 0x505050504040cccc, 0x5555555544444444], 72057589756382412, 281470681795788, 71777214291247308, 1)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound304 : excluded 0xffffffffcccccccc target 6 nodeState304 :=
  joinSelected (ps := []) (codes := (readCodes 61 0x1c769c1c71d88241c78231c78231d89271d84980870870c70d80870874870878668230871c778f1c769c1d878f78fa7a78fa7a82378f087a7a08778f1c73c71c71cf1d8ba71d83d882382b823a2308708f08728778778fb8f78f6ab)) (by decide) (by decide) (by decide +kernel) (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro)

def group302_1States : List Position := (readCodes 21 0xb65a65965865754654554454753653553453752652552452751651551451a21).map (stepNumber 0xffffffffcccccccc nodeState302)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group302_1 : verifiedNodes 0xffffffffcccccccc target 6 group302_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 3 [133, 3107, 1025], .cut 2 [], .cut 26 [1028], .cut 2 [], .cut 26 [3076], .cut 8 [], .cut 128 [3139], .cut 8 [], .cut 128 [1091], .cut 6 [], .cut 27 [], .cut 6 [], .cut 6 [133, 3107, 1025], .cut 64 [], .cut 16 [100, 3106, 1025], .cut 64 [], .cut 64 [133, 3107, 1025], .cut 6 [3074], .cut 36 [2176], .cut 36 [128], .cut 6 [2]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound302 : excluded 0xffffffffcccccccc target 7 nodeState302 :=
  joinSelected (ps := ([nodeState303] ++ (group302_0States ++ ([nodeState304] ++ (group302_1States ++ []))))) (codes := (readCodes 243 0x1c71c700069c69c0001c71c700069c69c864e3a8248231c71c7823e3a8238641c71c78230008239270009279270009278230008234d869c4980871c708708769c0874d81c70c74d80004d80870000870870000874d80004970878230878669278668668238230879270874dc1c71c77973cf3c77971c71c74dc3cf1cf4dc0004dc7970007977970007974dc0004dc797823797c7aa2b82bc7a823823797a2b7977970870874dc28f08f4dc08708779728f287a7a1c71c778f69c78f78f1c71c7a7a69c1d7a7a0001d878f00078f78f00078fa7a000a7a78f82378fa7ac33833a7a82382378fc3378f78f087087a7a4d8097a7a08708778f4d878f78fba7787000797787000ba7ba778f79778f4f41c71c7b8fe3ab8fb8f1c71c74f4e3a1e74b30000a3b8f000b8fb8f000b8f4b30004b3000000907b8f0870874b38668664b3087087b8f866b8fb8f797b874b3ba7b874b3797797b8fba7b8f4b378f78fb8fa7ab8fb8f78f78f4b3a7a4a3)) (by decide) (by decide) (by decide +kernel) (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState303] from ⟨nodeBound303, True.intro⟩) (verified_append group302_0 (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState304] from ⟨nodeBound304, True.intro⟩) (verified_append group302_1 (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro)))))

def group301_1States : List Position := (readCodes 1 0x560).map (stepNumber 0xffffffffcccccccc nodeState301)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group301_1 : verifiedNodes 0xffffffffcccccccc target 7 group301_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 5 [3074]] (by decide +kernel)

def nodeState305 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x3333333300000000, 0x5050505040404040, 0x505050504040cccc, 0x5555555544444444], 5787213826776681676, 52428, 5787213826776645696, 1)

def group305_0States : List Position := (readCodes 5 0x376176365263163).map (stepNumber 0xffffffffcccccccc nodeState305)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group305_0 : verifiedNodes 0xffffffffcccccccc target 6 group305_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 27 [], .cut 6 [3074], .cut 33 [133], .cut 36 [1088, 2209], .cut 6 [2, 3107]] (by decide +kernel)

end Rowsffffffffcccccccch11

end SixInput128114
