import RowSlice0240

namespace SixInput128114
open SynthesisBounds TableRestriction

namespace Rowsffffffffcccccccch11
def nodeState29 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0ccccc, 0x33333333cccccccc, 0x5050505040404040, 0x5555555544444444], 5787213826776645696, 1085102592520621068, 6148914690950186052, 3)

def group29_0States : List Position := (readCodes 2 0x253050).map (stepNumber 0xffffffffcccccccc nodeState29)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group29_0 : verifiedNodes 0xffffffffcccccccc target 5 group29_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 17 [2178, 1094], .cut 27 [1061]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound29 : excluded 0xffffffffcccccccc target 6 nodeState29 :=
  joinSelected (ps := (group29_0States ++ [])) (codes := (readCodes 33 0xc769c82369c86308792708782349849869c4d80870000874978234d84d892708728708708f0874870872dc087807087000)) (by decide) (by decide) (by decide +kernel) (verified_append group29_0 (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro))

def group25_4States : List Position := (readCodes 8 0xb64a64964864b54a54954854).map (stepNumber 0xffffffffcccccccc nodeState25)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group25_4 : verifiedNodes 0xffffffffcccccccc target 6 group25_4States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 31 [1061], .cut 24 [1061, 1126], .cut 25 [3141, 1094], .cut 32 [2116, 1094], .cut 33 [2, 1094], .cut 27 [1061], .cut 27 [1061], .cut 33 [1061, 3107]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound25 : excluded 0xffffffffcccccccc target 7 nodeState25 :=
  joinSelected (ps := (group25_0States ++ ([nodeState26] ++ (group25_1States ++ ([nodeState27] ++ (group25_2States ++ ([nodeState28] ++ (group25_3States ++ ([nodeState29] ++ (group25_4States ++ [])))))))))) (codes := (readCodes 186 0x8641c71c7823bb08238231c71c7864bb08630001c71c70007a07a00001c71c70007a07a000082382300092792700082382300092792700069c69c0871c708708769c0870001c70c70008238230879270870878230870009279270000004974dc1c71c77973cf3c77971c71c74dc3cf1cfba7823823797a2b797797823797ba7a2ba237970007974dc0004dc4dc0004dc7970007977970870874dc28f08f4dc08708779728f2872dc1c71c700069c29c0001c71c72dc69c2dc0008238232dcc332dc2dc8232dc000c33c2300000078f2dc00078f2dc0002dc0000000000000870872dc0002dc2dc0870870000004872dcba70dc000797797000ba7ba72dc7977970001c71c7d17926d17d171c71c7000926d180000000a3)) (by decide) (by decide) (by decide +kernel) (verified_append group25_0 (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState26] from ⟨nodeBound26, True.intro⟩) (verified_append group25_1 (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState27] from ⟨nodeBound27, True.intro⟩) (verified_append group25_2 (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState28] from ⟨nodeBound28, True.intro⟩) (verified_append group25_3 (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState29] from ⟨nodeBound29, True.intro⟩) (verified_append group25_4 (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro))))))))))

def group2_2States : List Position := (readCodes 2 0xd50950).map (stepNumber 0xffffffffcccccccc nodeState2)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group2_2 : verifiedNodes 0xffffffffcccccccc target 7 group2_2States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 16 [100, 1088], .cut 16 [100, 1088]] (by decide +kernel)

def nodeState30 : Position := ([0x44444444, 0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0xf0f0f0f0c0ccccc, 0x3333333300000000, 0x5555555544444444], 1145324612, 3435973836, 6148914690950186052, 0)

def group30_0States : List Position := (readCodes 8 0x350250150050240040320120).map (stepNumber 0xffffffffcccccccc nodeState30)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group30_0 : verifiedNodes 0xffffffffcccccccc target 6 group30_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 34 [133, 1120], .cut 2 [2052, 1125], .cut 26 [133, 1120], .cut 17 [2178], .cut 34 [5], .cut 27 [1093], .cut 34 [], .cut 35 [3141]] (by decide +kernel)

def nodeState31 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0xf0f0f0f0c0ccccc, 0x3333333344444444, 0x5555555544444444], 3689348815028241476, 1145324612, 3689348813882916864, 1)

def group31_0States : List Position := (readCodes 1 0x41).map (stepNumber 0xffffffffcccccccc nodeState31)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group31_0 : verifiedNodes 0xffffffffcccccccc target 5 group31_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 6 [133, 38, 1120]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound31 : excluded 0xffffffffcccccccc target 6 nodeState31 :=
  joinSelected (ps := (group31_0States ++ [])) (codes := (readCodes 81 0x1c71c7823863e3a926e3a926823927823927e3a0870879268230870879274974dc7977974dc4dc7977974dc7974dc4dc79708708f0872872dc9369262dc2dc8338232dc78f78f2dc0000872dc0874870dc797ba77970e4d17d17fa00a3d17d178239079070e4d170870e4087807797d177972e4d170e4917917)) (by decide) (by decide) (by decide +kernel) (verified_append group31_0 (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro))

def group30_1States : List Position := (readCodes 1 0x52).map (stepNumber 0xffffffffcccccccc nodeState30)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group30_1 : verifiedNodes 0xffffffffcccccccc target 6 group30_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 6 [5, 166]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound30 : excluded 0xffffffffcccccccc target 7 nodeState30 :=
  joinSelected (ps := (group30_0States ++ ([nodeState31] ++ (group30_1States ++ [])))) (codes := (readCodes 79 0x824823823863e3a926e3a926823927823927e3a0870879260879278230874974dc7977974dc79782b8237977974dc4dc79708708f0872872dc9369262dc2dc8338232dc78f78f2dc0000872dc0874870dc797ba77970e4926fa01c70000000000000000870000870007974dc7974dc0002dc0002dc0a3)) (by decide) (by decide) (by decide +kernel) (verified_append group30_0 (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState31] from ⟨nodeBound31, True.intro⟩) (verified_append group30_1 (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro))))

def group2_3States : List Position := (readCodes 4 0xc21f60e60d60).map (stepNumber 0xffffffffcccccccc nodeState2)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group2_3 : verifiedNodes 0xffffffffcccccccc target 7 group2_3States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 36 [133, 1120], .cut 37 [1093], .cut 28 [2178], .cut 3 [133, 1120]] (by decide +kernel)

def nodeState32 : Position := ([0xcccccccc, 0xff00ff00cc00cc, 0xffffff00cccccc, 0xf0f0f0f0c0c0c0c, 0xf0f0f0f0c0ccccc, 0x3333333300000000, 0x5555555544444444], 72057589756382412, 281470681795788, 71777214291247308, 1)

def group32_0States : List Position := (readCodes 2 0xb21721).map (stepNumber 0xffffffffcccccccc nodeState32)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group32_0 : verifiedNodes 0xffffffffcccccccc target 6 group32_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 1 [2148, 166, 1152], .cut 3 [1124, 166, 1152]] (by decide +kernel)

def nodeState33 : Position := ([0xcccccccc, 0xffffff00cccccc, 0xf0f0f0f0c0c0c0c, 0xf0f0f0f0c0ccccc, 0xfff0fff0ccc0ccc, 0x3333333300000000, 0x5555555544444444], 1152657617735912652, 71777214291247308, 1085102592520621068, 1)

def group33_0States : List Position := (readCodes 3 0x343041031).map (stepNumber 0xffffffffcccccccc nodeState33)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group33_0 : verifiedNodes 0xffffffffcccccccc target 5 group33_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 38 [133, 1120], .cut 6 [133, 1120], .cut 3 [2115, 1157]] (by decide +kernel)

def nodeState34 : Position := ([0xcccccccc, 0xffffff00cccccc, 0xccc0ccc0ccc0ccc, 0xf0f0f0f0c0c0c0c, 0xf0f0f0f0c0ccccc, 0x5555555544444444], 922126094231669964, 1152657617735912652, 3689348813882916864, 2)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound34 : excluded 0xffffffffcccccccc target 5 nodeState34 :=
  joinSelected (ps := []) (codes := (readCodes 20 0x1c73c71c71cf1d88231d83d808708f0879277977970dc87a9179170a3823)) (by decide) (by decide) (by decide +kernel) (show verifiedNodes 0xffffffffcccccccc target 4 [] from True.intro)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound33 : excluded 0xffffffffcccccccc target 6 nodeState33 :=
  joinSelected (ps := (group33_0States ++ ([nodeState34] ++ []))) (codes := (readCodes 58 0x8241c78231c71c73c71c71cf823000823b271c77a01c71d71d89278231d80001d81d83d869c0870870c708792782308708f0971c709c1c70dc0dc87a8230dc7977970dc00078f78f1d80000870dc087687b97b970a3ba7)) (by decide) (by decide) (by decide +kernel) (verified_append group33_0 (verified_append (show verifiedNodes 0xffffffffcccccccc target 5 [nodeState34] from ⟨nodeBound34, True.intro⟩) (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro)))

def group32_1States : List Position := (readCodes 2 0x441a31).map (stepNumber 0xffffffffcccccccc nodeState32)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group32_1 : verifiedNodes 0xffffffffcccccccc target 6 group32_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 8 [1124, 166, 1152], .cut 3 [67, 1157]] (by decide +kernel)

def nodeState35 : Position := ([0xcccccccc, 0xffffff00cccccc, 0xf0f0f0f0c0c0c0c, 0xf0f0f0f0c0ccccc, 0xfff0fff0ccccccc, 0x3333333300000000, 0x5555555544444444], 1152657617735961804, 71777214291247308, 1085102592520670412, 1)

def group35_0States : List Position := (readCodes 4 0x343342041031).map (stepNumber 0xffffffffcccccccc nodeState35)

end Rowsffffffffcccccccch11

end SixInput128114
