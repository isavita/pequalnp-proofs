import RowSlice0430

namespace SixInput128114
open SynthesisBounds TableRestriction

namespace Rowsffffffffcccccccch11
def group1131_2States : List Position := (readCodes 16 0xf40b40e40a40d40940c40840f30b30e30a30d30930c30830).map (stepNumber 0xffffffffcccccccc nodeState1131)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group1131_2 : verifiedNodes 0xffffffffcccccccc target 7 group1131_2States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 8 [], .cut 8 [3074, 2054], .cut 69 [], .cut 142 [], .cut 69 [], .cut 136 [], .cut 8 [], .cut 11 [3074, 2054], .cut 1 [69], .cut 12 [2053], .cut 36 [1088], .cut 27 [69], .cut 36 [2112], .cut 12 [2053], .cut 1 [3141], .cut 12 [2053]] (by decide +kernel)

def nodeState1136 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x333333338c8c8c8c, 0x5555555544444444], 3689348816240938124, 2358021260, 3689348813882916864, 1)

def nodeState1137 : Position := ([0xcccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x333333338c8c8c8c, 0x5555555544444444], 52428, 3435973836, 281470681795788, 0)

def group1137_0States : List Position := (readCodes 4 0x720520b10710).map (stepNumber 0xffffffffcccccccc nodeState1137)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group1137_0 : verifiedNodes 0xffffffffcccccccc target 5 group1137_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 2 [3074, 2054, 1120], .cut 1 [3205, 3107, 2055, 1152], .cut 5 [3074, 2054, 1120], .cut 3 [133, 3107, 2055, 1152]] (by decide +kernel)

def nodeState1138 : Position := ([0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0ccccc, 0x333333338c8c8c8c, 0x5555555544444444], 1085102592520670412, 52428, 1085102592520621068, 1)

def nodeState1139 : Position := ([0xff00ff00cc00cc, 0xffffff00cccccc, 0xf0f0f0f0c0ccccc, 0x333333338c8c8c8c, 0x5555555544444444], 72057589756382412, 281470681795788, 71777214291247308, 1)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound1139 : excluded 0xffffffffcccccccc target 4 nodeState1139 :=
  joinSelected (ps := []) (codes := (readCodes 37 0x9180870870c7098b8fb8f0d808709708790791829c9182dc0872dc08768f78f78fb8f7bb918b97b97b1808708f087287b87b870d8b8f797)) (by decide) (by decide) (by decide +kernel) (show verifiedNodes 0xffffffffcccccccc target 3 [] from True.intro)

def group1138_0States : List Position := (readCodes 7 0xa40940b30830b20820a10).map (stepNumber 0xffffffffcccccccc nodeState1138)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group1138_0 : verifiedNodes 0xffffffffcccccccc target 4 group1138_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 3 [133, 1120, 3140, 2056, 1184], .cut 6 [133, 1120, 3140, 2056, 1184], .cut 6 [133, 1120, 3140, 2056, 1184], .cut 60 [3074, 2054, 1120], .cut 61 [1093, 2086, 3168], .cut 30 [3141, 2086, 1120], .cut 15 [133, 1120, 3140, 2056, 1184]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound1138 : excluded 0xffffffffcccccccc target 5 nodeState1138 :=
  joinSelected (ps := ([nodeState1139] ++ (group1138_0States ++ []))) (codes := (readCodes 120 0xe4d18d18087bb0087087d180870e4bb00c74d869c498b8fd18b8fb8f69cb8f4d8d184d8b8f0870874d8d174974d8087087b8fd179074dcd18d1879769c797797d187974dc69cf187970870874dc28f08f4dc08708779728f2877974d8b874dcb8fb874dc4d84d8797b8fb8f2dc926918000d189180009269262dcd18d180000870872dcd179172dc087087000d17487000b8f78f2dc4d878f2dcb8fb8f0004d84d82dcba70dc000797797000ba7b972dc797797)) (by decide) (by decide) (by decide +kernel) (verified_append (show verifiedNodes 0xffffffffcccccccc target 4 [nodeState1139] from ⟨nodeBound1139, True.intro⟩) (verified_append group1138_0 (show verifiedNodes 0xffffffffcccccccc target 4 [] from True.intro)))

def group1137_1States : List Position := (readCodes 1 0x530).map (stepNumber 0xffffffffcccccccc nodeState1137)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group1137_1 : verifiedNodes 0xffffffffcccccccc target 5 group1137_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 5 [3074, 2054, 1120]] (by decide +kernel)

def nodeState1140 : Position := ([0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0xf0f0f0f0c0ccccc, 0x333333338c8c8c8c, 0x5555555544444444], 1085102592520670412, 52428, 1085102592520621068, 1)

def group1140_0States : List Position := (readCodes 2 0x30320).map (stepNumber 0xffffffffcccccccc nodeState1140)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group1140_0 : verifiedNodes 0xffffffffcccccccc target 4 group1140_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 6 [133, 1120, 3140, 2056, 1184], .cut 6 [133, 3107, 2055, 1152]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound1140 : excluded 0xffffffffcccccccc target 5 nodeState1140 :=
  joinSelected (ps := (group1140_0States ++ [])) (codes := (readCodes 57 0xd18d171c71c769cb8fb8fd18b8fd1790790769cd1869cd180870870a3d174d8d18797797f187974dcd17797b87b874dcb8f7974dc4dc797918918926d189179172dcd1778f78fb8f0000002dc2dc3dc0dc797b97797)) (by decide) (by decide) (by decide +kernel) (verified_append group1140_0 (show verifiedNodes 0xffffffffcccccccc target 4 [] from True.intro))

def group1137_2States : List Position := (readCodes 6 0x750550740540730a30).map (stepNumber 0xffffffffcccccccc nodeState1137)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group1137_2 : verifiedNodes 0xffffffffcccccccc target 5 group1137_2States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 6 [133, 3107, 2055, 1152], .cut 6 [133, 3107, 2055, 1152], .cut 34 [133, 1094], .cut 0 [], .cut 37 [69, 1088], .cut 62 [133, 1094]] (by decide +kernel)

def nodeState1141 : Position := ([0xcccc, 0xff00ff00cc00cc, 0xffffff00cccccc, 0xf0f0f0f0c0c0c0c, 0x333333338c8c8c8c, 0x5555555544444444], 72057589756382412, 281470681795788, 71777214291247308, 1)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound1141 : excluded 0xffffffffcccccccc target 5 nodeState1141 :=
  joinSelected (ps := []) (codes := (readCodes 38 0x9189171c71c749849869c4d80870874d891791869c91869c917a5c9176ab4d8a5c4d87bb918b97b97b189174ab917b17b97ba34d8b9779778f)) (by decide) (by decide) (by decide +kernel) (show verifiedNodes 0xffffffffcccccccc target 4 [] from True.intro)

def group1137_3States : List Position := (readCodes 7 0xa51951b41841b31831a21).map (stepNumber 0xffffffffcccccccc nodeState1137)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group1137_3 : verifiedNodes 0xffffffffcccccccc target 5 group1137_3States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 3 [133, 3107, 2055, 1152], .cut 6 [133, 3107, 2055, 1152], .cut 6 [133, 3107, 2055, 1152], .cut 60 [3074, 2054, 1120], .cut 61 [2053, 3136], .cut 73 [133, 1094], .cut 15 [133, 3107, 2055, 1152]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound1137 : excluded 0xffffffffcccccccc target 6 nodeState1137 :=
  joinSelected (ps := (group1137_0States ++ ([nodeState1138] ++ (group1137_1States ++ ([nodeState1140] ++ (group1137_2States ++ ([nodeState1141] ++ (group1137_3States ++ [])))))))) (codes := (readCodes 171 0x864d18d18d17bb0d17d17d181c7864bb01c74d869c498babd18498bab69c69c4d8d184d8bab8230874d8d170874d88234d8babd17d174dcd18d1879769c797797d187974dc69cf18797d177974dca2b4dc4dcd17d17797a2b7977974d87974dcbab4dc4dc4d84d8797bab797a5c926918000d18918000926926a5cd18d18000823917a5cd17917a5c823a5c000d17d17000866858a5c4d84d8a5c866a5c0004d84d8a5cba785c000797797000ba7b97a5c7977971e60001e6b8fd18b8fb8f000b8f1e6d18d18b8f000b8f1e6d17d171e6000907b8fd17907b8f000b8f0004d84d8000000000b8f4d8b8fb8f000b871e6797b871e60001e6b8f797b8f00000078f)) (by decide) (by decide) (by decide +kernel) (verified_append group1137_0 (verified_append (show verifiedNodes 0xffffffffcccccccc target 5 [nodeState1138] from ⟨nodeBound1138, True.intro⟩) (verified_append group1137_1 (verified_append (show verifiedNodes 0xffffffffcccccccc target 5 [nodeState1140] from ⟨nodeBound1140, True.intro⟩) (verified_append group1137_2 (verified_append (show verifiedNodes 0xffffffffcccccccc target 5 [nodeState1141] from ⟨nodeBound1141, True.intro⟩) (verified_append group1137_3 (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro))))))))

def nodeState1142 : Position := ([0xcccc, 0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x333333338c8c8c8c, 0x5555555544444444], 52428, 3435973836, 281470681795788, 0)

def group1142_0States : List Position := (readCodes 2 0x330130).map (stepNumber 0xffffffffcccccccc nodeState1142)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group1142_0 : verifiedNodes 0xffffffffcccccccc target 5 group1142_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 4 [3074, 2054, 1120], .cut 3 [3074, 2054, 1120]] (by decide +kernel)

def nodeState1143 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0ccccc, 0x333333338c8c8c8c, 0x5555555544444444], 1085102592520670412, 52428, 1085102592520621068, 1)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound1143 : excluded 0xffffffffcccccccc target 5 nodeState1143 :=
  joinSelected (ps := []) (codes := (readCodes 60 0x69c0870870c749849869c4d808749708792349c7977974dc08708f0872877974dc4d879729c29c9262dc0872dc08748778f78f2dc4d80dc797ba779769c926d18d180870a3087807b8fb8f4d8c58797f97797c5c2dc2fa2dca5c)) (by decide) (by decide) (by decide +kernel) (show verifiedNodes 0xffffffffcccccccc target 4 [] from True.intro)

def group1142_1States : List Position := (readCodes 6 0x321360160350150340).map (stepNumber 0xffffffffcccccccc nodeState1142)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group1142_1 : verifiedNodes 0xffffffffcccccccc target 5 group1142_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 6 [3074, 2054, 1120], .cut 34 [1061], .cut 0 [], .cut 15 [3074, 2054, 1120], .cut 33 [3074, 2054, 1120], .cut 2 [3074, 2054, 1120]] (by decide +kernel)

end Rowsffffffffcccccccch11

end SixInput128114
