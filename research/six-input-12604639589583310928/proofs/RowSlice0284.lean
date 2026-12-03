import RowSlice0283

namespace SixInput128114
open SynthesisBounds TableRestriction

namespace Rowsffffffffcccccccch11
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound305 : excluded 0xffffffffcccccccc target 7 nodeState305 :=
  joinSelected (ps := (group305_0States ++ [])) (codes := (readCodes 99 0x69c00069c1c700082469c82369c82392792782382392792782349869c4d84d80000004d80874d88668234d849c7977974dc4dc7977974dc4dc7977974dc79782b8237977974dc4d8797a3a78f78f69c1d878f78fa7aa7a78f78fa7a78f83382378f78f4d886678f787787ba778f69cb8fb8f4f30a3b8fb8f4b34b3b8fb8f4b3907b8f8664d8b8fb87b87797b8f78fb8f78f4a3)) (by decide) (by decide) (by decide +kernel) (verified_append group305_0 (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro))

def group301_2States : List Position := (readCodes 10 0x961561161461b60760360a60660260).map (stepNumber 0xffffffffcccccccc nodeState301)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group301_2 : verifiedNodes 0xffffffffcccccccc target 7 group301_2States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 33 [133], .cut 33 [133], .cut 130 [3074], .cut 33 [3074], .cut 5 [3074], .cut 33 [3074], .cut 62 [133], .cut 120 [133], .cut 120 [133], .cut 59 [133]] (by decide +kernel)

def nodeState306 : Position := ([0xcccc, 0x8c8c8c8c, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x3333333300000000, 0x5555555544444444], 2358021260, 3435973836, 5787213826776645696, 2)

def group306_0States : List Position := (readCodes 11 0xb41841721a21921521710a10910510110).map (stepNumber 0xffffffffcccccccc nodeState306)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group306_0 : verifiedNodes 0xffffffffcccccccc target 6 group306_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 34 [], .cut 34 [133], .cut 34 [2112, 2054], .cut 33 [3074, 2054], .cut 34 [133, 2214], .cut 0 [3074, 2054], .cut 34 [133, 1190], .cut 34 [133, 2214], .cut 5 [3074, 2054], .cut 1 [133, 102], .cut 1 [133, 3174]] (by decide +kernel)

def nodeState307 : Position := ([0xcccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x333333338c8c8c8c, 0x5555555544444444], 3689348816240938124, 2358021260, 3689348813882916864, 1)

def group307_0States : List Position := (readCodes 2 0x740540).map (stepNumber 0xffffffffcccccccc nodeState307)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group307_0 : verifiedNodes 0xffffffffcccccccc target 5 group307_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 34 [133, 1094], .cut 0 []] (by decide +kernel)

def nodeState308 : Position := ([0xcccc, 0xff00ff00cc00cc, 0xffffff00cccccc, 0xf0f0f0f0c0c0c0c, 0x333333338c8c8c8c, 0x5555555544444444], 72057589756382412, 281470681795788, 71777214291247308, 1)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound308 : excluded 0xffffffffcccccccc target 5 nodeState308 :=
  joinSelected (ps := []) (codes := (readCodes 38 0x9189171c71c749849869c4d80870874d891791869c91869c917a5c9176ab4d8a5c4d87bb918b97b97b189174ab917b17b97ba34d8b9779778f)) (by decide) (by decide) (by decide +kernel) (show verifiedNodes 0xffffffffcccccccc target 4 [] from True.intro)

def group307_1States : List Position := (readCodes 7 0xa51951b41841b31831a21).map (stepNumber 0xffffffffcccccccc nodeState307)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group307_1 : verifiedNodes 0xffffffffcccccccc target 5 group307_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 3 [133, 3107, 2055, 1152], .cut 6 [133, 3107, 2055, 1152], .cut 6 [133, 3107, 2055, 1152], .cut 60 [3074, 2054, 1120], .cut 61 [2053, 3136], .cut 73 [133, 1094], .cut 15 [133, 3107, 2055, 1152]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound307 : excluded 0xffffffffcccccccc target 6 nodeState307 :=
  joinSelected (ps := (group307_0States ++ ([nodeState308] ++ (group307_1States ++ [])))) (codes := (readCodes 132 0x864d18d18d17bb0d17d17d181c7864bb01c74d869c498babd18498bab69c69c4d8d184d8bab8230874d8d170874d88234d8babd17d174dcd18d1879769c797797d187974dc69cf18797d177974dca2b4dc4dcd17d17797a2b7977974d87974dcbab4dc4dc4d84d8797bab797a5c926918000d18918000926926a5cd18d18000823917a5cd17917a5c823a5c000d17d17000866858a5c4d84d8a5c866a5c0004d84d8a5cba785c000797797000ba7b97a5c797797b8f000b8f1e6d17d171e6000907b8fd17907)) (by decide) (by decide) (by decide +kernel) (verified_append group307_0 (verified_append (show verifiedNodes 0xffffffffcccccccc target 5 [nodeState308] from ⟨nodeBound308, True.intro⟩) (verified_append group307_1 (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro))))

def nodeState309 : Position := ([0xcccc, 0x8c8c8c8c, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x333333338c8c8c8c, 0x5555555544444444], 3689348816240938124, 2358021260, 3689348813882916864, 1)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound309 : excluded 0xffffffffcccccccc target 6 nodeState309 :=
  joinSelected (ps := []) (codes := (readCodes 49 0x69cd17d1786349849869c4d8c17c174d8d1749c7977974dc7974dcd177977974dc4d879792669c92669c917917823d178664d88664d87a7797b9779769c926d18d184b3b8fd17907907)) (by decide) (by decide) (by decide +kernel) (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro)

def group306_1States : List Position := (readCodes 1 0x951).map (stepNumber 0xffffffffcccccccc nodeState306)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group306_1 : verifiedNodes 0xffffffffcccccccc target 6 group306_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 16 [100, 3106, 2054]] (by decide +kernel)

def nodeState310 : Position := ([0xcccc, 0x8c8c8c8c, 0xff00ff00cc00cc, 0xffffff00cccccc, 0xf0f0f0f0c0c0c0c, 0x3333333300000000, 0x5555555544444444], 72057589756382412, 281470681795788, 71777214291247308, 1)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound310 : excluded 0xffffffffcccccccc target 6 nodeState310 :=
  joinSelected (ps := []) (codes := (readCodes 42 0x82491791769c49849869c4d881781782391792669c92669c917a7a917e2b4d87ab4d87bb926b97b9769c91782b917b17b97ba34d8b977976bb4a34a36ab78f)) (by decide) (by decide) (by decide +kernel) (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro)

def group306_2States : List Position := (readCodes 7 0xa62962b52852b42842a32).map (stepNumber 0xffffffffcccccccc nodeState306)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group306_2 : verifiedNodes 0xffffffffcccccccc target 6 group306_2States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 3 [133, 3107, 2055], .cut 6 [133, 3107, 2055], .cut 6 [133, 3107, 2055], .cut 48 [133, 3107, 2055], .cut 48 [133, 3107, 2055], .cut 73 [133], .cut 15 [133, 3107, 2055]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound306 : excluded 0xffffffffcccccccc target 7 nodeState306 :=
  joinSelected (ps := (group306_0States ++ ([nodeState307] ++ ([nodeState309] ++ (group306_1States ++ ([nodeState310] ++ (group306_2States ++ []))))))) (codes := (readCodes 183 0x864926824d1769cd17d17926d1786469c69c4d869c498bab926498bab69c69c4d89264d84d8823c17866d17c178668238234d8d17d174dc92649c79769c7977979267974dc69c4dc797d17797c7aa2b82bc7ad17d17797a2b7977974d87974dcbab4dc4dc4d84d8797bab797a7a92692600069c69c000926926a7a69c69c000823917a7ad17917a7a823823000d17d17000866866a7a4d84d8a7a8668660004d84d8a7aba77a7000797797000ba7b97a7a7977974f469c69c4b39269264b369c1c74f49261c70000000000004d80874b38660874b34d84d80008668666bb4dc4dc4b37977974b34dc4dc6bb7977974b30004b3000a7aa7a0000004a34b3a7a4a3b8f000b8f0004b30a3000000000b8f4b3b8f)) (by decide) (by decide) (by decide +kernel) (verified_append group306_0 (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState307] from ⟨nodeBound307, True.intro⟩) (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState309] from ⟨nodeBound309, True.intro⟩) (verified_append group306_1 (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState310] from ⟨nodeBound310, True.intro⟩) (verified_append group306_2 (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro)))))))

def nodeState311 : Position := ([0xcccc, 0x8c8c8c8c, 0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x3333333300000000, 0x5555555544444444], 2358021260, 3435973836, 5787213826776645696, 2)

def group311_0States : List Position := (readCodes 6 0x331131310210110010).map (stepNumber 0xffffffffcccccccc nodeState311)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group311_0 : verifiedNodes 0xffffffffcccccccc target 6 group311_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 33 [133], .cut 34 [], .cut 33 [], .cut 34 [2181], .cut 34 [133, 1190], .cut 33 [133, 3238]] (by decide +kernel)

def nodeState312 : Position := ([0xcccc, 0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x333333338c8c8c8c, 0x5555555544444444], 3689348816240938124, 2358021260, 3689348813882916864, 1)

def group312_0States : List Position := (readCodes 3 0x321350150).map (stepNumber 0xffffffffcccccccc nodeState312)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group312_0 : verifiedNodes 0xffffffffcccccccc target 5 group312_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 34 [1061], .cut 0 [], .cut 2 [3074, 2054, 1120]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound312 : excluded 0xffffffffcccccccc target 6 nodeState312 :=
  joinSelected (ps := (group312_0States ++ [])) (codes := (readCodes 63 0x69c8231c71c749849869c4d80870874d892349c7977974dc7974dc4dc7977974dc4d879792669c92669c823833823c238664d88664d8ba7797ba779769c926d18d184b3823d17d174d88664d8c58797f97797c5c000a7aa5c000823000823)) (by decide) (by decide) (by decide +kernel) (verified_append group312_0 (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound311 : excluded 0xffffffffcccccccc target 7 nodeState311 :=
  joinSelected (ps := (group311_0States ++ ([nodeState312] ++ []))) (codes := (readCodes 66 0x82469c82369c49849869c4d84d88668234d849c7977974dc79782b8237977974dc4d879792669c92669c823833823c238664d88664d8ba7797ba779769c92669c92669c9261c71c70000870874d88664dc7974dc797000a7a000a7a4b3000000000000)) (by decide) (by decide) (by decide +kernel) (verified_append group311_0 (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState312] from ⟨nodeBound312, True.intro⟩) (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro)))

end Rowsffffffffcccccccch11

end SixInput128114
