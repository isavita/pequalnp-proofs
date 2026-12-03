import RowSlice0276

namespace SixInput128114
open SynthesisBounds TableRestriction

namespace Rowsffffffffcccccccch11
def group261_2States : List Position := (readCodes 6 0xd63963c63f53b53e53).map (stepNumber 0xffffffffcccccccc nodeState261)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group261_2 : verifiedNodes 0xffffffffcccccccc target 7 group261_2States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 16 [100, 1124], .cut 1 [133], .cut 1 [133, 1157], .cut 43 [3236], .cut 45 [133], .cut 45 [133]] (by decide +kernel)

def nodeState265 : Position := ([0xcccc, 0xcccccccc, 0xaaaaaa00888888, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x3333333300000000, 0x5555555544444444], 48038393170921608, 72057589756382412, 6148914690950186052, 2)

def group265_0States : List Position := (readCodes 15 0x962562b52852b42842732a32932532132721521720520).map (stepNumber 0xffffffffcccccccc nodeState265)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group265_0 : verifiedNodes 0xffffffffcccccccc target 6 group265_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 124 [133], .cut 36 [133, 129], .cut 36 [133], .cut 36 [133], .cut 15 [133], .cut 15 [133, 2084], .cut 15 [133], .cut 3 [133, 2085], .cut 41 [133, 1157, 2112], .cut 46 [133], .cut 46 [133], .cut 1 [133, 2082], .cut 1 [133, 34], .cut 45 [133], .cut 56 [133, 1061]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound265 : excluded 0xffffffffcccccccc target 7 nodeState265 :=
  joinSelected (ps := (group265_0States ++ [])) (codes := (readCodes 99 0x864a3a86482369c69c823a3a82386469c69c4d869c4d80877a008708769c0874d87a04d80878230878669278668668238230879270870000001c7000864864a7a823823a7a8648640008238230004d84d8a7a087087a7a4d84d8000087087a7a0004dc000797797000000000a7a7977974a30004a34e4a7a4e44e40004e44a3a7a4a378f00078f1d8a7a1d81d80001d878fa7a78f)) (by decide) (by decide) (by decide +kernel) (verified_append group265_0 (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro))

def group261_3States : List Position := (readCodes 9 0xe64d64c64f54e54d54c54f63e63).map (stepNumber 0xffffffffcccccccc nodeState261)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group261_3 : verifiedNodes 0xffffffffcccccccc target 7 group261_3States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 43 [3236], .cut 34 [133, 1157], .cut 24 [133, 1157], .cut 24 [133, 1157], .cut 25 [133, 1157], .cut 24 [133, 1157], .cut 26 [133, 1157], .cut 27 [133, 1157], .cut 89 [133]] (by decide +kernel)

def nodeState266 : Position := ([0xcccc, 0xcccccccc, 0xff00ff00cc00cc, 0xffffff00cccccc, 0xf0f0f0f0c0c0c0c, 0x3333333300000000, 0x5050505040404040, 0x5555555544444444], 5787213826776645696, 1085102592520621068, 6148914690950186052, 3)

def nodeState267 : Position := ([0xcccccccc, 0xff00ff00cc00cc, 0xffffff00cccccc, 0xf0f0f0f0c0c0c0c, 0x3333333300000000, 0x505050504040cccc, 0x5555555544444444], 5787213826776681676, 52428, 5787213826776645696, 1)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound267 : excluded 0xffffffffcccccccc target 6 nodeState267 :=
  joinSelected (ps := []) (codes := (readCodes 78 0x1c769c1c71d88241c78231c78231d89271d84980870870c70d80870874870878668230871c778f1c769c1d878f78fa7a78fa7a82378f087a7a08778f1c73c71c71cf1d8ba71d83d882382b823a2308708f0872877871c7b8f1c74e31d8b8fb8f4a39070874a3087b8f78fb8f78f6abb87b874a3b8f)) (by decide) (by decide) (by decide +kernel) (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro)

def group266_0States : List Position := (readCodes 2 0x161260).map (stepNumber 0xffffffffcccccccc nodeState266)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group266_0 : verifiedNodes 0xffffffffcccccccc target 6 group266_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 33 [133, 1157], .cut 120 [133, 1157]] (by decide +kernel)

def nodeState268 : Position := ([0xcccc, 0x8c8c8c8c, 0xff00ff00cc00cc, 0xffffff00cccccc, 0xf0f0f0f0c0c0c0c, 0x3333333300000000, 0x5555555544444444], 2358021260, 3435973836, 5787213826776645696, 2)

def nodeState269 : Position := ([0xcccc, 0xff00ff00cc00cc, 0xffffff00cccccc, 0xf0f0f0f0c0c0c0c, 0x333333338c8c8c8c, 0x5555555544444444], 3689348816240938124, 2358021260, 3689348813882916864, 1)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound269 : excluded 0xffffffffcccccccc target 5 nodeState269 :=
  joinSelected (ps := []) (codes := (readCodes 41 0x9189171c71c749849869c4d80870874d891791869c91869c917a5c9176ab4d8a5c4d87bb918b97b97b189174ab917b17b97ba34d8b97797b8f917907907)) (by decide) (by decide) (by decide +kernel) (show verifiedNodes 0xffffffffcccccccc target 4 [] from True.intro)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound268 : excluded 0xffffffffcccccccc target 6 nodeState268 :=
  joinSelected (ps := ([nodeState269] ++ [])) (codes := (readCodes 58 0x82491791769c49849869c4d881781782391792669c92669c917a7a917e2b4d87ab4d87bb926b97b9769c91782b917b17b97ba34d8b9779769c4a31c71c70000870874d88666bb4a34a36ab4abb974a3b97b8f1d81d8b8f)) (by decide) (by decide) (by decide +kernel) (verified_append (show verifiedNodes 0xffffffffcccccccc target 5 [nodeState269] from ⟨nodeBound269, True.intro⟩) (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro))

def group266_1States : List Position := (readCodes 3 0x163362062).map (stepNumber 0xffffffffcccccccc nodeState266)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group266_1 : verifiedNodes 0xffffffffcccccccc target 6 group266_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 8 [133, 1157], .cut 42 [133, 2148], .cut 34 [133, 1157]] (by decide +kernel)

def nodeState270 : Position := ([0xcccc, 0xcccccccc, 0xafafaf008c8c8c, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x3333333300000000, 0x5555555544444444], 49451287087713420, 72057589756382412, 5787213826776645696, 2)

def group270_0States : List Position := (readCodes 1 0x132).map (stepNumber 0xffffffffcccccccc nodeState270)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group270_0 : verifiedNodes 0xffffffffcccccccc target 5 group270_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 4 [133]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound270 : excluded 0xffffffffcccccccc target 6 nodeState270 :=
  joinSelected (ps := (group270_0States ++ [])) (codes := (readCodes 36 0x82469c82369c49849869c4d84d88668234d8a3a69c1c71c78239278239270870874d8bbb4dc7970007976bb4a34a36ab78f1d81d878f)) (by decide) (by decide) (by decide +kernel) (verified_append group270_0 (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound266 : excluded 0xffffffffcccccccc target 7 nodeState266 :=
  joinSelected (ps := ([nodeState267] ++ (group266_0States ++ ([nodeState268] ++ (group266_1States ++ ([nodeState270] ++ [])))))) (codes := (readCodes 26 0x1c782469c82369c823927927823087a7a000000a7a000ba7ba70004a30000004a31d80000001d8)) (by decide) (by decide) (by decide +kernel) (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState267] from ⟨nodeBound267, True.intro⟩) (verified_append group266_0 (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState268] from ⟨nodeBound268, True.intro⟩) (verified_append group266_1 (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState270] from ⟨nodeBound270, True.intro⟩) (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro))))))

def group261_4States : List Position := (readCodes 4 0xf65e65d65c65).map (stepNumber 0xffffffffcccccccc nodeState261)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group261_4 : verifiedNodes 0xffffffffcccccccc target 7 group261_4States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 64 [133, 1157], .cut 66 [133, 1157], .cut 64 [133, 1157], .cut 64 [133, 1157]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound261 : excluded 0xffffffffcccccccc target 8 nodeState261 :=
  joinSelected (ps := (group261_0States ++ ([nodeState262] ++ (group261_1States ++ (group261_2States ++ ([nodeState265] ++ (group261_3States ++ ([nodeState266] ++ (group261_4States ++ []))))))))) (codes := (readCodes 168 0x8649268240008231c71c70008239268230008641c71c70004d869c4980000871c708700008769c0870004d81c70c7000087823087000866927866000866823823000087927087000a7a1c71c700000069c69c0000001c71c7000a7a69c69c000000823823000a7ae3ba7a000a7a823823000000e3be2b000000087087000a7afbbfab000a7a087087000000fbbbbb0000001c71c7000ba73cf3c7000ba71c71c70000003cf1cf000ba7823823000000a2b82b000000823823000ba7a2ba23000ba708708700000028f08f000000087087000ba728f2870000000007970006bb0006bb0004a3a7a4a30004a30004a30006bba7a6ab00000000078f)) (by decide) (by decide) (by decide +kernel) (verified_append group261_0 (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState262] from ⟨nodeBound262, True.intro⟩) (verified_append group261_1 (verified_append group261_2 (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState265] from ⟨nodeBound265, True.intro⟩) (verified_append group261_3 (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState266] from ⟨nodeBound266, True.intro⟩) (verified_append group261_4 (show verifiedNodes 0xffffffffcccccccc target 7 [] from True.intro)))))))))

def group1_5States : List Position := (readCodes 17 0xc62f52b52e52d52c52852f42b42e42d42c42842f32e32a32d32).map (stepNumber 0xffffffffcccccccc nodeState1)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group1_5 : verifiedNodes 0xffffffffcccccccc target 8 group1_5States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 47 [], .cut 3 [133], .cut 3 [133], .cut 3 [133], .cut 6 [133], .cut 6 [133], .cut 13 [133], .cut 6 [133], .cut 6 [133], .cut 6 [133], .cut 48 [133], .cut 48 [133], .cut 48 [133], .cut 19 [133], .cut 48 [133], .cut 48 [133], .cut 33 [133]] (by decide +kernel)

end Rowsffffffffcccccccch11

end SixInput128114
