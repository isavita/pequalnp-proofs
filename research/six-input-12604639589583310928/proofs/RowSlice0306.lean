import RowSlice0305

namespace SixInput128114
open SynthesisBounds TableRestriction

namespace Rowsffffffffcccccccch11
def group426_0States : List Position := (readCodes 7 0x331131321310210110010).map (stepNumber 0xffffffffcccccccc nodeState426)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group426_0 : verifiedNodes 0xffffffffcccccccc target 6 group426_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 27 [2117, 160], .cut 27 [2117], .cut 27 [], .cut 34 [], .cut 12 [133, 2086], .cut 34 [2117, 160], .cut 33 [2117, 160]] (by decide +kernel)

def nodeState427 : Position := ([0xc0c0, 0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x3333333340404040, 0x5555555544444444], 3689348814960869440, 1077952576, 3689348813882916864, 1)

def group427_0States : List Position := (readCodes 2 0x350150).map (stepNumber 0xffffffffcccccccc nodeState427)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group427_0 : verifiedNodes 0xffffffffcccccccc target 5 group427_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 27 [2117, 1088], .cut 34 []] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound427 : excluded 0xffffffffcccccccc target 6 nodeState427 :=
  joinSelected (ps := (group427_0States ++ [])) (codes := (readCodes 64 0x1c71c782369c49849869c4d84d886649749749c7977974dc4dc7977974dc7974dc4d879729c29c9262dc2dc8338232dc0d80d82dc4d80dc797ba779769cd17d17fa00a3d17d170a3d170a3c17c17797d177972a3d170a3917917000823000823)) (by decide) (by decide) (by decide +kernel) (verified_append group427_0 (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro))

def nodeState428 : Position := ([0xc0c0, 0x40404040, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x33333333cccccccc, 0x5555555544444444], 3689348817318890700, 3435973836, 3689348813882916864, 1)

def nodeState429 : Position := ([0xc0c0, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x333333338c8c8c8c, 0x5555555544444444], 3689348816240938124, 1077952576, 3689348817318890700, 3)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound429 : excluded 0xffffffffcccccccc target 5 nodeState429 :=
  joinSelected (ps := []) (codes := (readCodes 44 0xd18d171c71c749849869c4d84974974d8d17d18797797f187974dcd177977974dc4d8797918918926d189179172dcd170d80d82dc4d80dc797b97797b8fd17907907)) (by decide) (by decide) (by decide +kernel) (show verifiedNodes 0xffffffffcccccccc target 4 [] from True.intro)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound428 : excluded 0xffffffffcccccccc target 6 nodeState428 :=
  joinSelected (ps := ([nodeState429] ++ [])) (codes := (readCodes 42 0xd180a3d18fa049849869c4d80a34d84d8923d18797797f180a37977972a37974dc4d8797918918926d180a32dc2dc4a30d80d82dc4d80dc797ba77970001e8)) (by decide) (by decide) (by decide +kernel) (verified_append (show verifiedNodes 0xffffffffcccccccc target 5 [nodeState429] from ⟨nodeBound429, True.intro⟩) (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound426 : excluded 0xffffffffcccccccc target 7 nodeState426 :=
  joinSelected (ps := (group426_0States ++ ([nodeState427] ++ ([nodeState428] ++ [])))) (codes := (readCodes 73 0x82469c82369c49849869c4d84d88668234d849c7977974dc79782b8237977974dc4d879729c29c9262dc2dc8338232dc0d80d82dc4d80dc797ba779769c0a369cfa00004d80a34d88667970a37972a32dc0a32dc4a31c70004977974dc7974dc0002dc0002dc000000000000000)) (by decide) (by decide) (by decide +kernel) (verified_append group426_0 (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState427] from ⟨nodeBound427, True.intro⟩) (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState428] from ⟨nodeBound428, True.intro⟩) (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro))))

def nodeState430 : Position := ([0xc0c0, 0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x3333333300000000, 0x5555555544444444, 0x55555555c4c4c4c4], 6148914693106091204, 3233857728, 6148914690950186052, 1)

def group430_0States : List Position := (readCodes 3 0x272172370).map (stepNumber 0xffffffffcccccccc nodeState430)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group430_0 : verifiedNodes 0xffffffffcccccccc target 6 group430_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 164 [3077], .cut 13 [69, 1061], .cut 15 [2117, 160]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound430 : excluded 0xffffffffcccccccc target 7 nodeState430 :=
  joinSelected (ps := (group430_0States ++ [])) (codes := (readCodes 79 0x69c8648238238648641c78231c78664974974d84981c74971c74978668234974dc7977974dc1c73c71c71cf79782b8237974974dc4976972dc0000002dc1c77a01c72dc2dc8338232dc0970972dc4970dc797ba77970e40a30a30e41c70a31c7fa0d174970a3497866797f977972a32dc0a32dc4a3000)) (by decide) (by decide) (by decide +kernel) (verified_append group430_0 (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro))

def group402_4States : List Position := (readCodes 6 0xb52752552852b71a71).map (stepNumber 0xffffffffcccccccc nodeState402)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group402_4 : verifiedNodes 0xffffffffcccccccc target 7 group402_4States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 27 [2117, 160], .cut 17 [130], .cut 12 [133], .cut 65 [130], .cut 12 [133], .cut 12 [133]] (by decide +kernel)

def nodeState431 : Position := ([0xc0c0, 0xc0c0c0c0, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x33333333cccccccc, 0x5555555544444444], 3689348817318890700, 3435973836, 3689348813882916864, 1)

def group431_0States : List Position := (readCodes 6 0xb51751351b50750350).map (stepNumber 0xffffffffcccccccc nodeState431)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group431_0 : verifiedNodes 0xffffffffcccccccc target 6 group431_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 164 [], .cut 164 [], .cut 164 [1061], .cut 12 [133], .cut 12 [133], .cut 12 [133, 1094]] (by decide +kernel)

def nodeState432 : Position := ([0xc0c0, 0xc0c0c0c0, 0xff00ff00cc00cc, 0xffffff00cccccc, 0xf0f0f0f0c0c0c0c, 0x33333333cccccccc, 0x5555555544444444], 72057589756382412, 281470681795788, 71777214291247308, 1)

def group432_0States : List Position := (readCodes 1 0x331).map (stepNumber 0xffffffffcccccccc nodeState432)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group432_0 : verifiedNodes 0xffffffffcccccccc target 5 group432_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 70 [3170, 1094]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound432 : excluded 0xffffffffcccccccc target 6 nodeState432 :=
  joinSelected (ps := (group432_0States ++ [])) (codes := (readCodes 42 0x1c70a31c70e369c1c769c1c70a30e60a39231c729c1c72dc0a32dc2dc6ab0e62dc2dcbbb1c73c71c71cf0a30ab0a32a3ba3ba30e62e67970009179172dc78f)) (by decide) (by decide) (by decide +kernel) (verified_append group432_0 (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro))

def group431_1States : List Position := (readCodes 5 0xb52852b42842a32).map (stepNumber 0xffffffffcccccccc nodeState431)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group431_1 : verifiedNodes 0xffffffffcccccccc target 6 group431_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 3 [2117, 160, 1127], .cut 6 [133, 2150, 1127], .cut 6 [133, 2150, 1127], .cut 70 [1061], .cut 29 [2113, 160]] (by decide +kernel)

def nodeState433 : Position := ([0xc0c0, 0xc0c0c0c0, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x33333333cccccccc, 0x5555555544444444, 0x5555ffff4444cccc], 6149102338071383244, 281470681795788, 6148914690950186052, 1)

def group433_0States : List Position := (readCodes 1 0x361).map (stepNumber 0xffffffffcccccccc nodeState433)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group433_0 : verifiedNodes 0xffffffffcccccccc target 5 group433_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 70 [1061, 3107]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound433 : excluded 0xffffffffcccccccc target 6 nodeState433 :=
  joinSelected (ps := (group433_0States ++ [])) (codes := (readCodes 42 0x29c2dc0a32dc4e41c70a31c70e32dc0e62dc4e60a61c7bab1c70a30e60a39230dc7977972dc1c73c71c71cf0a37977972a37974dc4dc7970009179172dc1d8)) (by decide) (by decide) (by decide +kernel) (verified_append group433_0 (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro))

def group431_2States : List Position := (readCodes 1 0xa62).map (stepNumber 0xffffffffcccccccc nodeState431)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group431_2 : verifiedNodes 0xffffffffcccccccc target 6 group431_2States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 15 [2117, 160, 1127]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound431 : excluded 0xffffffffcccccccc target 7 nodeState431 :=
  joinSelected (ps := (group431_0States ++ ([nodeState432] ++ (group431_1States ++ ([nodeState433] ++ (group431_2States ++ [])))))) (codes := (readCodes 126 0xe41c71c70a3bb00a30a31c71c70e4bb00e30e669c69cbab1c71c7bab69c69c0e61c71c7bab0a30a30e69270e60e60a30a3bab9279234dc1c71c77973cf3c77971c71c74dc3cf1cfba70a30a37972ab7977970a3797ba72ab2a37970e67974dcbab4dc4dc0e64dc797bab7972dc1c71c700069c29c0001c71c72dc69c2dc0000a30a32dc4b32dc2dc0a32dc0004b34a30000e60e62dc4f62dc2dc0e62dc0004f64e62dcba70dc000797797000ba7ba72dc797797000000000000000000)) (by decide) (by decide) (by decide +kernel) (verified_append group431_0 (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState432] from ⟨nodeBound432, True.intro⟩) (verified_append group431_1 (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState433] from ⟨nodeBound433, True.intro⟩) (verified_append group431_2 (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro))))))

end Rowsffffffffcccccccch11

end SixInput128114
