import RowSlice0237

namespace SixInput128114
open SynthesisBounds TableRestriction

namespace Rowsffffffffcccccccch11
def group8_2States : List Position := (readCodes 1 0xa51).map (stepNumber 0xffffffffcccccccc nodeState8)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group8_2 : verifiedNodes 0xffffffffcccccccc target 5 group8_2States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 15 [2117, 166, 1152, 1160]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound8 : excluded 0xffffffffcccccccc target 6 nodeState8 :=
  joinSelected (ps := (group8_0States ++ ([nodeState9] ++ (group8_1States ++ ([nodeState10] ++ (group8_2States ++ [])))))) (codes := (readCodes 123 0xe41c71c70a3bb00a30a31c71c70e4bb00e30e61c71c7bab7a07a0bab1c71c70e67a0f1cbab0a30a30e69270e60e60a30a3bab9279234dc1c71c77973cf3c77971c71c74dc3cf1cfba70a30a37972ab7977970a3797ba72ab2a37970e67974dcbab4dc4dc0e64dc797bab7972dc1c71c700069c29c0001c71c72dc69c2dc0000a30a32dc4b32dc2dc0a32dc0004b34a30000e678f2dc4f678f2dc0e62dc0004f64e62dcba70dc000797797000ba7ba72dc7977970000001e4)) (by decide) (by decide) (by decide +kernel) (verified_append group8_0 (verified_append (show verifiedNodes 0xffffffffcccccccc target 5 [nodeState9] from ⟨nodeBound9, True.intro⟩) (verified_append group8_1 (verified_append (show verifiedNodes 0xffffffffcccccccc target 5 [nodeState10] from ⟨nodeBound10, True.intro⟩) (verified_append group8_2 (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro))))))

def nodeState11 : Position := ([0xc0c0c0c0, 0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0ccccc, 0x33333333cccccccc, 0x5555555544444444], 3689348817318890700, 3435973836, 3689348813882916864, 1)

def group11_0States : List Position := (readCodes 1 0x350).map (stepNumber 0xffffffffcccccccc nodeState11)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group11_0 : verifiedNodes 0xffffffffcccccccc target 5 group11_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 16 [100, 1088, 102]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound11 : excluded 0xffffffffcccccccc target 6 nodeState11 :=
  joinSelected (ps := (group11_0States ++ [])) (codes := (readCodes 46 0x1c78231c78631c77a01c77a08238668239231c73c71c71cf823797797a237974dc4dc7971c729c1c72dc8232dc2dcc2378f78f2dcc660dc797ba77971c79261c7e1c0a3000)) (by decide) (by decide) (by decide +kernel) (verified_append group11_0 (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro))

def group3_2States : List Position := (readCodes 1 0x951).map (stepNumber 0xffffffffcccccccc nodeState3)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group3_2 : verifiedNodes 0xffffffffcccccccc target 6 group3_2States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 16 [2084, 133, 1120]] (by decide +kernel)

def nodeState12 : Position := ([0xc0c0c0c0, 0xcccccccc, 0xff00ff00cc00cc, 0xffffff00cccccc, 0xf0f0f0f0c0ccccc, 0x3333333300000000, 0x5555555544444444], 72057589756382412, 281470681795788, 71777214291247308, 1)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound12 : excluded 0xffffffffcccccccc target 6 nodeState12 :=
  joinSelected (ps := []) (codes := (readCodes 45 0x8241c78231c71c77a01c71d71d88668231d81c729c1c72dc2dca7a8232dc78f78f1d8bbb1c73c71c71cf82382b823a231d8ba31d83d87972dc0a32dc6ab68f0870872dc)) (by decide) (by decide) (by decide +kernel) (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro)

def group3_3States : List Position := (readCodes 3 0xb42842a32).map (stepNumber 0xffffffffcccccccc nodeState3)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group3_3 : verifiedNodes 0xffffffffcccccccc target 6 group3_3States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 3 [2117, 166, 1152], .cut 6 [2117, 166, 1152], .cut 6 [2117, 166, 1152]] (by decide +kernel)

def nodeState13 : Position := ([0xc0c0c0c0, 0xcccccccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0ccccc, 0x3333333300000000, 0x5555555544444444, 0x5555ffff4444cccc], 6149102338071383244, 281470681795788, 6148914690950186052, 1)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound13 : excluded 0xffffffffcccccccc target 6 nodeState13 :=
  joinSelected (ps := []) (codes := (readCodes 45 0x29c8742dc8232dc8241c78231c71d878f78fc661c778f1c71d778f86682378f0dc7977972dc1c73c71c71cf79782b8237977877874dc78f2dc0a32dc4e43dc0870872dc)) (by decide) (by decide) (by decide +kernel) (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro)

def group3_4States : List Position := (readCodes 1 0xa62).map (stepNumber 0xffffffffcccccccc nodeState3)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group3_4 : verifiedNodes 0xffffffffcccccccc target 6 group3_4States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 15 [2117, 166, 1152]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound3 : excluded 0xffffffffcccccccc target 7 nodeState3 :=
  joinSelected (ps := (group3_0States ++ ([nodeState4] ++ ([nodeState7] ++ (group3_1States ++ ([nodeState8] ++ ([nodeState11] ++ (group3_2States ++ ([nodeState12] ++ (group3_3States ++ ([nodeState13] ++ (group3_4States ++ [])))))))))))) (codes := (readCodes 201 0x8649268248231c71c78239268238641c71c78661c71c7bab7a07a0bab1c71c78667a07a0bab823823866927866866823823bab9279234dc1c71c77973cf3c77971c71c74dc3cf1cf797823797c7aa2b82bc7a823823797a2b7977978667974dcbab4dc4dc8664dc797bab7972dc1c71c700069c29c0001c71c72dc69c2dc2dc8232dca7ac33833a7a8238232dcc332dc00086678f2dcc7678f2dc8662dc000c76c662dcba70dc000797797000ba7ba72dc7977970e41c71c70a39260a30a31c71c70e49260e30000000000000000a70a38660a30a30000a30008668660001c70c708769c0870871c708700069c69c00000000000000000008786608708700008700086649728f7972870874dc08708779708728f4dc08f0000004870872dc0870870000870002dc2dc0000001e4)) (by decide) (by decide) (by decide +kernel) (verified_append group3_0 (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState4] from ⟨nodeBound4, True.intro⟩) (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState7] from ⟨nodeBound7, True.intro⟩) (verified_append group3_1 (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState8] from ⟨nodeBound8, True.intro⟩) (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState11] from ⟨nodeBound11, True.intro⟩) (verified_append group3_2 (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState12] from ⟨nodeBound12, True.intro⟩) (verified_append group3_3 (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState13] from ⟨nodeBound13, True.intro⟩) (verified_append group3_4 (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro))))))))))))

def nodeState14 : Position := ([0xc0c0c0c0, 0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0xf0f0f0f0c0ccccc, 0x3333333300000000, 0x5555555544444444], 3233857728, 3435973836, 1085102592520621068, 2)

def group14_0States : List Position := (readCodes 6 0x250150050320120310).map (stepNumber 0xffffffffcccccccc nodeState14)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group14_0 : verifiedNodes 0xffffffffcccccccc target 6 group14_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 1 [69, 166, 1152], .cut 13 [3141], .cut 6 [3205, 166, 1152], .cut 6 [133], .cut 1 [1093], .cut 12 [2181]] (by decide +kernel)

def nodeState15 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0xf0f0f0f0c0ccccc, 0x33333333c0c0c0c0, 0x5555555544444444], 3689348817116774592, 3233857728, 3689348813882916864, 1)

def group15_0States : List Position := (readCodes 3 0x41331031).map (stepNumber 0xffffffffcccccccc nodeState15)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group15_0 : verifiedNodes 0xffffffffcccccccc target 5 group15_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 6 [133, 1120, 2183, 1152], .cut 6 [133, 1120, 2183, 1152], .cut 6 [133, 2150, 1120]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound15 : excluded 0xffffffffcccccccc target 6 nodeState15 :=
  joinSelected (ps := (group15_0States ++ [])) (codes := (readCodes 81 0x1c769c1c769c1c77a01c77a082392782392769c1c769c1c78239270870878661c73c71c71cf4dc7977974dc7974dc4dc7977974dc4dc7971c729c1c72dc2dc8338232dc78f78f2dc0000002dc2dc0000dc797ba77971c7d171c7d180a3d17d170a39079070a3d17d170a3807807797d177972a3d170a3917917)) (by decide) (by decide) (by decide +kernel) (verified_append group15_0 (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro))

def group14_1States : List Position := (readCodes 3 0x351051341).map (stepNumber 0xffffffffcccccccc nodeState14)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group14_1 : verifiedNodes 0xffffffffcccccccc target 6 group14_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 12 [133, 1120], .cut 12 [133], .cut 1 [2117, 3174]] (by decide +kernel)

def nodeState16 : Position := ([0xc0c0c0c0, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0xf0f0f0f0c0ccccc, 0x33333333cccccccc, 0x5555555544444444], 3689348817318890700, 3435973836, 3689348813882916864, 1)

def group16_0States : List Position := (readCodes 4 0x41331031350).map (stepNumber 0xffffffffcccccccc nodeState16)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group16_0 : verifiedNodes 0xffffffffcccccccc target 5 group16_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 16 [100, 1088, 102], .cut 6 [2117, 166, 1152, 1160], .cut 6 [2117, 166, 1152, 1160], .cut 6 [2117, 166, 1127]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound16 : excluded 0xffffffffcccccccc target 6 nodeState16 :=
  joinSelected (ps := (group16_0States ++ [])) (codes := (readCodes 58 0x1c70a31c70e31c77a01c77a00a39270a392769c1c769c1c70a39270a39270e61c73c71c71cf0a37977972a37974dc4dc7977974dc4dc7971c729c1c72dc0a32dc2dc4a378f78f2dc0000002dc2dc0000dc797ba7797000)) (by decide) (by decide) (by decide +kernel) (verified_append group16_0 (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro))

end Rowsffffffffcccccccch11

end SixInput128114
