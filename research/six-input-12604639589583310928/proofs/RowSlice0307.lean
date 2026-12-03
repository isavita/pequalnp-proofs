import RowSlice0306

namespace SixInput128114
open SynthesisBounds TableRestriction

namespace Rowsffffffffcccccccch11
def nodeState434 : Position := ([0xc0c0, 0xc0c0c0c0, 0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x33333333cccccccc, 0x5555555544444444], 3689348817318890700, 3435973836, 3689348813882916864, 1)

def group434_0States : List Position := (readCodes 2 0x361360).map (stepNumber 0xffffffffcccccccc nodeState434)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group434_0 : verifiedNodes 0xffffffffcccccccc target 6 group434_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 164 [], .cut 12 [133]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound434 : excluded 0xffffffffcccccccc target 7 nodeState434 :=
  joinSelected (ps := (group434_0States ++ [])) (codes := (readCodes 47 0x1c78231c786369c1c769c1c78238668239231c73c71c71cf823797797a237974dc4dc7971c729c1c72dc8232dc2dcc238662dc2dcc660dc797ba77971c79261c7e1c0a3000000)) (by decide) (by decide) (by decide +kernel) (verified_append group434_0 (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro))

def group402_5States : List Position := (readCodes 1 0x962).map (stepNumber 0xffffffffcccccccc nodeState402)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group402_5 : verifiedNodes 0xffffffffcccccccc target 7 group402_5States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 16 [2084, 128]] (by decide +kernel)

def nodeState435 : Position := ([0xc0c0, 0xc0c0c0c0, 0xcccccccc, 0xff00ff00cc00cc, 0xffffff00cccccc, 0xf0f0f0f0c0c0c0c, 0x3333333300000000, 0x5555555544444444], 72057589756382412, 281470681795788, 71777214291247308, 1)

def group435_0States : List Position := (readCodes 2 0x341141).map (stepNumber 0xffffffffcccccccc nodeState435)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group435_0 : verifiedNodes 0xffffffffcccccccc target 6 group435_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 13 [69, 1157], .cut 70 [3170]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound435 : excluded 0xffffffffcccccccc target 7 nodeState435 :=
  joinSelected (ps := (group435_0States ++ [])) (codes := (readCodes 46 0x8241c78231c769c1c769c1c78238668239231c729c1c72dc2dca7a8232dc8662dc2dcbbb1c73c71c71cf82382b823a23ba3ba3866a667972dc0a32dc6ab0002dc0002dc78f)) (by decide) (by decide) (by decide +kernel) (verified_append group435_0 (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro))

def group402_6States : List Position := (readCodes 3 0xb53853a43).map (stepNumber 0xffffffffcccccccc nodeState402)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group402_6 : verifiedNodes 0xffffffffcccccccc target 7 group402_6States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 3 [2117, 160], .cut 6 [133, 2150], .cut 6 [133, 2150]] (by decide +kernel)

def nodeState436 : Position := ([0xc0c0, 0xc0c0c0c0, 0xcccccccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x3333333300000000, 0x5555555544444444, 0x5555ffff4444cccc], 6149102338071383244, 281470681795788, 6148914690950186052, 1)

def group436_0States : List Position := (readCodes 2 0x371171).map (stepNumber 0xffffffffcccccccc nodeState436)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group436_0 : verifiedNodes 0xffffffffcccccccc target 6 group436_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 13 [69, 1061], .cut 70 [3074]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound436 : excluded 0xffffffffcccccccc target 7 nodeState436 :=
  joinSelected (ps := (group436_0States ++ [])) (codes := (readCodes 46 0x29c8742dc8232dc8241c78231c72dc8662dcc668261c7bab1c78238668239230dc7977972dc1c73c71c71cf79782b8237977974dc4dc7972dc0a32dc4e40002dc0002dc1d8)) (by decide) (by decide) (by decide +kernel) (verified_append group436_0 (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro))

def group402_7States : List Position := (readCodes 1 0xa73).map (stepNumber 0xffffffffcccccccc nodeState402)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group402_7 : verifiedNodes 0xffffffffcccccccc target 7 group402_7States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 15 [2117, 160]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound402 : excluded 0xffffffffcccccccc target 8 nodeState402 :=
  joinSelected (ps := (group402_0States ++ ([nodeState403] ++ (group402_1States ++ ([nodeState414] ++ ([nodeState417] ++ (group402_2States ++ ([nodeState422] ++ ([nodeState425] ++ (group402_3States ++ ([nodeState426] ++ ([nodeState430] ++ (group402_4States ++ ([nodeState431] ++ ([nodeState434] ++ (group402_5States ++ ([nodeState435] ++ (group402_6States ++ ([nodeState436] ++ (group402_7States ++ [])))))))))))))))))))) (codes := (readCodes 246 0x8649268248231c71c78239268238641c71c786669c69cbab1c71c7bab69c69c8661c71c7bab823823866927866866823823bab9279234dc1c71c77973cf3c77971c71c74dc3cf1cf797823797c7aa2b82bc7a823823797a2b7977978667974dcbab4dc4dc8664dc797bab7972dc1c71c700069c29c0001c71c72dc69c2dc2dc8232dca7ac33833a7a8238232dcc332dc0008668662dcc762dc2dc8662dc000c76c662dcba70dc000797797000ba7ba72dc7977970e41c71c70a39260a30a31c71c70e49260e30000000000000000a70a30000a30008668662ab7977970a3ba70a30a37977972abba72a34b32dc2dc0a3a7a0a30a32dc2dc4b3a7a4a30001c71c700069c69c0001c71c700069c69c0000000000000004970007977970004dc4dc0007977970004dc4dc0000000000002dc2dc0000000000001c71c700069c69c0001c71c700069c69c00000000000000000000000000000079779700000000000079779700000078f000000000000000000)) (by decide) (by decide) (by decide +kernel) (verified_append group402_0 (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState403] from ⟨nodeBound403, True.intro⟩) (verified_append group402_1 (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState414] from ⟨nodeBound414, True.intro⟩) (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState417] from ⟨nodeBound417, True.intro⟩) (verified_append group402_2 (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState422] from ⟨nodeBound422, True.intro⟩) (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState425] from ⟨nodeBound425, True.intro⟩) (verified_append group402_3 (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState426] from ⟨nodeBound426, True.intro⟩) (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState430] from ⟨nodeBound430, True.intro⟩) (verified_append group402_4 (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState431] from ⟨nodeBound431, True.intro⟩) (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState434] from ⟨nodeBound434, True.intro⟩) (verified_append group402_5 (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState435] from ⟨nodeBound435, True.intro⟩) (verified_append group402_6 (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState436] from ⟨nodeBound436, True.intro⟩) (verified_append group402_7 (show verifiedNodes 0xffffffffcccccccc target 7 [] from True.intro))))))))))))))))))))

def group401_1States : List Position := (readCodes 1 0x920).map (stepNumber 0xffffffffcccccccc nodeState401)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group401_1 : verifiedNodes 0xffffffffcccccccc target 8 group401_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 13 []] (by decide +kernel)

def nodeState437 : Position := ([0xc0c0c0c0, 0xcccccccc, 0xffff0000cccc, 0xffffc0c0cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x3333333300000000, 0x5555555544444444], 281473915604172, 3233857728, 281470681795788, 1)

def group437_0States : List Position := (readCodes 13 0x950550b40a40940840b30730330b20a20620220).map (stepNumber 0xffffffffcccccccc nodeState437)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group437_0 : verifiedNodes 0xffffffffcccccccc target 7 group437_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 13 [], .cut 13 [69], .cut 13 [], .cut 166 [2117], .cut 6 [3205], .cut 6 [2117, 3238], .cut 166 [2117], .cut 8 [2117, 1184], .cut 10 [], .cut 10 [], .cut 162 [2117, 1184], .cut 65 [1154], .cut 13 [3141]] (by decide +kernel)

def nodeState438 : Position := ([0xcccccccc, 0xffff0000cccc, 0xffffc0c0cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x33333333c0c0c0c0, 0x5555555544444444], 3689348817116774592, 3233857728, 3689348813882916864, 1)

def group438_0States : List Position := (readCodes 25 0x852b42a42942842b32a32932832b51851a41941b21721750550740540720620520420610410).map (stepNumber 0xffffffffcccccccc nodeState438)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group438_0 : verifiedNodes 0xffffffffcccccccc target 6 group438_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 0 [2117, 1088], .cut 0 [2117, 1088], .cut 6 [2117, 1088], .cut 1 [1157, 2150, 1120], .cut 6 [69, 2150, 1120], .cut 1 [3205, 2150, 1120], .cut 65 [1154, 1091], .cut 12 [1157, 1094], .cut 1 [2117, 1184, 1127], .cut 1 [2117, 1184], .cut 12 [2181, 1094], .cut 13 [69, 1088], .cut 13 [69, 1088], .cut 6 [2117, 1184, 1121], .cut 70 [1058], .cut 167 [2117, 1088], .cut 146 [2117, 1088], .cut 147 [2117, 1088], .cut 69 [2117, 1088], .cut 146 [2117, 1088], .cut 1 [68, 2150, 1120], .cut 7 [2117, 1088], .cut 6 [2117, 1184, 1121], .cut 1 [3140, 2150, 1120], .cut 48 [2117, 1088]] (by decide +kernel)

def group438_1States : List Position := (readCodes 7 0xb62a62962862b52a52952).map (stepNumber 0xffffffffcccccccc nodeState438)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group438_1 : verifiedNodes 0xffffffffcccccccc target 6 group438_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 48 [2117, 1088, 1217], .cut 14 [2117, 1088], .cut 1 [3108, 2150, 1120], .cut 34 [2117, 1088], .cut 46 [2117, 1088], .cut 168 [2117, 1088], .cut 34 [2117, 1088]] (by decide +kernel)

end Rowsffffffffcccccccch11

end SixInput128114
