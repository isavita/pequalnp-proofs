import RowSlice0302

namespace SixInput128114
open SynthesisBounds TableRestriction

namespace Rowsffffffffcccccccch11
def group403_1States : List Position := (readCodes 7 0xb41741541841b60860950).map (stepNumber 0xffffffffcccccccc nodeState403)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group403_1 : verifiedNodes 0xffffffffcccccccc target 6 group403_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 16 [2084, 128, 1120], .cut 17 [2178], .cut 17 [2178], .cut 12 [133, 1120], .cut 1 [2117, 1126], .cut 1 [2117, 3174], .cut 12 [133, 1120]] (by decide +kernel)

def nodeState408 : Position := ([0xc0c0c0c0, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0ccccc, 0x33333333cccccccc, 0x5555555544444444], 3689348817318890700, 3435973836, 3689348813882916864, 1)

def group408_0States : List Position := (readCodes 2 0xb40740).map (stepNumber 0xffffffffcccccccc nodeState408)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group408_0 : verifiedNodes 0xffffffffcccccccc target 5 group408_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 12 [133, 1120], .cut 12 [133, 1120, 1127]] (by decide +kernel)

def nodeState409 : Position := ([0xc0c0c0c0, 0xff00ff00cc00cc, 0xffffff00cccccc, 0xf0f0f0f0c0ccccc, 0x33333333cccccccc, 0x5555555544444444], 72057589756382412, 281470681795788, 71777214291247308, 1)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound409 : excluded 0xffffffffcccccccc target 5 nodeState409 :=
  joinSelected (ps := []) (codes := (readCodes 41 0x1c70a31c70e31c77a01c71d70a31d81d89231c729c1c72dc0a32dc2dc6ab78f78f1d8bbb1c73c71c71cf0a30ab0a32a31d8ba31d83d879768f0870872dc)) (by decide) (by decide) (by decide +kernel) (show verifiedNodes 0xffffffffcccccccc target 4 [] from True.intro)

def group408_1States : List Position := (readCodes 5 0xb41841b31831a21).map (stepNumber 0xffffffffcccccccc nodeState408)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group408_1 : verifiedNodes 0xffffffffcccccccc target 5 group408_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 3 [2117, 160, 1152, 1160], .cut 6 [2117, 166, 1152, 1160], .cut 6 [2117, 166, 1152, 1160], .cut 2 [2117, 1125, 1127], .cut 20 [130, 1094]] (by decide +kernel)

def nodeState410 : Position := ([0xc0c0c0c0, 0xff00ff00cc00cc, 0xf0f0f0f0c0ccccc, 0x33333333cccccccc, 0x5555555544444444, 0x5555ffff4444cccc], 6149102338071383244, 281470681795788, 6148914690950186052, 1)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound410 : excluded 0xffffffffcccccccc target 5 nodeState410 :=
  joinSelected (ps := []) (codes := (readCodes 41 0x29c2dc0a32dc4e41c70a31c70e31d878f78f4e61c778f1c71d70a378f78f9230dc7977972dc1c73c71c71cf0a37977972a37877874dc78f3dc0870872dc)) (by decide) (by decide) (by decide +kernel) (show verifiedNodes 0xffffffffcccccccc target 4 [] from True.intro)

def group408_2States : List Position := (readCodes 1 0xa51).map (stepNumber 0xffffffffcccccccc nodeState408)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group408_2 : verifiedNodes 0xffffffffcccccccc target 5 group408_2States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 15 [2117, 160, 1152, 1160]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound408 : excluded 0xffffffffcccccccc target 6 nodeState408 :=
  joinSelected (ps := (group408_0States ++ ([nodeState409] ++ (group408_1States ++ ([nodeState410] ++ (group408_2States ++ [])))))) (codes := (readCodes 123 0xe41c71c70a3bb00a30a31c71c70e4bb00e30e61c71c7bab7a07a0bab1c71c70e67a0f1cbab0a30a30e69270e60e60a30a3bab9279234dc1c71c77973cf3c77971c71c74dc3cf1cfba70a30a37972ab7977970a3797ba72ab2a37970e67974dcbab4dc4dc0e64dc797bab7972dc1c71c700069c29c0001c71c72dc69c2dc0000a30a32dc4b32dc2dc0a32dc0004b34a30000e678f2dc4f678f2dc0e62dc0004f64e62dcba70dc000797797000ba7ba72dc7977970000001e4)) (by decide) (by decide) (by decide +kernel) (verified_append group408_0 (verified_append (show verifiedNodes 0xffffffffcccccccc target 5 [nodeState409] from ⟨nodeBound409, True.intro⟩) (verified_append group408_1 (verified_append (show verifiedNodes 0xffffffffcccccccc target 5 [nodeState410] from ⟨nodeBound410, True.intro⟩) (verified_append group408_2 (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro))))))

def nodeState411 : Position := ([0xc0c0c0c0, 0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0ccccc, 0x33333333cccccccc, 0x5555555544444444], 3689348817318890700, 3435973836, 3689348813882916864, 1)

def group411_0States : List Position := (readCodes 1 0x350).map (stepNumber 0xffffffffcccccccc nodeState411)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group411_0 : verifiedNodes 0xffffffffcccccccc target 5 group411_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 12 [133, 1120]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound411 : excluded 0xffffffffcccccccc target 6 nodeState411 :=
  joinSelected (ps := (group411_0States ++ [])) (codes := (readCodes 46 0x1c78231c78631c77a01c77a08238668239231c73c71c71cf823797797a237974dc4dc7971c729c1c72dc8232dc2dcc2378f78f2dcc660dc797ba77971c79261c7e1c0a3000)) (by decide) (by decide) (by decide +kernel) (verified_append group411_0 (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro))

def group403_2States : List Position := (readCodes 1 0x951).map (stepNumber 0xffffffffcccccccc nodeState403)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group403_2 : verifiedNodes 0xffffffffcccccccc target 6 group403_2States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 16 [2084, 128, 1120]] (by decide +kernel)

def nodeState412 : Position := ([0xc0c0c0c0, 0xcccccccc, 0xff00ff00cc00cc, 0xffffff00cccccc, 0xf0f0f0f0c0ccccc, 0x3333333300000000, 0x5555555544444444], 72057589756382412, 281470681795788, 71777214291247308, 1)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound412 : excluded 0xffffffffcccccccc target 6 nodeState412 :=
  joinSelected (ps := []) (codes := (readCodes 45 0x8241c78231c71c77a01c71d71d88668231d81c729c1c72dc2dca7a8232dc78f78f1d8bbb1c73c71c71cf82382b823a231d8ba31d83d87972dc0a32dc6ab68f0870872dc)) (by decide) (by decide) (by decide +kernel) (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro)

def group403_3States : List Position := (readCodes 3 0xb42842a32).map (stepNumber 0xffffffffcccccccc nodeState403)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group403_3 : verifiedNodes 0xffffffffcccccccc target 6 group403_3States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 3 [2117, 160, 1152], .cut 6 [2117, 166, 1152], .cut 6 [2117, 166, 1152]] (by decide +kernel)

def nodeState413 : Position := ([0xc0c0c0c0, 0xcccccccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0ccccc, 0x3333333300000000, 0x5555555544444444, 0x5555ffff4444cccc], 6149102338071383244, 281470681795788, 6148914690950186052, 1)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound413 : excluded 0xffffffffcccccccc target 6 nodeState413 :=
  joinSelected (ps := []) (codes := (readCodes 45 0x29c8742dc8232dc8241c78231c71d878f78fc661c778f1c71d778f86682378f0dc7977972dc1c73c71c71cf79782b8237977877874dc78f2dc0a32dc4e43dc0870872dc)) (by decide) (by decide) (by decide +kernel) (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro)

def group403_4States : List Position := (readCodes 1 0xa62).map (stepNumber 0xffffffffcccccccc nodeState403)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group403_4 : verifiedNodes 0xffffffffcccccccc target 6 group403_4States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 15 [2117, 160, 1152]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound403 : excluded 0xffffffffcccccccc target 7 nodeState403 :=
  joinSelected (ps := (group403_0States ++ ([nodeState404] ++ ([nodeState407] ++ (group403_1States ++ ([nodeState408] ++ ([nodeState411] ++ (group403_2States ++ ([nodeState412] ++ (group403_3States ++ ([nodeState413] ++ (group403_4States ++ [])))))))))))) (codes := (readCodes 225 0x8649268248231c71c78239268238641c71c78661c71c7bab7a07a0bab1c71c78667a07a0bab823823866927866866823823bab9279234dc1c71c77973cf3c77971c71c74dc3cf1cf797823797c7aa2b82bc7a823823797a2b7977978667974dcbab4dc4dc8664dc797bab7972dc1c71c700069c29c0001c71c72dc69c2dc2dc8232dca7ac33833a7a8238232dcc332dc00086678f2dcc7678f2dc8662dc000c76c662dcba70dc000797797000ba7ba72dc7977970e41c71c70a39260a30a31c71c70e49260e30000000000000000a70a38660a30a30000a30008668662ab7977970a3ba70a30a37977972abba72a34b32dc2dc0a3a7a0a30a32dc2dc4b3a7a4a30001c70c708769c0870871c708700069c69c00000000000000000008786608708700008700086649728f7972870874dc08708779708728f4dc08f0000004870872dc0870870000870002dc2dc0000001e4)) (by decide) (by decide) (by decide +kernel) (verified_append group403_0 (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState404] from ⟨nodeBound404, True.intro⟩) (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState407] from ⟨nodeBound407, True.intro⟩) (verified_append group403_1 (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState408] from ⟨nodeBound408, True.intro⟩) (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState411] from ⟨nodeBound411, True.intro⟩) (verified_append group403_2 (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState412] from ⟨nodeBound412, True.intro⟩) (verified_append group403_3 (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState413] from ⟨nodeBound413, True.intro⟩) (verified_append group403_4 (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro))))))))))))

def group402_1States : List Position := (readCodes 1 0x550).map (stepNumber 0xffffffffcccccccc nodeState402)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group402_1 : verifiedNodes 0xffffffffcccccccc target 7 group402_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 5 [2117]] (by decide +kernel)

end Rowsffffffffcccccccch11

end SixInput128114
