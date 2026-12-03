import RowSlice0301

namespace SixInput128114
open SynthesisBounds TableRestriction

namespace Rowsffffffffcccccccch11
def group351_7States : List Position := (readCodes 11 0xf65e65d65c65f64b64e64a64d64964c64).map (stepNumber 0xffffffffcccccccc nodeState351)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group351_7 : verifiedNodes 0xffffffffcccccccc target 8 group351_7States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 65 [], .cut 36 [], .cut 36 [1093], .cut 36 [], .cut 65 [], .cut 72 [], .cut 65 [], .cut 64 [1093], .cut 66 [1093], .cut 64 [1093], .cut 64 [1093]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound351 : excluded 0xffffffffcccccccc target 9 nodeState351 :=
  joinSelected (ps := (group351_0States ++ ([nodeState352] ++ ([nodeState364] ++ (group351_1States ++ ([nodeState375] ++ (group351_2States ++ ([nodeState383] ++ (group351_3States ++ ([nodeState387] ++ (group351_4States ++ ([nodeState391] ++ (group351_5States ++ ([nodeState393] ++ (group351_6States ++ ([nodeState396] ++ (group351_7States ++ []))))))))))))))))) (codes := (readCodes 260 0x8649268240008231c71c70008239268230008641c71c70000001c71c70000009269260000001c71c70000009269260000008238230000009279270000008238230000009279270004d869c4980000871c708700008769c0870004d81c70c70000878230870000009279270000008238230000879270870000000008660004dc1c71c70007973cf3c70007971c71c70004dc3cf1cf000797823797000c7aa2b82b000c7a823823000797a2b797000ba7000ba7000797000797000797000797000ba7000ba70007970870870004dc28f08f0004dc08708700079728f2870001d81c71c700078f69c78f00078f1c71c70001d869c1d700078f82378f000a7ac33833000a7a82382300078fc3378f00000000000000078f00078f00078f00078f00000000000000078f0870870002dc4970970002dc08708700078f49748700078fba77870001d87977870001d8ba71d800078f79778f0000e41c71c70000a39260a30000a31c71c70000e49260e3000000000000000000000b8f0000000870870000a30000a3)) (by decide) (by decide) (by decide +kernel) (verified_append group351_0 (verified_append (show verifiedNodes 0xffffffffcccccccc target 8 [nodeState352] from ⟨nodeBound352, True.intro⟩) (verified_append (show verifiedNodes 0xffffffffcccccccc target 8 [nodeState364] from ⟨nodeBound364, True.intro⟩) (verified_append group351_1 (verified_append (show verifiedNodes 0xffffffffcccccccc target 8 [nodeState375] from ⟨nodeBound375, True.intro⟩) (verified_append group351_2 (verified_append (show verifiedNodes 0xffffffffcccccccc target 8 [nodeState383] from ⟨nodeBound383, True.intro⟩) (verified_append group351_3 (verified_append (show verifiedNodes 0xffffffffcccccccc target 8 [nodeState387] from ⟨nodeBound387, True.intro⟩) (verified_append group351_4 (verified_append (show verifiedNodes 0xffffffffcccccccc target 8 [nodeState391] from ⟨nodeBound391, True.intro⟩) (verified_append group351_5 (verified_append (show verifiedNodes 0xffffffffcccccccc target 8 [nodeState393] from ⟨nodeBound393, True.intro⟩) (verified_append group351_6 (verified_append (show verifiedNodes 0xffffffffcccccccc target 8 [nodeState396] from ⟨nodeBound396, True.intro⟩) (verified_append group351_7 (show verifiedNodes 0xffffffffcccccccc target 8 [] from True.intro)))))))))))))))))

def nodeState401 : Position := ([0xc0c0c0c0, 0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x3333333300000000, 0x5555555544444444], 3233857728, 3435973836, 1085102592520621068, 2)

def group401_0States : List Position := (readCodes 4 0x820f10b10710).map (stepNumber 0xffffffffcccccccc nodeState401)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group401_0 : verifiedNodes 0xffffffffcccccccc target 8 group401_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 12 [], .cut 1 [69], .cut 12 [], .cut 6 [133]] (by decide +kernel)

def nodeState402 : Position := ([0xc0c0, 0xc0c0c0c0, 0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x3333333300000000, 0x5555555544444444], 49344, 3233857728, 281470681795788, 0)

def group402_0States : List Position := (readCodes 16 0xb40740340a40940540140840b30730b20720320b10710310).map (stepNumber 0xffffffffcccccccc nodeState402)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group402_0 : verifiedNodes 0xffffffffcccccccc target 7 group402_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 12 [2181], .cut 13 [69], .cut 12 [2181], .cut 6 [2117, 2214], .cut 164 [], .cut 6 [2117, 2214], .cut 14 [2117], .cut 6 [2117, 3238], .cut 3 [2117], .cut 4 [2117], .cut 5 [2117], .cut 4 [2117], .cut 3 [2117, 160], .cut 3 [2117], .cut 3 [2117, 160], .cut 3 [2117]] (by decide +kernel)

def nodeState403 : Position := ([0xc0c0c0c0, 0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0ccccc, 0x3333333300000000, 0x5555555544444444], 1085102592520670412, 49344, 1085102592520621068, 1)

def group403_0States : List Position := (readCodes 11 0xb40740340540840b20720520820b10710).map (stepNumber 0xffffffffcccccccc nodeState403)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group403_0 : verifiedNodes 0xffffffffcccccccc target 6 group403_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 12 [133, 1120], .cut 6 [69, 166, 1152], .cut 1 [2117, 160, 1152], .cut 13 [69, 3174], .cut 14 [2117, 1125], .cut 6 [3205, 166, 1152], .cut 1 [2117, 160, 1152], .cut 1 [2117, 1126], .cut 1 [], .cut 1 [2117], .cut 1 [2117, 160, 1152]] (by decide +kernel)

def nodeState404 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0ccccc, 0x33333333c0c0c0c0, 0x5555555544444444], 3689348817116774592, 3233857728, 3689348813882916864, 1)

def group404_0States : List Position := (readCodes 2 0x730530).map (stepNumber 0xffffffffcccccccc nodeState404)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group404_0 : verifiedNodes 0xffffffffcccccccc target 5 group404_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 1 [1093, 2150, 1120], .cut 1 [3141, 2150, 1120]] (by decide +kernel)

def nodeState405 : Position := ([0xcccccccc, 0xff00ff00cc00cc, 0xffffff00cccccc, 0xf0f0f0f0c0ccccc, 0x33333333c0c0c0c0, 0x5555555544444444], 72057589756382412, 281470681795788, 71777214291247308, 1)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound405 : excluded 0xffffffffcccccccc target 5 nodeState405 :=
  joinSelected (ps := []) (codes := (readCodes 41 0xc708708769c1c77a01c71d70871d80870971c729c1c72dc08768f0872dc78f78f1d8bbb1c73c71c71cf08728708708f1d8ba31d83d8797e0f8078076ab)) (by decide) (by decide) (by decide +kernel) (show verifiedNodes 0xffffffffcccccccc target 4 [] from True.intro)

def group404_1States : List Position := (readCodes 3 0xb31831a21).map (stepNumber 0xffffffffcccccccc nodeState404)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group404_1 : verifiedNodes 0xffffffffcccccccc target 5 group404_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 3 [2117, 160, 1152, 1154], .cut 6 [133, 1120, 2183, 1152], .cut 6 [133, 1120, 2183, 1152]] (by decide +kernel)

def nodeState406 : Position := ([0xcccccccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0ccccc, 0x33333333c0c0c0c0, 0x5555555544444444, 0x5555ffff4444cccc], 6149102338071383244, 281470681795788, 6148914690950186052, 1)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound406 : excluded 0xffffffffcccccccc target 5 nodeState406 :=
  joinSelected (ps := []) (codes := (readCodes 41 0x29c3dc0870872dc0c70870878631d878f78fc661c778f1c71d708778f0870970dc7977972dc1c73c71c71cf08728708708f7877874dc78f2dc8078074e4)) (by decide) (by decide) (by decide +kernel) (show verifiedNodes 0xffffffffcccccccc target 4 [] from True.intro)

def group404_2States : List Position := (readCodes 1 0xa51).map (stepNumber 0xffffffffcccccccc nodeState404)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group404_2 : verifiedNodes 0xffffffffcccccccc target 5 group404_2States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 15 [2117, 160, 1152, 1154]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound404 : excluded 0xffffffffcccccccc target 6 nodeState404 :=
  joinSelected (ps := (group404_0States ++ ([nodeState405] ++ (group404_1States ++ ([nodeState406] ++ (group404_2States ++ [])))))) (codes := (readCodes 180 0x8641c70c708769c0870871c708786469c69c8661c71c7bab7a07a0bab1c71c78667a07a0bab087087866927866866087087bab9274974dc1c71c77973cf3c77971c71c74dc3cf1cf4dc08708779728f2877970870874dc28f08f7978667974dcbab4dc4dc8664dc797bab7972dc1c71c700069c29c0001c71c72dc69c2dc2dc087087a7ac33487a7a0870872dcc332dc00086678f2dcc7678f2dc8662dc000c76c662dcba70dc000797797000ba7ba72dc7977970e41c71c78079268078071c71c70e4926d180a30870878078238078070870870a38230a3d17000907807866807807000807d17866c17a0f797a07807ba7807807797807a0fba780fd172dcc07807a7a8078072dc807d17a7a917)) (by decide) (by decide) (by decide +kernel) (verified_append group404_0 (verified_append (show verifiedNodes 0xffffffffcccccccc target 5 [nodeState405] from ⟨nodeBound405, True.intro⟩) (verified_append group404_1 (verified_append (show verifiedNodes 0xffffffffcccccccc target 5 [nodeState406] from ⟨nodeBound406, True.intro⟩) (verified_append group404_2 (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro))))))

def nodeState407 : Position := ([0xc0c0c0c0, 0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0ccccc, 0x33333333c0c0c0c0, 0x5555555544444444], 3689348817116774592, 3233857728, 3689348813882916864, 1)

def group407_0States : List Position := (readCodes 1 0x151).map (stepNumber 0xffffffffcccccccc nodeState407)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group407_0 : verifiedNodes 0xffffffffcccccccc target 5 group407_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 1 [2117, 160, 1152, 1160]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound407 : excluded 0xffffffffcccccccc target 6 nodeState407 :=
  joinSelected (ps := (group407_0States ++ [])) (codes := (readCodes 64 0x1c769c1c769c1c77a01c77a08238668239231c73c71c71cf4dc7977974dc7974dc4dc7971c729c1c72dc2dc8338232dc78f78f2dcc660dc797ba77971c70a31c70e30a38230000a70a30a38667970a37972a32dc0a32dc4a31c769c1c769c087)) (by decide) (by decide) (by decide +kernel) (verified_append group407_0 (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro))

end Rowsffffffffcccccccch11

end SixInput128114
