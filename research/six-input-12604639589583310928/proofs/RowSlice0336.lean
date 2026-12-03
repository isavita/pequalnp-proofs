import RowSlice0335

namespace SixInput128114
open SynthesisBounds TableRestriction

namespace Rowsffffffffcccccccch11
def nodeState606 : Position := ([0xc0c0c0c0, 0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x33333333cccccccc, 0x5555555544444444, 0x55ff55ff44cc44cc], 6196766167144350924, 71777214291247308, 6148914690950186052, 1)

def group606_0States : List Position := (readCodes 3 0x270170070).map (stepNumber 0xffffffffcccccccc nodeState606)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group606_0 : verifiedNodes 0xffffffffcccccccc target 6 group606_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 27 [2117, 1094], .cut 27 [1061, 3108], .cut 27 [1061]] (by decide +kernel)

def nodeState607 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x33333333cccccccc, 0x5555555544444444, 0x55ff55ff040c040c], 6196766166058009612, 3233857728, 6196766167144350924, 3)

def group607_0States : List Position := (readCodes 4 0x261161260130).map (stepNumber 0xffffffffcccccccc nodeState607)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group607_0 : verifiedNodes 0xffffffffcccccccc target 5 group607_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 65 [1061, 1060, 3076], .cut 12 [1061], .cut 177 [1061, 2149], .cut 180 [133, 1094]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound607 : excluded 0xffffffffcccccccc target 6 nodeState607 :=
  joinSelected (ps := (group607_0States ++ [])) (codes := (readCodes 81 0x1c769c9261c7a6c823823a6c1c78231c7863087087866a6e8261c72cf1c78238668239237974dcba77971c73c71c71cf823797797a23797ba386679778f00000078f1c778f1c71d782378f78fc2378f2dc2dc78f7877871d878f3ee0009079071c79261c79260a30e60e6000866797ba7797ba778f3ee78fa5c)) (by decide) (by decide) (by decide +kernel) (verified_append group607_0 (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro))

def group606_1States : List Position := (readCodes 4 0x371271171071).map (stepNumber 0xffffffffcccccccc nodeState606)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group606_1 : verifiedNodes 0xffffffffcccccccc target 6 group606_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 136 [2117, 1094], .cut 36 [2117, 1094], .cut 35 [2117, 1094], .cut 36 [2117, 1094]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound606 : excluded 0xffffffffcccccccc target 7 nodeState606 :=
  joinSelected (ps := (group606_0States ++ ([nodeState607] ++ (group606_1States ++ [])))) (codes := (readCodes 36 0x3cfa6c823823a6c1c78231c7863a6e866866a6e8261c7bab1c78238668239234dc1c77972dc78f78f2dc000000000000000000000000)) (by decide) (by decide) (by decide +kernel) (verified_append group606_0 (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState607] from ⟨nodeBound607, True.intro⟩) (verified_append group606_1 (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro))))

def group592_7States : List Position := (readCodes 1 0xe63).map (stepNumber 0xffffffffcccccccc nodeState592)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group592_7 : verifiedNodes 0xffffffffcccccccc target 7 group592_7States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 56 [2117, 1094]] (by decide +kernel)

def nodeState608 : Position := ([0xc0c0c0c0, 0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x33333333cccccccc, 0x5500550044004400, 0x5555555544444444], 6124988952853103616, 71777214291247308, 6148914690950186052, 3)

def group608_0States : List Position := (readCodes 8 0x361261161061360260160060).map (stepNumber 0xffffffffcccccccc nodeState608)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group608_0 : verifiedNodes 0xffffffffcccccccc target 6 group608_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 69 [1061], .cut 58 [1061], .cut 112 [1061], .cut 68 [1061], .cut 69 [2117, 1094], .cut 9 [2117, 1094], .cut 112 [2117, 1094], .cut 9 [2117, 1094]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound608 : excluded 0xffffffffcccccccc target 7 nodeState608 :=
  joinSelected (ps := (group608_0States ++ [])) (codes := (readCodes 34 0x3cf1c78231c7863823a2ba2b8238261c7bab1c7866babbab8668238668239237971d878f78f1d8000000000000000000000000)) (by decide) (by decide) (by decide +kernel) (verified_append group608_0 (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro))

def group592_8States : List Position := (readCodes 6 0xd64c64f54e54d54c54).map (stepNumber 0xffffffffcccccccc nodeState592)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group592_8 : verifiedNodes 0xffffffffcccccccc target 7 group592_8States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 29 [2113], .cut 65 [1061], .cut 116 [1061], .cut 24 [2117, 1094], .cut 26 [2117, 1094], .cut 27 [2117, 1094]] (by decide +kernel)

def nodeState609 : Position := ([0xc0c0c0c0, 0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xa0a0a0a08080808, 0xf0f0f0f0c0c0c0c, 0x33333333cccccccc, 0x5555555544444444], 723401728347080712, 1085102592520621068, 6148914690950186052, 2)

def group609_0States : List Position := (readCodes 5 0x341241141041140).map (stepNumber 0xffffffffcccccccc nodeState609)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group609_0 : verifiedNodes 0xffffffffcccccccc target 6 group609_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 26 [1093, 1094], .cut 12 [1061], .cut 36 [2117, 1094], .cut 26 [2117, 1094], .cut 36 [2117, 1094]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound609 : excluded 0xffffffffcccccccc target 7 nodeState609 :=
  joinSelected (ps := (group609_0States ++ [])) (codes := (readCodes 24 0x1c78231c786482669c8648238648238667974dc4dc79778f2dc2dc78f000000000000000)) (by decide) (by decide) (by decide +kernel) (verified_append group609_0 (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro))

def nodeState610 : Position := ([0xc0c0c0c0, 0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x33333333cccccccc, 0x5050505040404040, 0x5555555544444444], 5787213826776645696, 1085102592520621068, 6148914690950186052, 3)

def group610_0States : List Position := (readCodes 8 0x361261161061360260160060).map (stepNumber 0xffffffffcccccccc nodeState610)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group610_0 : verifiedNodes 0xffffffffcccccccc target 6 group610_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 26 [5, 1094], .cut 36 [1061], .cut 36 [2112, 1094], .cut 36 [1061, 1126], .cut 12 [5, 1094], .cut 65 [1061], .cut 12 [2053, 1094], .cut 72 [2117, 1094]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound610 : excluded 0xffffffffcccccccc target 7 nodeState610 :=
  joinSelected (ps := (group610_0States ++ [])) (codes := (readCodes 26 0x1c769c82369c863823927927823bab4dc7977974dc1d878f78f1d8000000000000000000000000)) (by decide) (by decide) (by decide +kernel) (verified_append group610_0 (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro))

def group592_9States : List Position := (readCodes 4 0xf65e65d65c65).map (stepNumber 0xffffffffcccccccc nodeState592)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group592_9 : verifiedNodes 0xffffffffcccccccc target 7 group592_9States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 29 [2113], .cut 36 [2117, 1094], .cut 29 [2113], .cut 28 [1061]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound592 : excluded 0xffffffffcccccccc target 8 nodeState592 :=
  joinSelected (ps := (group592_0States ++ ([nodeState593] ++ ([nodeState596] ++ (group592_1States ++ ([nodeState598] ++ ([nodeState599] ++ (group592_2States ++ ([nodeState600] ++ (group592_3States ++ ([nodeState602] ++ (group592_4States ++ ([nodeState604] ++ (group592_5States ++ ([nodeState605] ++ (group592_6States ++ ([nodeState606] ++ (group592_7States ++ ([nodeState608] ++ (group592_8States ++ ([nodeState609] ++ ([nodeState610] ++ (group592_9States ++ []))))))))))))))))))))))) (codes := (readCodes 184 0x8641c71c7000823bb08230008231c71c7000864bb086300086669c69c000bab1c71c7000bab69c69c0008661c71c7000bab823823000866927866000866823823000bab9279230004dc1c71c70007973cf3c70007971c71c70004dc3cf1cf000ba7823823000797a2b797000797823797000ba7a2ba230007978667970004dcbab4dc0004dc8664dc000797bab7970001d81c71c700078f69c78f00078f1c71c70001d869c1d700000082382300078fc3378f00078f82378f000000c33c2300078f86678f0002dcc762dc0002dc8662dc00078fc7678f00078fba77870001d87977870001d8ba71d800078f79778f0000001c71c70000009269260000001c71c7000000926e1c0000000000a3000000000000)) (by decide) (by decide) (by decide +kernel) (verified_append group592_0 (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState593] from ⟨nodeBound593, True.intro⟩) (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState596] from ⟨nodeBound596, True.intro⟩) (verified_append group592_1 (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState598] from ⟨nodeBound598, True.intro⟩) (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState599] from ⟨nodeBound599, True.intro⟩) (verified_append group592_2 (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState600] from ⟨nodeBound600, True.intro⟩) (verified_append group592_3 (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState602] from ⟨nodeBound602, True.intro⟩) (verified_append group592_4 (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState604] from ⟨nodeBound604, True.intro⟩) (verified_append group592_5 (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState605] from ⟨nodeBound605, True.intro⟩) (verified_append group592_6 (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState606] from ⟨nodeBound606, True.intro⟩) (verified_append group592_7 (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState608] from ⟨nodeBound608, True.intro⟩) (verified_append group592_8 (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState609] from ⟨nodeBound609, True.intro⟩) (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState610] from ⟨nodeBound610, True.intro⟩) (verified_append group592_9 (show verifiedNodes 0xffffffffcccccccc target 7 [] from True.intro)))))))))))))))))))))))

end Rowsffffffffcccccccch11

end SixInput128114
