import RowSlice0324

namespace SixInput128114
open SynthesisBounds TableRestriction

namespace Rowsffffffffcccccccch11
def nodeState543 : Position := ([0xc0c0c0c0, 0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xa0a0a0a08080808, 0xf0f0f0f0c0c0c0c, 0x33333333c0c0c0c0, 0x5555555544444444], 723401728347080712, 1085102592520621068, 6148914690950186052, 2)

def group543_0States : List Position := (readCodes 1 0x140).map (stepNumber 0xffffffffcccccccc nodeState543)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group543_0 : verifiedNodes 0xffffffffcccccccc target 6 group543_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 17 [1058]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound543 : excluded 0xffffffffcccccccc target 7 nodeState543 :=
  joinSelected (ps := (group543_0States ++ [])) (codes := (readCodes 24 0x1c78231c786482669c8648238648238667974dc4dc79778f2dc2dc78f0a30e40e40a3000)) (by decide) (by decide) (by decide +kernel) (verified_append group543_0 (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro))

def nodeState544 : Position := ([0xc0c0c0c0, 0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x33333333c0c0c0c0, 0x5050505040404040, 0x5555555544444444], 5787213826776645696, 1085102592520621068, 6148914690950186052, 3)

def group544_0States : List Position := (readCodes 6 0x261161360260160060).map (stepNumber 0xffffffffcccccccc nodeState544)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group544_0 : verifiedNodes 0xffffffffcccccccc target 6 group544_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 12 [5, 1094], .cut 36 [2117, 1088], .cut 12 [2053, 1094], .cut 72 [2117, 1088], .cut 65 [1058], .cut 12 [2053, 1094]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound544 : excluded 0xffffffffcccccccc target 7 nodeState544 :=
  joinSelected (ps := (group544_0States ++ [])) (codes := (readCodes 26 0x1c782469c82369c823927927823bab4dc7977974dc1d878f78f1d80a30000000a3000000000000)) (by decide) (by decide) (by decide +kernel) (verified_append group544_0 (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro))

def nodeState545 : Position := ([0xc0c0c0c0, 0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x1111111140404040, 0x33333333c0c0c0c0, 0x5555555544444444], 1229782939038924864, 3689348817116774592, 6148914690950186052, 0)

def group545_0States : List Position := (readCodes 6 0x251151350250150050).map (stepNumber 0xffffffffcccccccc nodeState545)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group545_0 : verifiedNodes 0xffffffffcccccccc target 6 group545_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 64 [2117, 1088, 64], .cut 64 [2117, 1088], .cut 12 [2053, 1094], .cut 1 [1, 2150, 1120], .cut 64 [2117, 1088], .cut 12 [2053, 1094]] (by decide +kernel)

def nodeState546 : Position := ([0xc0c0c0c0, 0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0x1f1f1f1f4c4c4c4c, 0x33333333c0c0c0c0, 0x5555555544444444], 2242545358738312268, 1085102592520621068, 1229782939038924864, 1)

def group546_0States : List Position := (readCodes 2 0x340140).map (stepNumber 0xffffffffcccccccc nodeState546)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group546_0 : verifiedNodes 0xffffffffcccccccc target 5 group546_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 64 [1093, 2150, 1120], .cut 64 [2117, 1088]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound546 : excluded 0xffffffffcccccccc target 6 nodeState546 :=
  joinSelected (ps := (group546_0States ++ [])) (codes := (readCodes 28 0x82469c82369c1c71c769c866823866823babba3797797a661d878f78f1d80a70a30a3866000866000866)) (by decide) (by decide) (by decide +kernel) (verified_append group546_0 (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro))

def group545_1States : List Position := (readCodes 1 0x254).map (stepNumber 0xffffffffcccccccc nodeState545)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group545_1 : verifiedNodes 0xffffffffcccccccc target 6 group545_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 64 [2117, 1088]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound545 : excluded 0xffffffffcccccccc target 7 nodeState545 :=
  joinSelected (ps := (group545_0States ++ ([nodeState546] ++ (group545_1States ++ [])))) (codes := (readCodes 25 0x86469c8631c78238660000008664dc7977974dc1d878f78f1d80a30000000a3000000000000)) (by decide) (by decide) (by decide +kernel) (verified_append group545_0 (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState546] from ⟨nodeBound546, True.intro⟩) (verified_append group545_1 (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro))))

def nodeState547 : Position := ([0xc0c0c0c0, 0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x33333333c0c0c0c0, 0x5555555544444444, 0x77777777c4c4c4c4], 8608480569028035780, 3689348817116774592, 6148914690950186052, 1)

def group547_0States : List Position := (readCodes 3 0x374074370).map (stepNumber 0xffffffffcccccccc nodeState547)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group547_0 : verifiedNodes 0xffffffffcccccccc target 6 group547_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 17 [1058], .cut 66 [2117, 35, 1121], .cut 36 [2117, 1088]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound547 : excluded 0xffffffffcccccccc target 7 nodeState547 :=
  joinSelected (ps := (group547_0States ++ [])) (codes := (readCodes 21 0x69c8641c78230008668660004dc7977974dc2dc78f78f2dc0e40a30a30e4000)) (by decide) (by decide) (by decide +kernel) (verified_append group547_0 (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro))

def nodeState548 : Position := ([0xc0c0c0c0, 0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x2222222280808080, 0x33333333c0c0c0c0, 0x5555555544444444], 2459565878077849728, 3689348817116774592, 6148914690950186052, 2)

def group548_0States : List Position := (readCodes 6 0x251151350250150050).map (stepNumber 0xffffffffcccccccc nodeState548)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group548_0 : verifiedNodes 0xffffffffcccccccc target 6 group548_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 66 [2117, 1088, 2112], .cut 64 [2117, 1088], .cut 12 [5, 1094], .cut 1 [2049, 2150, 1120], .cut 64 [2117, 1094, 1121], .cut 12 [5, 1094]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound548 : excluded 0xffffffffcccccccc target 7 nodeState548 :=
  joinSelected (ps := (group548_0States ++ [])) (codes := (readCodes 23 0x8241c7864bab866866bab797c7ac7a79778f1d81d878f0a30000000a3000000000000)) (by decide) (by decide) (by decide +kernel) (verified_append group548_0 (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro))

def group515_15States : List Position := (readCodes 1 0xf65).map (stepNumber 0xffffffffcccccccc nodeState515)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group515_15 : verifiedNodes 0xffffffffcccccccc target 7 group515_15States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 17 [1058]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound515 : excluded 0xffffffffcccccccc target 8 nodeState515 :=
  joinSelected (ps := (group515_0States ++ ([nodeState516] ++ ([nodeState519] ++ ([nodeState521] ++ ([nodeState523] ++ (group515_1States ++ ([nodeState524] ++ (group515_2States ++ ([nodeState526] ++ (group515_3States ++ ([nodeState528] ++ (group515_4States ++ ([nodeState529] ++ (group515_5States ++ ([nodeState531] ++ (group515_6States ++ ([nodeState532] ++ (group515_7States ++ ([nodeState533] ++ (group515_8States ++ ([nodeState535] ++ (group515_9States ++ ([nodeState536] ++ (group515_10States ++ ([nodeState538] ++ (group515_11States ++ ([nodeState539] ++ (group515_12States ++ ([nodeState540] ++ (group515_13States ++ ([nodeState542] ++ (group515_14States ++ ([nodeState543] ++ ([nodeState544] ++ ([nodeState545] ++ ([nodeState547] ++ ([nodeState548] ++ (group515_15States ++ []))))))))))))))))))))))))))))))))))))))) (codes := (readCodes 252 0x8641c71c700082369c69c0008231c71c700086469c69c00086669c69c000bab1c71c7000bab69c69c0008661c71c7000bab823823000866927866000866823823000bab9279230004dc1c71c70007973cf3c70007971c71c70004dc3cf1cf0004dc8234dc000797a2b7970007978237970004dca2b4dc0007978667970004dcbab4dc0004dc8664dc000797bab7970001d81c71c700078f69c78f00078f1c71c70001d869c1d70002dc8232dc00078fc3378f00078f82378f0002dcc332dc00078f86678f0002dcc762dc0002dc8662dc00078fc7678f00078fba77870001d87977870001d8ba71d800078f79778f0000e41c71c70000a39260a30000a31c71c70000e49260e30000a30000a30000008238230000000000000000000000a70000a30000a30000008668660002ab7977970000a3ba70a30000a37977970002abba72a30004b378f78f0000a3a7a0a30000a378f78f0004b3a7a4a30000001c71c700000069c69c0000001c71c700000069c69c000000000000)) (by decide) (by decide) (by decide +kernel) (verified_append group515_0 (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState516] from ⟨nodeBound516, True.intro⟩) (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState519] from ⟨nodeBound519, True.intro⟩) (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState521] from ⟨nodeBound521, True.intro⟩) (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState523] from ⟨nodeBound523, True.intro⟩) (verified_append group515_1 (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState524] from ⟨nodeBound524, True.intro⟩) (verified_append group515_2 (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState526] from ⟨nodeBound526, True.intro⟩) (verified_append group515_3 (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState528] from ⟨nodeBound528, True.intro⟩) (verified_append group515_4 (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState529] from ⟨nodeBound529, True.intro⟩) (verified_append group515_5 (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState531] from ⟨nodeBound531, True.intro⟩) (verified_append group515_6 (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState532] from ⟨nodeBound532, True.intro⟩) (verified_append group515_7 (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState533] from ⟨nodeBound533, True.intro⟩) (verified_append group515_8 (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState535] from ⟨nodeBound535, True.intro⟩) (verified_append group515_9 (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState536] from ⟨nodeBound536, True.intro⟩) (verified_append group515_10 (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState538] from ⟨nodeBound538, True.intro⟩) (verified_append group515_11 (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState539] from ⟨nodeBound539, True.intro⟩) (verified_append group515_12 (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState540] from ⟨nodeBound540, True.intro⟩) (verified_append group515_13 (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState542] from ⟨nodeBound542, True.intro⟩) (verified_append group515_14 (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState543] from ⟨nodeBound543, True.intro⟩) (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState544] from ⟨nodeBound544, True.intro⟩) (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState545] from ⟨nodeBound545, True.intro⟩) (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState547] from ⟨nodeBound547, True.intro⟩) (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState548] from ⟨nodeBound548, True.intro⟩) (verified_append group515_15 (show verifiedNodes 0xffffffffcccccccc target 7 [] from True.intro)))))))))))))))))))))))))))))))))))))))

end Rowsffffffffcccccccch11

end SixInput128114
