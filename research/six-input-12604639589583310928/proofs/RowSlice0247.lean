import RowSlice0246

namespace SixInput128114
open SynthesisBounds TableRestriction

namespace Rowsffffffffcccccccch11
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound69 : excluded 0xffffffffcccccccc target 7 nodeState69 :=
  joinSelected (ps := (group69_0States ++ ([nodeState70] ++ (group69_1States ++ [])))) (codes := (readCodes 29 0x8647a08237a00007a00001c78238648238640000870000870007970000007972dc0000002dc0e40a30a30e4)) (by decide) (by decide) (by decide +kernel) (verified_append group69_0 (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState70] from ⟨nodeBound70, True.intro⟩) (verified_append group69_1 (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro))))

def group2_14States : List Position := (readCodes 3 0xa64d64964).map (stepNumber 0xffffffffcccccccc nodeState2)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group2_14 : verifiedNodes 0xffffffffcccccccc target 7 group2_14States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 27 [], .cut 27 [133, 1120], .cut 27 []] (by decide +kernel)

def nodeState72 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xa0a0a0a08088888, 0xf0f0f0f0c0c0c0c, 0xf0f0f0f0c0ccccc, 0x3333333300000000, 0x5555555544444444], 723401728347113608, 1085102592520670412, 6148914690950186052, 2)

def group72_0States : List Position := (readCodes 6 0x375353343143331031).map (stepNumber 0xffffffffcccccccc nodeState72)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group72_0 : verifiedNodes 0xffffffffcccccccc target 6 group72_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 2 [2052, 1125], .cut 6 [2050, 166, 1152], .cut 27 [133, 1120], .cut 1 [2, 166, 1152], .cut 33 [2], .cut 27 [133, 1120]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound72 : excluded 0xffffffffcccccccc target 7 nodeState72 :=
  joinSelected (ps := (group72_0States ++ [])) (codes := (readCodes 27 0x8647a08237a00001c78648238648230000000870000877974dc4dc7970002dc2dc0000a30e40e40a3)) (by decide) (by decide) (by decide +kernel) (verified_append group72_0 (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro))

def group2_15States : List Position := (readCodes 1 0xb64).map (stepNumber 0xffffffffcccccccc nodeState2)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group2_15 : verifiedNodes 0xffffffffcccccccc target 7 group2_15States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 33 [3074]] (by decide +kernel)

def nodeState73 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0xf0f0f0f0c0ccccc, 0x3333333300000000, 0x5050505040400000, 0x5555555544444444], 5787213826776629248, 1085102592520670412, 6148914690950186052, 3)

def group73_0States : List Position := (readCodes 6 0x164163261161260160).map (stepNumber 0xffffffffcccccccc nodeState73)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group73_0 : verifiedNodes 0xffffffffcccccccc target 6 group73_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 65 [2178], .cut 34 [133, 1120], .cut 34 [133, 1120], .cut 2 [1092], .cut 5 [1026], .cut 27 []] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound73 : excluded 0xffffffffcccccccc target 7 nodeState73 :=
  joinSelected (ps := (group73_0States ++ [])) (codes := (readCodes 23 0x7a08241c78231c78239279278230000004dc7977974dc2dc0000002dc0a30000000a3)) (by decide) (by decide) (by decide +kernel) (verified_append group73_0 (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro))

def group2_16States : List Position := (readCodes 4 0xf65e65d65c65).map (stepNumber 0xffffffffcccccccc nodeState2)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group2_16 : verifiedNodes 0xffffffffcccccccc target 7 group2_16States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 64 [133, 1120], .cut 66 [133, 1120], .cut 64 [133, 1120], .cut 64 [133, 1120]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound2 : excluded 0xffffffffcccccccc target 8 nodeState2 :=
  joinSelected (ps := (group2_0States ++ ([nodeState3] ++ ([nodeState14] ++ ([nodeState17] ++ ([nodeState20] ++ (group2_1States ++ ([nodeState21] ++ ([nodeState24] ++ ([nodeState25] ++ (group2_2States ++ ([nodeState30] ++ (group2_3States ++ ([nodeState32] ++ (group2_4States ++ (group2_5States ++ ([nodeState41] ++ (group2_6States ++ ([nodeState43] ++ (group2_7States ++ ([nodeState45] ++ (group2_8States ++ ([nodeState46] ++ (group2_9States ++ ([nodeState48] ++ (group2_10States ++ ([nodeState49] ++ (group2_11States ++ ([nodeState52] ++ (group2_12States ++ ([nodeState54] ++ ([nodeState66] ++ (group2_13States ++ ([nodeState69] ++ (group2_14States ++ ([nodeState72] ++ (group2_15States ++ ([nodeState73] ++ (group2_16States ++ []))))))))))))))))))))))))))))))))))))))) (codes := (readCodes 312 0x8649268240008231c71c70008239268230008641c71c70000001c71c70000007a07a00000001c71c70000007a07a000000082382300000092792700000082382300000092792700000069c69c0000871c708700008769c0870000001c70c70000878230870000009279270000008238230000879270870000000004970004dc1c71c70007973cf3c70007971c71c70004dc3cf1cf000797823797000c7aa2b82b000c7a823823000797a2b7970007970007970004dc0004dc0004dc0004dc0007970007970007970870870004dc28f08f0004dc08708700079728f2870002dc1c71c700000069c29c0000001c71c70002dc69c2dc0002dc8232dc000a7ac33833000a7a8238230002dcc332dc00000000078f0002dc00078f0002dc0002dc0000000000000000000870870002dc0002dc0002dc0870870000000004870002dcba70dc000000797797000000ba7ba70002dc7977970000e41c71c70000a39260a30000a31c71c70000e4926fa0000000000d17000000000b8f0000a3000b8f0000a30000a30000000000000000000870870000a30000a30000a30870870000000001e40002ab7977970000a3ba7f970000a37977970002abba72a30004b32dc2dc0000a3a7a0a30000a32dc2dc0004b3a7a4a3)) (by decide) (by decide) (by decide +kernel) (verified_append group2_0 (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState3] from ⟨nodeBound3, True.intro⟩) (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState14] from ⟨nodeBound14, True.intro⟩) (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState17] from ⟨nodeBound17, True.intro⟩) (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState20] from ⟨nodeBound20, True.intro⟩) (verified_append group2_1 (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState21] from ⟨nodeBound21, True.intro⟩) (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState24] from ⟨nodeBound24, True.intro⟩) (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState25] from ⟨nodeBound25, True.intro⟩) (verified_append group2_2 (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState30] from ⟨nodeBound30, True.intro⟩) (verified_append group2_3 (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState32] from ⟨nodeBound32, True.intro⟩) (verified_append group2_4 (verified_append group2_5 (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState41] from ⟨nodeBound41, True.intro⟩) (verified_append group2_6 (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState43] from ⟨nodeBound43, True.intro⟩) (verified_append group2_7 (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState45] from ⟨nodeBound45, True.intro⟩) (verified_append group2_8 (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState46] from ⟨nodeBound46, True.intro⟩) (verified_append group2_9 (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState48] from ⟨nodeBound48, True.intro⟩) (verified_append group2_10 (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState49] from ⟨nodeBound49, True.intro⟩) (verified_append group2_11 (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState52] from ⟨nodeBound52, True.intro⟩) (verified_append group2_12 (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState54] from ⟨nodeBound54, True.intro⟩) (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState66] from ⟨nodeBound66, True.intro⟩) (verified_append group2_13 (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState69] from ⟨nodeBound69, True.intro⟩) (verified_append group2_14 (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState72] from ⟨nodeBound72, True.intro⟩) (verified_append group2_15 (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState73] from ⟨nodeBound73, True.intro⟩) (verified_append group2_16 (show verifiedNodes 0xffffffffcccccccc target 7 [] from True.intro)))))))))))))))))))))))))))))))))))))))

def group1_1States : List Position := (readCodes 5 0xf40b40e40a40d40).map (stepNumber 0xffffffffcccccccc nodeState1)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group1_1 : verifiedNodes 0xffffffffcccccccc target 8 group1_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 5 [], .cut 6 [133], .cut 6 [133], .cut 6 [], .cut 6 [133]] (by decide +kernel)

def nodeState74 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x333333330000cccc, 0x5555555544444444], 3689348813882969292, 52428, 3689348813882916864, 1)

def group74_0States : List Position := (readCodes 12 0xd30c30f20e20d20c20f10710e10d10510c10).map (stepNumber 0xffffffffcccccccc nodeState74)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group74_0 : verifiedNodes 0xffffffffcccccccc target 7 group74_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 1 [133, 1088], .cut 7 [3236, 1088], .cut 7 [3236, 1088], .cut 0 [1061], .cut 2 [1060], .cut 2 [1060], .cut 8 [133, 1088], .cut 9 [133, 1088], .cut 10 [1061], .cut 11 [133, 1088], .cut 12 [133, 1088], .cut 67 [1060]] (by decide +kernel)

def nodeState75 : Position := ([0xc0c0c0c0, 0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x333333330000cccc, 0x5555555544444444], 3233857728, 3435973836, 1085102592520621068, 2)

end Rowsffffffffcccccccch11

end SixInput128114
