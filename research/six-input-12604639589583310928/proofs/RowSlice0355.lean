import RowSlice0354

namespace SixInput128114
open SynthesisBounds TableRestriction

namespace Rowsffffffffcccccccch11
def group700_1States : List Position := (readCodes 2 0x341041).map (stepNumber 0xffffffffcccccccc nodeState700)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group700_1 : verifiedNodes 0xffffffffcccccccc target 6 group700_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 0 [5, 1094], .cut 7 [5, 1094]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound700 : excluded 0xffffffffcccccccc target 7 nodeState700 :=
  joinSelected (ps := (group700_0States ++ ([nodeState701] ++ (group700_1States ++ [])))) (codes := (readCodes 60 0x8248238238634d80870874d8823087087923926e3a926e3a823e3b823e3b087fbb087fbb926ba7926b2682382b823a2308708f0872877971d89369261d88231d81d8c2308709708748778fba71d80001e61e6000000000000000)) (by decide) (by decide) (by decide +kernel) (verified_append group700_0 (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState701] from ⟨nodeBound701, True.intro⟩) (verified_append group700_1 (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro))))

def group690_3States : List Position := (readCodes 17 0xc43f62e62d62c62f52b52e52d52c52852f42e42d42c42f32e32).map (stepNumber 0xffffffffcccccccc nodeState690)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group690_3 : verifiedNodes 0xffffffffcccccccc target 7 group690_3States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 3 [5, 1094], .cut 3 [5, 1094], .cut 6 [5, 1094], .cut 13 [5, 1094], .cut 6 [5, 1094], .cut 6 [5, 1094], .cut 29 [1], .cut 29 [1], .cut 7 [5, 1094], .cut 2 [5, 1094], .cut 29 [1], .cut 29 [1], .cut 33 [5, 1094], .cut 73 [1061], .cut 15 [5, 1094], .cut 34 [5, 1094], .cut 50 [5, 1094]] (by decide +kernel)

def nodeState703 : Position := ([0x44444444, 0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0xfff0fff0ccc0ccc, 0x33333333cccccccc, 0x5555555544444444], 1152657617735912652, 71777214291247308, 1085102592520621068, 1)

def group703_0States : List Position := (readCodes 4 0x350250150050).map (stepNumber 0xffffffffcccccccc nodeState703)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group703_0 : verifiedNodes 0xffffffffcccccccc target 6 group703_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 51 [1061], .cut 55 [1061], .cut 69 [1061], .cut 78 [1061]] (by decide +kernel)

def nodeState704 : Position := ([0x44444444, 0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0x33303330ccc0ccc, 0xf0f0f0f0c0c0c0c, 0x5555555544444444], 230531523718941900, 1152657617735912652, 3689348817318890700, 0)

def group704_0States : List Position := (readCodes 2 0x340140).map (stepNumber 0xffffffffcccccccc nodeState704)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group704_0 : verifiedNodes 0xffffffffcccccccc target 5 group704_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 185 [1061], .cut 38 [35]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound704 : excluded 0xffffffffcccccccc target 6 nodeState704 :=
  joinSelected (ps := (group704_0States ++ [])) (codes := (readCodes 24 0x82482382386308728f0879237977974dca2378f1d81d878f0e48231e6823000823000823)) (by decide) (by decide) (by decide +kernel) (verified_append group704_0 (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro))

def group703_1States : List Position := (readCodes 1 0x265).map (stepNumber 0xffffffffcccccccc nodeState703)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group703_1 : verifiedNodes 0xffffffffcccccccc target 6 group703_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 9 [5, 1094]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound703 : excluded 0xffffffffcccccccc target 7 nodeState703 :=
  joinSelected (ps := (group703_0States ++ ([nodeState704] ++ (group703_1States ++ [])))) (codes := (readCodes 44 0x824823823863926b2e926b2e8230008230004d80870874d882308708792328f4dcb2e9264dc8234dc4dca237970874dc78f1d81d878f3ee1e61e63ee000000000000)) (by decide) (by decide) (by decide +kernel) (verified_append group703_0 (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState704] from ⟨nodeBound704, True.intro⟩) (verified_append group703_1 (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro))))

def group690_4States : List Position := (readCodes 1 0xe43).map (stepNumber 0xffffffffcccccccc nodeState690)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group690_4 : verifiedNodes 0xffffffffcccccccc target 7 group690_4States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 8 [5, 1094]] (by decide +kernel)

def nodeState705 : Position := ([0x44444444, 0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf000f000c000c00, 0xf0f0f0f0c0c0c0c, 0x33333333cccccccc, 0x5555555544444444], 1080880403444665344, 71777214291247308, 1085102592520621068, 3)

def group705_0States : List Position := (readCodes 1 0x40).map (stepNumber 0xffffffffcccccccc nodeState705)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group705_0 : verifiedNodes 0xffffffffcccccccc target 6 group705_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 26 [1061]] (by decide +kernel)

def nodeState706 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf000f004c444c44, 0xf0f0f0f0c0c0c0c, 0x33333333cccccccc, 0x5555555544444444], 1080880404522880068, 1145324612, 1080880403444665344, 1)

def group706_0States : List Position := (readCodes 1 0x130).map (stepNumber 0xffffffffcccccccc nodeState706)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group706_0 : verifiedNodes 0xffffffffcccccccc target 5 group706_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 50 [1093, 1094]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound706 : excluded 0xffffffffcccccccc target 6 nodeState706 :=
  joinSelected (ps := (group706_0States ++ [])) (codes := (readCodes 81 0x69c82369c8634d80870872cf8230870879231c71c769c926a2b823a2b8230874d80874d849c79779769c823797797b2708708f087287ba77977974dc1d878f78f1d882378f78fc230870970874871d878f78f1d87877871d878f69c926d18d180e40870e6087a0f9079070001e67971e67973e678f1e678fa5c)) (by decide) (by decide) (by decide +kernel) (verified_append group706_0 (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro))

def group705_1States : List Position := (readCodes 4 0x241141340240).map (stepNumber 0xffffffffcccccccc nodeState705)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group705_1 : verifiedNodes 0xffffffffcccccccc target 6 group705_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 26 [5, 1094], .cut 26 [3139, 1094], .cut 9 [5, 1094], .cut 12 [5, 1094]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound705 : excluded 0xffffffffcccccccc target 7 nodeState705 :=
  joinSelected (ps := (group705_0States ++ ([nodeState706] ++ (group705_1States ++ [])))) (codes := (readCodes 42 0x8248238238634d80870874d8823087087923e3a926e3a926a2b823a2b82328f926797797b26823797797b274dc78f2dc2dc78f1e60000001e6000000000000)) (by decide) (by decide) (by decide +kernel) (verified_append group705_0 (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState706] from ⟨nodeBound706, True.intro⟩) (verified_append group705_1 (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro))))

def group690_5States : List Position := (readCodes 5 0xc63f53e53d53c53).map (stepNumber 0xffffffffcccccccc nodeState690)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group690_5 : verifiedNodes 0xffffffffcccccccc target 7 group690_5States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 81 [5, 1094], .cut 9 [5, 1094], .cut 8 [5, 1094], .cut 29 [1], .cut 41 [5, 1094]] (by decide +kernel)

def nodeState707 : Position := ([0x44444444, 0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x33333333cccccccc, 0x5555555544444444, 0x55ff55ff44cc44cc], 6196766167144350924, 71777214291247308, 6148914690950186052, 1)

def group707_0States : List Position := (readCodes 1 0x370).map (stepNumber 0xffffffffcccccccc nodeState707)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group707_0 : verifiedNodes 0xffffffffcccccccc target 6 group707_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 56 [1061, 3110]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound707 : excluded 0xffffffffcccccccc target 7 nodeState707 :=
  joinSelected (ps := (group707_0States ++ [])) (codes := (readCodes 33 0xb2ea6c823823a6c824823823863a6e087087a6e4d80870874d88230870879234dc9267972dc78f78f2dc3ee1e61e63ee000)) (by decide) (by decide) (by decide +kernel) (verified_append group707_0 (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro))

def group690_6States : List Position := (readCodes 1 0xe63).map (stepNumber 0xffffffffcccccccc nodeState690)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group690_6 : verifiedNodes 0xffffffffcccccccc target 7 group690_6States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 56 [5, 1094]] (by decide +kernel)

def nodeState708 : Position := ([0x44444444, 0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x33333333cccccccc, 0x5500550044004400, 0x5555555544444444], 6124988952853103616, 71777214291247308, 6148914690950186052, 3)

def group708_0States : List Position := (readCodes 6 0x261161360260160060).map (stepNumber 0xffffffffcccccccc nodeState708)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group708_0 : verifiedNodes 0xffffffffcccccccc target 6 group708_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 8 [5, 1094], .cut 8 [1061, 3108], .cut 8 [1061], .cut 41 [1061, 3110], .cut 9 [5, 1094], .cut 112 [1061]] (by decide +kernel)

end Rowsffffffffcccccccch11

end SixInput128114
