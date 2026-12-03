import RowSlice0323

namespace SixInput128114
open SynthesisBounds TableRestriction

namespace Rowsffffffffcccccccch11
def group515_9States : List Position := (readCodes 1 0xe43).map (stepNumber 0xffffffffcccccccc nodeState515)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group515_9 : verifiedNodes 0xffffffffcccccccc target 7 group515_9States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 8 [2117, 1088]] (by decide +kernel)

def nodeState536 : Position := ([0xc0c0c0c0, 0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf000f000c000c00, 0xf0f0f0f0c0c0c0c, 0x33333333c0c0c0c0, 0x5555555544444444], 1080880403444665344, 71777214291247308, 1085102592520621068, 3)

def nodeState537 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf000f00ccc0ccc0, 0xf0f0f0f0c0c0c0c, 0x33333333c0c0c0c0, 0x5555555544444444], 1080880406678523072, 3233857728, 1080880403444665344, 1)

def group537_0States : List Position := (readCodes 4 0x143331031150).map (stepNumber 0xffffffffcccccccc nodeState537)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group537_0 : verifiedNodes 0xffffffffcccccccc target 5 group537_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 1 [2117, 3172, 1025, 1160], .cut 6 [133, 2150, 1120], .cut 13 [1124, 102, 1120], .cut 1 [1093, 2150, 1120]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound537 : excluded 0xffffffffcccccccc target 6 nodeState537 :=
  joinSelected (ps := (group537_0States ++ [])) (codes := (readCodes 84 0x1c769c1c769c69c1c769c1c782386628f28f1c79261c7926a2b823a2b823bab8660008661c73c71c71cf823797797b27797ba3866797ba77977974dc1c778f1c71d72dc78f78f2dc78f2dc2dc78f00078f78f0007877871d878f1c70a31c70e30a38230000a30a70a3a0fa0f9079072ab0a37970a3797ba778f0a378f4a3)) (by decide) (by decide) (by decide +kernel) (verified_append group537_0 (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound536 : excluded 0xffffffffcccccccc target 7 nodeState536 :=
  joinSelected (ps := ([nodeState537] ++ [])) (codes := (readCodes 39 0x1c769c1c769c69c1c769c1c782386682392369c1c769c1c7a2b823a2b823bab1c73c71c71cf823797797b274dc78f2dc2dc78f0a32ab2ab0a3000)) (by decide) (by decide) (by decide +kernel) (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState537] from ⟨nodeBound537, True.intro⟩) (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro))

def group515_10States : List Position := (readCodes 1 0xc53).map (stepNumber 0xffffffffcccccccc nodeState515)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group515_10 : verifiedNodes 0xffffffffcccccccc target 7 group515_10States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 81 [2117, 1088]] (by decide +kernel)

def nodeState538 : Position := ([0xc0c0c0c0, 0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x33333333c0c0c0c0, 0x33ff33ffc0ccc0cc, 0x5555555544444444], 3746770588539863244, 71777214291247308, 3689348817116774592, 1)

def group538_0States : List Position := (readCodes 1 0x360).map (stepNumber 0xffffffffcccccccc nodeState538)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group538_0 : verifiedNodes 0xffffffffcccccccc target 6 group538_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 8 [2117, 1088]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound538 : excluded 0xffffffffcccccccc target 7 nodeState538 :=
  joinSelected (ps := (group538_0States ++ [])) (codes := (readCodes 37 0x1c769c1c769c1c769c1c769ca2b69c1c769c1c7bab866866bab8238668239231c73c71c71cf4dc8237972dc78f78f2dc2ab0a30a32ab000)) (by decide) (by decide) (by decide +kernel) (verified_append group538_0 (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro))

def group515_11States : List Position := (readCodes 1 0xe53).map (stepNumber 0xffffffffcccccccc nodeState515)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group515_11 : verifiedNodes 0xffffffffcccccccc target 7 group515_11States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 8 [2117, 1088]] (by decide +kernel)

def nodeState539 : Position := ([0xc0c0c0c0, 0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x33003300c000c000, 0x33333333c0c0c0c0, 0x5555555544444444], 3674993374248615936, 71777214291247308, 3689348817116774592, 3)

def group539_0States : List Position := (readCodes 6 0x251151350250150050).map (stepNumber 0xffffffffcccccccc nodeState539)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group539_0 : verifiedNodes 0xffffffffcccccccc target 6 group539_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 1 [2117, 1088, 3077], .cut 1 [2117, 1088], .cut 8 [2117, 1088], .cut 1 [2117, 1088], .cut 1 [2117, 1088], .cut 12 [101, 1094]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound539 : excluded 0xffffffffcccccccc target 7 nodeState539 :=
  joinSelected (ps := (group539_0States ++ [])) (codes := (readCodes 38 0x1c769c1c769c3cf1c73cf1c7a2b69c1c769c1c7823866823923866a6ea6e8661c73cf1c73cf7971d878f78f1d80a30000000a3000000000000)) (by decide) (by decide) (by decide +kernel) (verified_append group539_0 (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro))

def group515_12States : List Position := (readCodes 1 0xc63).map (stepNumber 0xffffffffcccccccc nodeState515)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group515_12 : verifiedNodes 0xffffffffcccccccc target 7 group515_12States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 41 [2117, 1088]] (by decide +kernel)

def nodeState540 : Position := ([0xc0c0c0c0, 0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x33333333c0c0c0c0, 0x5555555544444444, 0x55ff55ff44cc44cc], 6196766167144350924, 71777214291247308, 6148914690950186052, 1)

def group540_0States : List Position := (readCodes 3 0x270170070).map (stepNumber 0xffffffffcccccccc nodeState540)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group540_0 : verifiedNodes 0xffffffffcccccccc target 6 group540_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 27 [2117, 1088], .cut 46 [2117, 1088], .cut 27 [2117, 1088]] (by decide +kernel)

def nodeState541 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x33333333c0c0c0c0, 0x5555555544444444, 0x55ff55ff040c040c], 6196766166058009612, 3233857728, 6196766167144350924, 3)

def group541_0States : List Position := (readCodes 2 0x261161).map (stepNumber 0xffffffffcccccccc nodeState541)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group541_0 : verifiedNodes 0xffffffffcccccccc target 5 group541_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 108 [2117, 1088], .cut 14 [2117, 1088]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound541 : excluded 0xffffffffcccccccc target 6 nodeState541 :=
  joinSelected (ps := (group541_0States ++ [])) (codes := (readCodes 84 0x1c769c9261c7a6c823823a6c1c78231c7863a6e866866a6e8261c7bab1c78238668239237974dcba77971c73c71c71cf823797797a23797ba386679778f00000078f1c778f1c71d72dc78f78f2dc78f2dc2dc78f7877871d878f2ec0a39079071c70a31c70e30a38233ee0a30a70a30a38667970a37972a378f0a378f4a3)) (by decide) (by decide) (by decide +kernel) (verified_append group541_0 (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound540 : excluded 0xffffffffcccccccc target 7 nodeState540 :=
  joinSelected (ps := (group540_0States ++ ([nodeState541] ++ []))) (codes := (readCodes 36 0x3cfa6c823823a6c1c78231c7863a6e866866a6e8261c7bab1c78238668239234dc1c77972dc78f78f2dc2ec0a30a32ec000000000000)) (by decide) (by decide) (by decide +kernel) (verified_append group540_0 (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState541] from ⟨nodeBound541, True.intro⟩) (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro)))

def group515_13States : List Position := (readCodes 1 0xe63).map (stepNumber 0xffffffffcccccccc nodeState515)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group515_13 : verifiedNodes 0xffffffffcccccccc target 7 group515_13States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 56 [2117, 1088]] (by decide +kernel)

def nodeState542 : Position := ([0xc0c0c0c0, 0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x33333333c0c0c0c0, 0x5500550044004400, 0x5555555544444444], 6124988952853103616, 71777214291247308, 6148914690950186052, 3)

def group542_0States : List Position := (readCodes 4 0x360260160060).map (stepNumber 0xffffffffcccccccc nodeState542)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group542_0 : verifiedNodes 0xffffffffcccccccc target 6 group542_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 69 [2117, 1088], .cut 17 [1058], .cut 112 [2117, 1088], .cut 68 [2117, 1088]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound542 : excluded 0xffffffffcccccccc target 7 nodeState542 :=
  joinSelected (ps := (group542_0States ++ [])) (codes := (readCodes 34 0x3cf1c78231c7863823a2ba2b8238261c7bab1c7866babbab8668238668239237971d878f78f1d80a32ab2ab0a3000000000000)) (by decide) (by decide) (by decide +kernel) (verified_append group542_0 (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro))

def group515_14States : List Position := (readCodes 6 0xd64c64f54e54d54c54).map (stepNumber 0xffffffffcccccccc nodeState515)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group515_14 : verifiedNodes 0xffffffffcccccccc target 7 group515_14States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 24 [2117, 1088], .cut 65 [1058], .cut 25 [2117, 1088], .cut 24 [2117, 1088], .cut 26 [2117, 1088], .cut 27 [2117, 1088]] (by decide +kernel)

end Rowsffffffffcccccccch11

end SixInput128114
