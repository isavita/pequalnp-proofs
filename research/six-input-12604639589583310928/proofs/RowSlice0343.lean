import RowSlice0342

namespace SixInput128114
open SynthesisBounds TableRestriction

namespace Rowsffffffffcccccccch11
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound642 : excluded 0xffffffffcccccccc target 7 nodeState642 :=
  joinSelected (ps := (group642_0States ++ [])) (codes := (readCodes 72 0x8641c71c78233cf3cf8231c71c78643cf3cf927000923823866823823000823927866866c7a8237974dca2b7974dc8234dcc7aa2b82b78f82378f1d8c331d81d88231d878fc3378f0000000000a38230a30a30000a3000823823000000000000823823000000000000823823)) (by decide) (by decide) (by decide +kernel) (verified_append group642_0 (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro))

def group641_2States : List Position := (readCodes 7 0xb75a75975875b65a65665).map (stepNumber 0xffffffffcccccccc nodeState641)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group641_2 : verifiedNodes 0xffffffffcccccccc target 7 group641_2States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 55 [69], .cut 16 [2084, 1091], .cut 1 [2117], .cut 79 [2117], .cut 27 [2117], .cut 27 [2117], .cut 55 [69]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound641 : excluded 0xffffffffcccccccc target 8 nodeState641 :=
  joinSelected (ps := (group641_0States ++ (group641_1States ++ ([nodeState642] ++ (group641_2States ++ []))))) (codes := (readCodes 132 0x8649268248231c71c78239268238641c71c70001c71c70003cf3cf0001c71c70003cf3cf00082382300000000000082382300000000086669c69c0001c71c700069c69c8661c71c7000823823866927866866823823000927923000000bab4dc1c71c70003cf3cf0001c71c74dc3cf3cf4dc8234dcc7aa2b82bc7a8238234dca2b4dc0000007970008668664dc0004dc78f00078f1d80001d81d80001d878f00078f0000000000a30000a30a30000a3000000000000000000000000000000000000000000000)) (by decide) (by decide) (by decide +kernel) (verified_append group641_0 (verified_append group641_1 (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState642] from ⟨nodeBound642, True.intro⟩) (verified_append group641_2 (show verifiedNodes 0xffffffffcccccccc target 7 [] from True.intro)))))

def group401_12States : List Position := (readCodes 1 0xe43).map (stepNumber 0xffffffffcccccccc nodeState401)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group401_12 : verifiedNodes 0xffffffffcccccccc target 8 group401_12States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 8 [2117]] (by decide +kernel)

def nodeState643 : Position := ([0xc0c0c0c0, 0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf000f000c000c00, 0xf0f0f0f0c0c0c0c, 0x3333333300000000, 0x5555555544444444], 1080880403444665344, 71777214291247308, 1085102592520621068, 3)

def group643_0States : List Position := (readCodes 1 0x140).map (stepNumber 0xffffffffcccccccc nodeState643)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group643_0 : verifiedNodes 0xffffffffcccccccc target 7 group643_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 50 [1093]] (by decide +kernel)

def nodeState644 : Position := ([0xc0c0c0c0, 0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf000f00ccc0ccc0, 0xf0f0f0f0c0c0c0c, 0x3333333300000000, 0x5555555544444444], 1080880406678523072, 3233857728, 1080880403444665344, 1)

def group644_0States : List Position := (readCodes 1 0x340).map (stepNumber 0xffffffffcccccccc nodeState644)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group644_0 : verifiedNodes 0xffffffffcccccccc target 6 group644_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 1 [3139]] (by decide +kernel)

def nodeState645 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf000f00ccc0ccc0, 0xf0f0f0f0c0c0c0c, 0x33333333c0c0c0c0, 0x5555555544444444], 3689348817116774592, 3233857728, 3689348813882916864, 1)

def group645_0States : List Position := (readCodes 4 0x143331031150).map (stepNumber 0xffffffffcccccccc nodeState645)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group645_0 : verifiedNodes 0xffffffffcccccccc target 5 group645_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 1 [2117, 3172, 1025, 1160], .cut 6 [133, 2150, 1120], .cut 13 [1124, 102, 1120], .cut 1 [1093, 2150, 1120]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound645 : excluded 0xffffffffcccccccc target 6 nodeState645 :=
  joinSelected (ps := (group645_0States ++ [])) (codes := (readCodes 84 0x1c769c1c769c69c1c769c1c782386628f28f1c79261c7926a2b823a2b823bab8660008661c73c71c71cf823797797b27797ba3866797ba77977974dc1c778f1c71d72dc78f78f2dc78f2dc2dc78f00078f78f0007877871d878f1c70a31c70e30a38230000a30a70a3a0fa0f9079072ab0a37970a3797ba778f0a378f4a3)) (by decide) (by decide) (by decide +kernel) (verified_append group645_0 (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro))

def nodeState646 : Position := ([0xc0c0c0c0, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf000f00ccc0ccc0, 0xf0f0f0f0c0c0c0c, 0x33333333cccccccc, 0x5555555544444444], 3689348817318890700, 3435973836, 3689348813882916864, 1)

def group646_0States : List Position := (readCodes 4 0x143331031350).map (stepNumber 0xffffffffcccccccc nodeState646)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group646_0 : verifiedNodes 0xffffffffcccccccc target 5 group646_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 12 [3139, 1030], .cut 6 [2117, 166, 1127], .cut 13 [69, 1157, 1127], .cut 1 [2117, 1126, 1127]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound646 : excluded 0xffffffffcccccccc target 6 nodeState646 :=
  joinSelected (ps := (group646_0States ++ [])) (codes := (readCodes 60 0x1c70a31c70e369c1c769c1c70a30e60a39231c79261c79262ab0a32ab0a3bab0000e61c73c71c71cf0a3797797b27797ba30e6797ba77977974dc1c778f1c71d70a378f78f4a378f2dc2dc78f00078f78f0007877871d878f000)) (by decide) (by decide) (by decide +kernel) (verified_append group646_0 (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro))

def group644_1States : List Position := (readCodes 3 0x154342042).map (stepNumber 0xffffffffcccccccc nodeState644)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group644_1 : verifiedNodes 0xffffffffcccccccc target 6 group644_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 6 [2117, 166], .cut 13 [69, 1157], .cut 1 [2117, 1126]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound644 : excluded 0xffffffffcccccccc target 7 nodeState644 :=
  joinSelected (ps := (group644_0States ++ ([nodeState645] ++ ([nodeState646] ++ (group644_1States ++ []))))) (codes := (readCodes 86 0x8241c78231c769c1c769c1c78238668239231c79261c7926a2b823a2b823bab0008661c73c71c71cf797a2b823797797ba3866797ba77977974dc1c778f1c71d778f83382378f78f2dc2dc78f00078f78f0007877871d878f1c70a31c70e30000a70a38660a32ab2ab0a37970a3797ba778f0a378f4a31c769c1c769c00028f000)) (by decide) (by decide) (by decide +kernel) (verified_append group644_0 (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState645] from ⟨nodeBound645, True.intro⟩) (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState646] from ⟨nodeBound646, True.intro⟩) (verified_append group644_1 (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro)))))

def group643_1States : List Position := (readCodes 25 0xb74a74974874b64a64964864b54754b73873a63963943543742642542442741641541441940).map (stepNumber 0xffffffffcccccccc nodeState643)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group643_1 : verifiedNodes 0xffffffffcccccccc target 7 group643_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 50 [1093], .cut 12 [], .cut 9 [2117], .cut 8 [2117], .cut 12 [3139], .cut 3 [2117, 101], .cut 103 [69], .cut 3 [2117, 2149], .cut 6 [2117, 3172], .cut 1 [2117, 1124], .cut 38 [2117], .cut 1 [2117, 3172], .cut 40 [2117, 3172], .cut 41 [2117, 3172], .cut 77 [2117], .cut 50 [2117], .cut 1 [2117, 100], .cut 1 [2117], .cut 16 [2084, 3139], .cut 1 [2117, 3172], .cut 1 [2117], .cut 26 [2117], .cut 104 [2117], .cut 46 [2117], .cut 26 [2117]] (by decide +kernel)

def group643_2States : List Position := (readCodes 4 0xa75975b65865).map (stepNumber 0xffffffffcccccccc nodeState643)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group643_2 : verifiedNodes 0xffffffffcccccccc target 7 group643_2States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 24 [2117, 3172], .cut 24 [2117, 3172], .cut 27 [2117, 3172], .cut 99 [2117]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound643 : excluded 0xffffffffcccccccc target 8 nodeState643 :=
  joinSelected (ps := (group643_0States ++ ([nodeState644] ++ (group643_1States ++ (group643_2States ++ []))))) (codes := (readCodes 117 0x8649268248231c71c78239268238641c71c786669c69c0001c71c700069c69c8661c71c700082382386692786686682382300092792300069c69c0001c71c700069c69c0001c71c7000a2ba2b000823823000a2ba2b000823823000000bab0001c71c77973cf3c77971c71c70003cf1cf797823797000a2ba2b000823823797a2b7970000004dc78f00078f2dc0002dc2dc0002dc78f00078f0a30000a32ab0002ab2ab0002ab0a30000a3000000000)) (by decide) (by decide) (by decide +kernel) (verified_append group643_0 (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState644] from ⟨nodeBound644, True.intro⟩) (verified_append group643_1 (verified_append group643_2 (show verifiedNodes 0xffffffffcccccccc target 7 [] from True.intro)))))

def group401_13States : List Position := (readCodes 5 0xc63f53e53d53c53).map (stepNumber 0xffffffffcccccccc nodeState401)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group401_13 : verifiedNodes 0xffffffffcccccccc target 8 group401_13States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 1 [2117], .cut 1 [2117], .cut 40 [2117], .cut 1 [2117], .cut 41 [2117]] (by decide +kernel)

def nodeState647 : Position := ([0xc0c0c0c0, 0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x3333333300000000, 0x5555555544444444, 0x55ff55ff44cc44cc], 6196766167144350924, 71777214291247308, 6148914690950186052, 1)

end Rowsffffffffcccccccch11

end SixInput128114
