import RowSlice0330

namespace SixInput128114
open SynthesisBounds TableRestriction

namespace Rowsffffffffcccccccch11
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group579_0 : verifiedNodes 0xffffffffcccccccc target 5 group579_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 34 [2117, 1094]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound579 : excluded 0xffffffffcccccccc target 6 nodeState579 :=
  joinSelected (ps := (group579_0States ++ [])) (codes := (readCodes 61 0x1c769c9261c74f40a30a34f41c70a31c70e34f60e60e64f60a61c7bab1c70a30e60a3923797ba7ba77971c73c71c71cf0a37977972a37974dc4dc79778f2dc00078f1c778f1c71d70a378f78f4a378ffab0e678f7877871d878f907)) (by decide) (by decide) (by decide +kernel) (verified_append group579_0 (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro))

def group577_1States : List Position := (readCodes 8 0x662562462b61761b51651b60).map (stepNumber 0xffffffffcccccccc nodeState577)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group577_1 : verifiedNodes 0xffffffffcccccccc target 6 group577_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 45 [1061, 2150], .cut 15 [2117, 1094], .cut 34 [2117, 1094], .cut 1 [2117, 1094, 3142], .cut 34 [2117, 1094], .cut 3 [2117, 36, 1127], .cut 45 [2117, 1094], .cut 3 [2117, 2084, 1127]] (by decide +kernel)

def nodeState580 : Position := ([0xc0c0c0c0, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x33333333cccccccc, 0x5500ff004400cc00, 0x5555555544444444], 6125175869829860352, 71777214291247308, 6149102338071383244, 3)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound580 : excluded 0xffffffffcccccccc target 6 nodeState580 :=
  joinSelected (ps := []) (codes := (readCodes 33 0x3cf1c73cf1c71c70a31c70e30a32ab2ab0a30a61c7bab1c70e6babbab0e60a30e60a39237971d878f78f1d8907b0fb0f907)) (by decide) (by decide) (by decide +kernel) (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro)

def group577_2States : List Position := (readCodes 1 0x553).map (stepNumber 0xffffffffcccccccc nodeState577)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group577_2 : verifiedNodes 0xffffffffcccccccc target 6 group577_2States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 27 [2117, 1094, 3142]] (by decide +kernel)

def nodeState581 : Position := ([0xc0c0c0c0, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x33333333cccccccc, 0x5050505040404040, 0x5555ffff4444cccc], 5787213826776645696, 1085102592520621068, 6148914690950186052, 3)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound581 : excluded 0xffffffffcccccccc target 6 nodeState581 :=
  joinSelected (ps := []) (codes := (readCodes 26 0x7a069c0a369c4f31c79271c70a369c0a669c4f6bab1c73c71c71cf1c778f1c71d71c79071c71e6)) (by decide) (by decide) (by decide +kernel) (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro)

def group577_3States : List Position := (readCodes 10 0xb65765764664564464763663563463).map (stepNumber 0xffffffffcccccccc nodeState577)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group577_3 : verifiedNodes 0xffffffffcccccccc target 6 group577_3States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 6 [2117, 35, 1127], .cut 27 [2117, 1094], .cut 6 [2117, 2083, 1127], .cut 27 [2117, 1094], .cut 29 [2113, 1061], .cut 36 [2117, 1094], .cut 45 [2117, 1094], .cut 36 [2117, 1094], .cut 1 [2117, 2085, 1127], .cut 15 [2117, 1094]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound577 : excluded 0xffffffffcccccccc target 7 nodeState577 :=
  joinSelected (ps := (group577_0States ++ ([nodeState578] ++ ([nodeState579] ++ (group577_1States ++ ([nodeState580] ++ (group577_2States ++ ([nodeState581] ++ (group577_3States ++ []))))))))) (codes := (readCodes 132 0x69c4f40004f40a30000a30a30000a34f40004f40e41c71c70a3bb00a30a31c71c70e4bb00e34f60004f60e60000e60e60000e64f60004f60e60000a6bab1c71c7bab000bab0e61c71c7bab0a30a30e69270e60e60a30a3bab9279234dc0004dc7970007977970007974dc0004dc4dc1c71c77973cf3c77971c71c74dc3cf1cfba70a30a37972ab7977970a3797ba72ab2a37970e67974dcbab4dc4dc0e64dc797bab7970000001d80001c71c778f00078f000000000907000907907000907000000000)) (by decide) (by decide) (by decide +kernel) (verified_append group577_0 (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState578] from ⟨nodeBound578, True.intro⟩) (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState579] from ⟨nodeBound579, True.intro⟩) (verified_append group577_1 (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState580] from ⟨nodeBound580, True.intro⟩) (verified_append group577_2 (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState581] from ⟨nodeBound581, True.intro⟩) (verified_append group577_3 (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro)))))))))

def group571_2States : List Position := (readCodes 3 0xc32f51e51).map (stepNumber 0xffffffffcccccccc nodeState571)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group571_2 : verifiedNodes 0xffffffffcccccccc target 7 group571_2States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 15 [2117, 1094], .cut 34 [2117, 1094], .cut 50 [2117, 1094]] (by decide +kernel)

def nodeState582 : Position := ([0xc0c0c0c0, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0xfff0fff0ccc0ccc, 0x33333333cccccccc, 0x5555555544444444], 1152657617735912652, 71777214291247308, 1085102592520621068, 1)

def group582_0States : List Position := (readCodes 25 0x854454054a63963b53853b43743a62962b52852b42742b32632741641541441740640540440).map (stepNumber 0xffffffffcccccccc nodeState582)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group582_0 : verifiedNodes 0xffffffffcccccccc target 6 group582_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 8 [2117, 1094], .cut 9 [2117, 1094], .cut 8 [2117, 1094], .cut 8 [2117, 1094], .cut 3 [2117, 101, 1127], .cut 13 [69, 1094], .cut 3 [2117, 2149, 1127], .cut 13 [69, 1094], .cut 8 [2117, 1094], .cut 38 [2117, 1094], .cut 1 [2117, 3172, 1127], .cut 38 [2117, 1094], .cut 8 [2117, 1094], .cut 29 [2113, 1124], .cut 77 [2117, 1094], .cut 56 [2117, 1124, 1127], .cut 1 [2117, 2148, 1127], .cut 8 [2117, 1094], .cut 29 [2113, 1124], .cut 24 [2117, 1124, 1127], .cut 27 [2117, 1124, 1127], .cut 38 [2117, 1094], .cut 78 [34], .cut 78 [34], .cut 29 [2113, 1124]] (by decide +kernel)

def group582_1States : List Position := (readCodes 9 0xb64a64964864b54a54654254954).map (stepNumber 0xffffffffcccccccc nodeState582)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group582_1 : verifiedNodes 0xffffffffcccccccc target 6 group582_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 9 [2117, 1094], .cut 9 [2117, 1094], .cut 78 [2082], .cut 9 [2117, 1094], .cut 8 [2117, 1094], .cut 79 [2117, 1094], .cut 27 [2117, 1094], .cut 27 [2117, 1094], .cut 55 [69, 1094]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound582 : excluded 0xffffffffcccccccc target 7 nodeState582 :=
  joinSelected (ps := (group582_0States ++ (group582_1States ++ []))) (codes := (readCodes 120 0xe41c71c70a3bb00a30a31c71c70e4bb00e30001c71c70003cf3cf0001c71c70003cf3cf0000a30a30000000000000a30a30000000000e669c69c0001c71c700069c69c0e61c71c70000a30a30e69270e60e60a30a3000927923000000bab4dc1c71c70003cf3cf0001c71c74dc3cf3cf0000a30a34dc2ab4dc4dc0a34dc0002ab2a30000007970000e60e64dc0004dc78f00078f1d80001d81d80001d878f00078fb0f000b0f907000907907000907b0f000b0f)) (by decide) (by decide) (by decide +kernel) (verified_append group582_0 (verified_append group582_1 (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro)))

def group571_3States : List Position := (readCodes 1 0xe32).map (stepNumber 0xffffffffcccccccc nodeState571)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group571_3 : verifiedNodes 0xffffffffcccccccc target 7 group571_3States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 8 [2117, 1094]] (by decide +kernel)

def nodeState583 : Position := ([0xc0c0c0c0, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf000f000c000c00, 0xf0f0f0f0c0c0c0c, 0x33333333cccccccc, 0x5555555544444444], 1080880403444665344, 71777214291247308, 1085102592520621068, 3)

def group583_0States : List Position := (readCodes 1 0x130).map (stepNumber 0xffffffffcccccccc nodeState583)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group583_0 : verifiedNodes 0xffffffffcccccccc target 6 group583_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 50 [1093, 1094]] (by decide +kernel)

def nodeState584 : Position := ([0xc0c0c0c0, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf000f00ccc0ccc0, 0xf0f0f0f0c0c0c0c, 0x33333333cccccccc, 0x5555555544444444], 1080880406678523072, 3233857728, 1080880403444665344, 1)

def group584_0States : List Position := (readCodes 4 0x143331031350).map (stepNumber 0xffffffffcccccccc nodeState584)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group584_0 : verifiedNodes 0xffffffffcccccccc target 5 group584_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 12 [3139, 1030], .cut 6 [2117, 166, 1127], .cut 13 [69, 1157, 1127], .cut 1 [2117, 1126, 1127]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound584 : excluded 0xffffffffcccccccc target 6 nodeState584 :=
  joinSelected (ps := (group584_0States ++ [])) (codes := (readCodes 66 0x1c70a31c70e369c1c769c1c70a30e60a39231c79261c79262ab0a32ab0a3bab0000e61c73c71c71cf0a3797797b27797ba30e6797ba77977974dc1c778f1c71d70a378f78f4a378f2dc2dc78f00078f78f0007877871d878f1c769c1c769c00028f907)) (by decide) (by decide) (by decide +kernel) (verified_append group584_0 (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro))

def group583_1States : List Position := (readCodes 23 0xa64964b54854b63a63963863b53a53953853b43743b62862932532731631531431930).map (stepNumber 0xffffffffcccccccc nodeState583)

end Rowsffffffffcccccccch11

end SixInput128114
