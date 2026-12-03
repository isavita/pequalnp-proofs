import RowSlice0331

namespace SixInput128114
open SynthesisBounds TableRestriction

namespace Rowsffffffffcccccccch11
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group583_1 : verifiedNodes 0xffffffffcccccccc target 6 group583_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 50 [1093, 1094], .cut 3 [2117, 101, 1127], .cut 103 [69, 1094], .cut 3 [2117, 2149, 1127], .cut 6 [2117, 3172, 1127], .cut 1 [2117, 1124, 1127], .cut 38 [2117, 1094], .cut 41 [2117, 3172, 1127], .cut 77 [2117, 1094], .cut 50 [2117, 1094], .cut 1 [2117, 100, 1127], .cut 38 [2117, 1094], .cut 9 [2117, 1094], .cut 9 [2117, 1094], .cut 179 [2117, 1094], .cut 26 [2117, 1094], .cut 104 [2117, 1094], .cut 46 [2117, 1094], .cut 26 [2117, 1094], .cut 29 [2113, 3172], .cut 24 [2117, 3172, 1127], .cut 27 [2117, 3172, 1127], .cut 99 [2117, 1094]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound583 : excluded 0xffffffffcccccccc target 7 nodeState583 :=
  joinSelected (ps := (group583_0States ++ ([nodeState584] ++ (group583_1States ++ [])))) (codes := (readCodes 105 0xe41c71c70a3bb00a30a31c71c70e4bb00e30e669c69c0001c71c700069c69c0e61c71c70000a30a30e69270e60e60a30a300092792300069c69c0001c71c700069c69c0001c71c70002ab2ab0000a30a30002ab2ab0000a30a3000000bab0001c71c77973cf3c77971c71c70003cf1cfba70a30a37972ab7977970a3797ba72abb270000004dc78f00078f2dc0002dc2dc0002dc78f00078f000000000)) (by decide) (by decide) (by decide +kernel) (verified_append group583_0 (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState584] from ⟨nodeBound584, True.intro⟩) (verified_append group583_1 (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro))))

def group571_4States : List Position := (readCodes 5 0xc52f42e42d42c42).map (stepNumber 0xffffffffcccccccc nodeState571)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group571_4 : verifiedNodes 0xffffffffcccccccc target 7 group571_4States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 81 [2117, 1094], .cut 9 [2117, 1094], .cut 8 [2117, 1094], .cut 29 [2113], .cut 41 [2117, 1094]] (by decide +kernel)

def nodeState585 : Position := ([0xc0c0c0c0, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x33333333cccccccc, 0x5555555544444444, 0x55ff55ff44cc44cc], 6196766167144350924, 71777214291247308, 6148914690950186052, 1)

def group585_0States : List Position := (readCodes 3 0x660560460).map (stepNumber 0xffffffffcccccccc nodeState585)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group585_0 : verifiedNodes 0xffffffffcccccccc target 6 group585_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 27 [2117, 1094], .cut 46 [2117, 1094], .cut 27 [2117, 1094]] (by decide +kernel)

def nodeState586 : Position := ([0xc0c0c0c0, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x33333333cccccccc, 0x5555555544444444, 0x55ff55ff040c040c], 6196766166058009612, 3233857728, 6196766167144350924, 3)

def group586_0States : List Position := (readCodes 2 0x261161).map (stepNumber 0xffffffffcccccccc nodeState586)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group586_0 : verifiedNodes 0xffffffffcccccccc target 5 group586_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 108 [2117, 1094], .cut 14 [2117, 1094]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound586 : excluded 0xffffffffcccccccc target 6 nodeState586 :=
  joinSelected (ps := (group586_0States ++ [])) (codes := (readCodes 61 0x1c769c9261c72ec0a30a32ec1c70a31c70e32ee0e60e62ee0a61c7bab1c70a30e60a39237974dcba77971c73c71c71cf0a37977972a3797ba30e679778f00000078f1c778f1c71d70a378f78f4a378f2dc2dc78f7877871d878f907)) (by decide) (by decide) (by decide +kernel) (verified_append group586_0 (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro))

def group585_1States : List Position := (readCodes 9 0x553b62762b52652761661561461).map (stepNumber 0xffffffffcccccccc nodeState585)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group585_1 : verifiedNodes 0xffffffffcccccccc target 6 group585_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 3 [2117, 37, 1127], .cut 45 [2117, 1094], .cut 3 [2117, 2085, 1127], .cut 108 [2117, 1094], .cut 56 [2117, 1094], .cut 106 [2117, 1094], .cut 1 [2117, 1094, 3141], .cut 106 [2117, 1094], .cut 27 [2117, 1094, 3141]] (by decide +kernel)

def nodeState587 : Position := ([0xc0c0c0c0, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x33333333cccccccc, 0x5050505040404040, 0x55ff55ff44cc44cc], 5787213826776645696, 1085102592520621068, 6148914690950186052, 3)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound587 : excluded 0xffffffffcccccccc target 6 nodeState587 :=
  joinSelected (ps := []) (codes := (readCodes 26 0x3cf69c0a369c2eb1c79271c70a369c0a669c2eebab1c77971c71cf1c778f1c71d71c79071c7d18)) (by decide) (by decide) (by decide +kernel) (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro)

def group585_2States : List Position := (readCodes 12 0xb65765764664564464654454763663563463).map (stepNumber 0xffffffffcccccccc nodeState585)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group585_2 : verifiedNodes 0xffffffffcccccccc target 6 group585_2States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 54 [2117, 1094], .cut 27 [2117, 1094], .cut 46 [2117, 1094], .cut 27 [2117, 1094], .cut 29 [2113, 1060], .cut 29 [2113, 1060], .cut 29 [2113, 1060], .cut 36 [2117, 1094], .cut 106 [2117, 1094], .cut 36 [2117, 1094], .cut 1 [2117, 2084, 1127], .cut 56 [2117, 1094]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound585 : excluded 0xffffffffcccccccc target 7 nodeState585 :=
  joinSelected (ps := (group585_0States ++ ([nodeState586] ++ (group585_1States ++ ([nodeState587] ++ (group585_2States ++ [])))))) (codes := (readCodes 96 0x3cf2ec0002ec0a30000a30a30000a32ec0002ec0e41c71c70a30000a30a31c71c70e40000e32ee0002ee0e60000e60e60000e62ee0002ee0e60000a6bab1c71c7bab000bab0e61c71c7bab0a30a30e69270e60e60a30a3bab9279230000004dc0001c71c77970007972dc0002dc78f00078f78f00078f2dc0002dc3ee0003ee9070009079070009073ee0003ee)) (by decide) (by decide) (by decide +kernel) (verified_append group585_0 (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState586] from ⟨nodeBound586, True.intro⟩) (verified_append group585_1 (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState587] from ⟨nodeBound587, True.intro⟩) (verified_append group585_2 (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro))))))

def group571_5States : List Position := (readCodes 1 0xe52).map (stepNumber 0xffffffffcccccccc nodeState571)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group571_5 : verifiedNodes 0xffffffffcccccccc target 7 group571_5States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 56 [2117, 1094]] (by decide +kernel)

def nodeState588 : Position := ([0xc0c0c0c0, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x33333333cccccccc, 0x5500550044004400, 0x5555555544444444], 6124988952853103616, 71777214291247308, 6148914690950186052, 3)

def group588_0States : List Position := (readCodes 15 0x563753653553453952552751651551451750650550450).map (stepNumber 0xffffffffcccccccc nodeState588)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group588_0 : verifiedNodes 0xffffffffcccccccc target 6 group588_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 69 [2117, 1094], .cut 17 [1061], .cut 112 [2117, 1094], .cut 68 [2117, 1094], .cut 3 [2117, 37, 1127], .cut 34 [2117, 1094], .cut 3 [2117, 2085, 1127], .cut 34 [2117, 1094], .cut 1 [2117, 1094, 1093], .cut 106 [2117, 1094], .cut 26 [2117, 1094], .cut 58 [2117, 1094], .cut 26 [2117, 1094], .cut 55 [69, 1094], .cut 27 [2117, 1094, 1093]] (by decide +kernel)

def nodeState589 : Position := ([0xc0c0c0c0, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x33333333cccccccc, 0x5050505040404040, 0x5500550044004400], 5787213826776645696, 1085102592520621068, 6148914690950186052, 3)

def group589_0States : List Position := (readCodes 1 0x165).map (stepNumber 0xffffffffcccccccc nodeState589)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group589_0 : verifiedNodes 0xffffffffcccccccc target 5 group589_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 8 [2117, 1094, 3141]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound589 : excluded 0xffffffffcccccccc target 6 nodeState589 :=
  joinSelected (ps := (group589_0States ++ [])) (codes := (readCodes 25 0x1c73cf0001c769c2ab69c0a31c79271c70a3bab1c73c71c749c1c778f1c71d71c79071c7d18)) (by decide) (by decide) (by decide +kernel) (verified_append group589_0 (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro))

def group588_1States : List Position := (readCodes 8 0xb65765664464754654554454).map (stepNumber 0xffffffffcccccccc nodeState588)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group588_1 : verifiedNodes 0xffffffffcccccccc target 6 group588_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 29 [2113, 3108], .cut 9 [2117, 1094], .cut 29 [2113, 3108], .cut 9 [2117, 1094], .cut 29 [2113, 3108], .cut 29 [2113, 3108], .cut 41 [2117, 1094], .cut 1 [2117, 36, 1127]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound588 : excluded 0xffffffffcccccccc target 7 nodeState588 :=
  joinSelected (ps := (group588_0States ++ ([nodeState589] ++ (group588_1States ++ [])))) (codes := (readCodes 90 0x3cf0e41c71c70a30000a30a31c71c70e40000e30a30000a32ab0002ab2ab0002ab0a30000a30e60000a6bab1c71c7bab000bab0e61c71c70e60000e6bab000babbab000bab0e60000e6bab0a30a30e69270e60e60a30a3bab9279230000007971d80001d878f00078f78f00078f1d80001d8907000907b0f000b0fb0f000b0f907000907)) (by decide) (by decide) (by decide +kernel) (verified_append group588_0 (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState589] from ⟨nodeBound589, True.intro⟩) (verified_append group588_1 (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro))))

end Rowsffffffffcccccccch11

end SixInput128114
