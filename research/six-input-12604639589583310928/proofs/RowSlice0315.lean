import RowSlice0314

namespace SixInput128114
open SynthesisBounds TableRestriction

namespace Rowsffffffffcccccccch11
def group477_1States : List Position := (readCodes 9 0x864b54754743643543443742642).map (stepNumber 0xffffffffcccccccc nodeState477)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group477_1 : verifiedNodes 0xffffffffcccccccc target 6 group477_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 81 [2117, 1088], .cut 43 [2117, 1088], .cut 48 [2117, 1088], .cut 13 [69, 1088], .cut 48 [2117, 1088], .cut 48 [2117, 1088, 3078], .cut 167 [2117, 1088], .cut 70 [1058], .cut 34 [2117, 1088]] (by decide +kernel)

def nodeState479 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x33333333c0c0c0c0, 0x5555555544444444, 0x77775555c4c44444], 8608443039603770436, 3689292522980376576, 6148914690950186052, 1)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound479 : excluded 0xffffffffcccccccc target 6 nodeState479 :=
  joinSelected (ps := []) (codes := (readCodes 25 0x1c78648238238647a08237a0864866babbab8664dc7977974dc2dc78f78f1d80e49079070e4)) (by decide) (by decide) (by decide +kernel) (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro)

def group477_2States : List Position := (readCodes 2 0xb64a64).map (stepNumber 0xffffffffcccccccc nodeState477)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group477_2 : verifiedNodes 0xffffffffcccccccc target 6 group477_2States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 45 [2117, 1088], .cut 34 [2117, 1088]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound477 : excluded 0xffffffffcccccccc target 7 nodeState477 :=
  joinSelected (ps := (group477_0States ++ ([nodeState478] ++ (group477_1States ++ ([nodeState479] ++ (group477_2States ++ [])))))) (codes := (readCodes 138 0x8641c71c782369c69c8231c71c786469c69c0007a07a00001c71c70007a07a00001c71c7000000c3386669c69cbab1c71c7bab69c69c8661c71c7bab823823866927866866823087bab927087866000866c76000c76c76000c768660008664dc1c71c77973cf3c77971c71c74dc3cf1cf4dc8234dc797a2b7977978237974dca2b4dc4dc0004dc7970007977970007974dc0004dc7978667974dcbab4dc4dc8664dc797bab7972dc1c71c700069c29c0001c71c72dc69c2dc00000078f907000907d17000d17d17000d17907000907)) (by decide) (by decide) (by decide +kernel) (verified_append group477_0 (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState478] from ⟨nodeBound478, True.intro⟩) (verified_append group477_1 (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState479] from ⟨nodeBound479, True.intro⟩) (verified_append group477_2 (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro))))))

def group456_5States : List Position := (readCodes 1 0xc51).map (stepNumber 0xffffffffcccccccc nodeState456)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group456_5 : verifiedNodes 0xffffffffcccccccc target 7 group456_5States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 33 [2117, 1088]] (by decide +kernel)

def nodeState480 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x33333333c0c0c0c0, 0x5555555544444444, 0x5555ffff4444cccc], 6149102338071383244, 281470681795788, 6148914690950186052, 1)

def group480_0States : List Position := (readCodes 11 0x662562462b61761b51651760660560460).map (stepNumber 0xffffffffcccccccc nodeState480)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group480_0 : verifiedNodes 0xffffffffcccccccc target 6 group480_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 0 [2117, 1088], .cut 36 [2117, 1088], .cut 0 [2117, 1088], .cut 36 [2117, 1088], .cut 15 [2117, 1088], .cut 34 [2117, 1088], .cut 1 [2117, 1088, 3142], .cut 34 [2117, 1088], .cut 3 [3, 2150, 1120], .cut 45 [2117, 1088], .cut 3 [2051, 2150, 1120]] (by decide +kernel)

def nodeState481 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x33333333c0c0c0c0, 0x5500ff004400cc00, 0x5555555544444444], 6125175869829860352, 71777214291247308, 6149102338071383244, 3)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound481 : excluded 0xffffffffcccccccc target 6 nodeState481 :=
  joinSelected (ps := []) (codes := (readCodes 33 0x3cf1c73cf1c71c78231c7863823a2ba2b8238261c7bab1c7866babbab8668238660870877971d878f78f1d8907b0fb0f907)) (by decide) (by decide) (by decide +kernel) (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro)

def group480_1States : List Position := (readCodes 1 0x553).map (stepNumber 0xffffffffcccccccc nodeState480)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group480_1 : verifiedNodes 0xffffffffcccccccc target 6 group480_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 27 [2117, 1088, 3142]] (by decide +kernel)

def nodeState482 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x33333333c0c0c0c0, 0x5050505040404040, 0x5555ffff4444cccc], 5787213826776645696, 1085102592520621068, 6148914690950186052, 3)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound482 : excluded 0xffffffffcccccccc target 6 nodeState482 :=
  joinSelected (ps := []) (codes := (readCodes 26 0x7a0c3469c82369c1c79271c782369c82669cc76bab1c73c71c71cf1c778f1c71d71c79071c70a3)) (by decide) (by decide) (by decide +kernel) (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro)

def group480_2States : List Position := (readCodes 4 0x763663563463).map (stepNumber 0xffffffffcccccccc nodeState480)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group480_2 : verifiedNodes 0xffffffffcccccccc target 6 group480_2States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 6 [2, 2150, 1120], .cut 27 [2117, 1088], .cut 6 [2050, 2150, 1120], .cut 27 [2117, 1088]] (by decide +kernel)

def nodeState483 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x111133334040c0c0, 0x33333333c0c0c0c0, 0x5555555544444444], 1229820468463190208, 3689348817116774592, 6149102338071383244, 0)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound483 : excluded 0xffffffffcccccccc target 6 nodeState483 :=
  joinSelected (ps := []) (codes := (readCodes 21 0x1c769c1c769c823bab866866bab4dc7977974dc1d878f78f2dc0a39079070a3)) (by decide) (by decide) (by decide +kernel) (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro)

def group480_3States : List Position := (readCodes 5 0xb65765764664564).map (stepNumber 0xffffffffcccccccc nodeState480)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group480_3 : verifiedNodes 0xffffffffcccccccc target 6 group480_3States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 46 [2117, 1088], .cut 45 [2117, 1088], .cut 61 [3109], .cut 1 [2052, 2150, 1120], .cut 15 [2117, 1088]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound480 : excluded 0xffffffffcccccccc target 7 nodeState480 :=
  joinSelected (ps := (group480_0States ++ ([nodeState481] ++ (group480_1States ++ ([nodeState482] ++ (group480_2States ++ ([nodeState483] ++ (group480_3States ++ [])))))))) (codes := (readCodes 132 0x69cc74000c74823000823823000823c74000c748641c71c7823bb08238231c71c7864bb0863c76000c76866000866866000866c76000c76866000826bab1c71c7bab000bab8661c71c7bab823823866927866866823087bab9270874dc0004dc7970007977970007974dc0004dc4dc1c71c77973cf3c77971c71c74dc3cf1cf4dc8234dc797a2b7977978237974dca2b4dc7978667974dcbab4dc4dc8664dc797bab7970000001d80001c71c778f00078f4f40004f49070009079070009074f40004f4)) (by decide) (by decide) (by decide +kernel) (verified_append group480_0 (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState481] from ⟨nodeBound481, True.intro⟩) (verified_append group480_1 (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState482] from ⟨nodeBound482, True.intro⟩) (verified_append group480_2 (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState483] from ⟨nodeBound483, True.intro⟩) (verified_append group480_3 (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro))))))))

def group456_6States : List Position := (readCodes 3 0xc32f51e51).map (stepNumber 0xffffffffcccccccc nodeState456)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group456_6 : verifiedNodes 0xffffffffcccccccc target 7 group456_6States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 15 [2117, 1088], .cut 34 [2117, 1088], .cut 50 [2117, 1088]] (by decide +kernel)

def nodeState484 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0xfff0fff0ccc0ccc, 0x33333333c0c0c0c0, 0x5555555544444444], 1152657617735912652, 71777214291247308, 1085102592520621068, 1)

def group484_0States : List Position := (readCodes 25 0x254954854454054a63963b53853b43743a62962b42742b32632741641541441740640540440).map (stepNumber 0xffffffffcccccccc nodeState484)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group484_0 : verifiedNodes 0xffffffffcccccccc target 6 group484_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 12 [101, 1094], .cut 9 [2117, 1088], .cut 8 [2117, 1088], .cut 9 [2117, 1088], .cut 3 [68, 2150, 1120], .cut 13 [69, 1088], .cut 3 [2116, 2150, 1120], .cut 13 [69, 1088], .cut 8 [2117, 1088], .cut 38 [2117, 1088], .cut 1 [3139, 2150, 1120], .cut 38 [2117, 1088], .cut 77 [2117, 1088], .cut 56 [1091, 2150, 1120], .cut 1 [2115, 2150, 1120], .cut 8 [2117, 1088], .cut 24 [1091, 2150, 1120], .cut 24 [1091, 2150, 1120], .cut 27 [1091, 2150, 1120], .cut 38 [2117, 1088], .cut 8 [], .cut 8 [], .cut 8 [2117, 1088], .cut 9 [2117, 1088], .cut 8 [3137]] (by decide +kernel)

def group484_1States : List Position := (readCodes 7 0xb64a64964864b54a54654).map (stepNumber 0xffffffffcccccccc nodeState484)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group484_1 : verifiedNodes 0xffffffffcccccccc target 6 group484_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 8 [3137], .cut 9 [2117, 1088], .cut 8 [2117, 1088], .cut 79 [2117, 1088], .cut 27 [2117, 1088], .cut 27 [2117, 1088], .cut 55 [69, 1088]] (by decide +kernel)

end Rowsffffffffcccccccch11

end SixInput128114
