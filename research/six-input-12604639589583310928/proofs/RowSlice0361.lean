import RowSlice0360

namespace SixInput128114
open SynthesisBounds TableRestriction

namespace Rowsffffffffcccccccch11
def group730_4States : List Position := (readCodes 10 0xe64d64c64f54e54d54c54f63b63e63).map (stepNumber 0xffffffffcccccccc nodeState730)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group730_4 : verifiedNodes 0xffffffffcccccccc target 7 group730_4States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 43 [1061], .cut 34 [1061], .cut 34 [1124, 1094], .cut 29 [1124], .cut 29 [1124], .cut 29 [1124], .cut 29 [1124], .cut 26 [1124, 1094], .cut 27 [1124, 1094], .cut 89 [1061]] (by decide +kernel)

def nodeState733 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xffffff00cccccc, 0xf0f0f0f0c0c0c0c, 0x33333333cccccccc, 0x5050505040404040, 0x5555555544444444], 5787213826776645696, 1085102592520621068, 6148914690950186052, 3)

def group733_0States : List Position := (readCodes 6 0x163063362062261161).map (stepNumber 0xffffffffcccccccc nodeState733)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group733_0 : verifiedNodes 0xffffffffcccccccc target 6 group733_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 34 [1124, 1094], .cut 6 [2052, 1157, 1127], .cut 8 [1124, 1094], .cut 42 [1061, 2148], .cut 34 [2112, 1094], .cut 34 [1061, 1157]] (by decide +kernel)

def nodeState734 : Position := ([0xcccccccc, 0xffff0000cccc, 0xafafaf008c8c8c, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x33333333cccccccc, 0x5555555544444444], 49451287087713420, 72057589756382412, 5787213826776645696, 2)

def group734_0States : List Position := (readCodes 2 0x362132).map (stepNumber 0xffffffffcccccccc nodeState734)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group734_0 : verifiedNodes 0xffffffffcccccccc target 5 group734_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 4 [1061], .cut 26 [1061]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound734 : excluded 0xffffffffcccccccc target 6 nodeState734 :=
  joinSelected (ps := (group734_0States ++ [])) (codes := (readCodes 36 0x69c82369c86349849869c4d88234d84d892700069c1c71c78239278239270870874d8fbb4dc79700079778f1d81d878f9071e61e6907)) (by decide) (by decide) (by decide +kernel) (verified_append group734_0 (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro))

def group733_1States : List Position := (readCodes 1 0x363).map (stepNumber 0xffffffffcccccccc nodeState733)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group733_1 : verifiedNodes 0xffffffffcccccccc target 6 group733_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 34 [1061]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound733 : excluded 0xffffffffcccccccc target 7 nodeState733 :=
  joinSelected (ps := (group733_0States ++ ([nodeState734] ++ (group733_1States ++ [])))) (codes := (readCodes 26 0x1c769c82369c863823927927823087000000000000000ba7ba70001d80000001d81e69079071e6)) (by decide) (by decide) (by decide +kernel) (verified_append group733_0 (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState734] from ⟨nodeBound734, True.intro⟩) (verified_append group733_1 (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro))))

def group730_5States : List Position := (readCodes 4 0xf65e65d65c65).map (stepNumber 0xffffffffcccccccc nodeState730)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group730_5 : verifiedNodes 0xffffffffcccccccc target 7 group730_5States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 29 [1124], .cut 36 [1124, 1094], .cut 29 [1124], .cut 29 [1124]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound730 : excluded 0xffffffffcccccccc target 8 nodeState730 :=
  joinSelected (ps := (group730_0States ++ (group730_1States ++ ([nodeState731] ++ (group730_2States ++ (group730_3States ++ ([nodeState732] ++ (group730_4States ++ ([nodeState733] ++ (group730_5States ++ [])))))))))) (codes := (readCodes 224 0x8641c71c7000823bb08230008231c71c7000864bb08630004d869c4980000871c708700008769c0870004d81c70c7000bab823823000087927087000087823087000bab9279230000001c71c700000069c69c0000001c71c700000069c69c000000823823000000e3be3b000000823823000000e3be3b000000087087000000fbbfbb000000087087000000fbbfbb0000001c71c7000ba73cf3c7000ba71c71c70000003cf1cf000ba7823823000000a2b82b000000823823000ba7a2ba23000ba708708700000028f08f000000087087000ba728f2870000000007970001d81c71c700000069c69c0000001c71c70001d869c1d70000008238230001d8c331d80001d88231d8000000c33c230001d80870870000004970970000000870870001d849748700000000078f000000ba7ba70001d80001d8000000000000000907000907000907000907000000000000)) (by decide) (by decide) (by decide +kernel) (verified_append group730_0 (verified_append group730_1 (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState731] from ⟨nodeBound731, True.intro⟩) (verified_append group730_2 (verified_append group730_3 (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState732] from ⟨nodeBound732, True.intro⟩) (verified_append group730_4 (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState733] from ⟨nodeBound733, True.intro⟩) (verified_append group730_5 (show verifiedNodes 0xffffffffcccccccc target 7 [] from True.intro))))))))))

def group689_3States : List Position := (readCodes 13 0xc51f41b41e41d41c41841f31e31d31c31f21e21).map (stepNumber 0xffffffffcccccccc nodeState689)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group689_3 : verifiedNodes 0xffffffffcccccccc target 8 group689_3States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 3 [1061], .cut 3 [1061], .cut 6 [1061], .cut 13 [1061], .cut 6 [1061], .cut 6 [1061], .cut 29 [], .cut 29 [], .cut 7 [1061], .cut 2 [1061], .cut 29 [], .cut 29 [], .cut 33 [1061]] (by decide +kernel)

def nodeState735 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x33333333cccccccc, 0x5555555544444444, 0x5555ffff4444cccc], 6149102338071383244, 281470681795788, 6148914690950186052, 1)

def group735_0States : List Position := (readCodes 20 0xc32f61b61761f51b51e51651f60b60760360e60660d60560c60860460060).map (stepNumber 0xffffffffcccccccc nodeState735)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group735_0 : verifiedNodes 0xffffffffcccccccc target 7 group735_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 0 [1061], .cut 0 [1061], .cut 45 [1061], .cut 45 [1061], .cut 36 [1061], .cut 36 [1061, 2209], .cut 0 [1061], .cut 0 [1061, 1061], .cut 36 [1061], .cut 36 [1061], .cut 45 [1061], .cut 45 [1061], .cut 15 [1061], .cut 15 [1061], .cut 34 [1061], .cut 34 [1061], .cut 1 [1061, 3109], .cut 34 [1061], .cut 34 [1061], .cut 50 [1061, 1061]] (by decide +kernel)

def nodeState736 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0xfff0fff0ccc0ccc, 0x33333333cccccccc, 0x5555555544444444, 0x5555ffff4444cccc], 1152657617735912652, 71777214291247308, 1085102592520621068, 1)

def group736_0States : List Position := (readCodes 4 0x272172241141).map (stepNumber 0xffffffffcccccccc nodeState736)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group736_0 : verifiedNodes 0xffffffffcccccccc target 6 group736_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 13 [1061, 1061], .cut 3 [2116, 1094, 1094], .cut 45 [1091, 1094], .cut 3 [2051, 1124, 1127]] (by decide +kernel)

def nodeState737 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0x33303330ccc0ccc, 0xf0f0f0f0c0c0c0c, 0x5555555544444444, 0x5555ffff4444cccc], 230531523718941900, 1152657617735912652, 3689348817318890700, 0)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound737 : excluded 0xffffffffcccccccc target 6 nodeState737 :=
  joinSelected (ps := []) (codes := (readCodes 25 0x69cc74823823c741c73cf1c73cf08728f0879237977974dca2378f83382378fb0f907907b0f)) (by decide) (by decide) (by decide +kernel) (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro)

def group736_1States : List Position := (readCodes 5 0x374274174074254).map (stepNumber 0xffffffffcccccccc nodeState736)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group736_1 : verifiedNodes 0xffffffffcccccccc target 6 group736_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 9 [1061, 1061], .cut 38 [1061], .cut 27 [1061], .cut 27 [3076, 1094], .cut 27 [1061, 1124]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound736 : excluded 0xffffffffcccccccc target 7 nodeState736 :=
  joinSelected (ps := (group736_0States ++ ([nodeState737] ++ (group736_1States ++ [])))) (codes := (readCodes 57 0x69cc74823823c741c78231c78630000000000001c73cf1c73cf8230008230004d80870874d84d80870870c782308708792328f4dc0000004dc1c73cf1c73cf8234dc4dca237970874dc78f00000078fb0f907907b0f)) (by decide) (by decide) (by decide +kernel) (verified_append group736_0 (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState737] from ⟨nodeBound737, True.intro⟩) (verified_append group736_1 (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro))))

def group735_1States : List Position := (readCodes 16 0xe62662d62562c62462f52e52d52c52f42e42d42c42f32e32).map (stepNumber 0xffffffffcccccccc nodeState735)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group735_1 : verifiedNodes 0xffffffffcccccccc target 7 group735_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 8 [1061, 1061], .cut 95 [1061], .cut 81 [1061, 1061], .cut 9 [1061, 1061], .cut 8 [1061, 1061], .cut 29 [1028], .cut 41 [1061, 1061], .cut 96 [1061], .cut 56 [1061, 1061], .cut 97 [1061], .cut 3 [3, 1094], .cut 98 [1061, 1061], .cut 45 [1061], .cut 45 [1061], .cut 3 [2051, 1094], .cut 56 [1061, 1061]] (by decide +kernel)

end Rowsffffffffcccccccch11

end SixInput128114
