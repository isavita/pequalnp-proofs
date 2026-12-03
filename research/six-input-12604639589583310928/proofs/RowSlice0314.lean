import RowSlice0313

namespace SixInput128114
open SynthesisBounds TableRestriction

namespace Rowsffffffffcccccccch11
def nodeState473 : Position := ([0xcccccccc, 0xffff0000cccc, 0xaaaaaa00888888, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x33333333c0c0c0c0, 0x5555555544444444], 48038393170921608, 72057589756382412, 6148914690950186052, 2)

def group473_0States : List Position := (readCodes 1 0x132).map (stepNumber 0xffffffffcccccccc nodeState473)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group473_0 : verifiedNodes 0xffffffffcccccccc target 5 group473_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 15 [2117, 1088]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound473 : excluded 0xffffffffcccccccc target 6 nodeState473 :=
  joinSelected (ps := (group473_0States ++ [])) (codes := (readCodes 33 0x7a069c7a069c69c7a069c7a08238660870871c7864823864823866bab866bab4dc79700079778f1d81d878f9070e40e4907)) (by decide) (by decide) (by decide +kernel) (verified_append group473_0 (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro))

def group468_5States : List Position := (readCodes 1 0xb63).map (stepNumber 0xffffffffcccccccc nodeState468)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group468_5 : verifiedNodes 0xffffffffcccccccc target 6 group468_5States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 34 [2117, 1088]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound468 : excluded 0xffffffffcccccccc target 7 nodeState468 :=
  joinSelected (ps := (group468_0States ++ ([nodeState469] ++ (group468_1States ++ ([nodeState470] ++ (group468_2States ++ ([nodeState471] ++ (group468_3States ++ ([nodeState472] ++ (group468_4States ++ ([nodeState473] ++ (group468_5States ++ [])))))))))))) (codes := (readCodes 168 0x8641c71c782369c69c8231c71c786469c69c86669c69cbab1c71c7bab69c69c8661c71c7bab823823866927866866823087bab9270870001c71c700069c69c0001c71c700069c69c000823823000e3be3b000823823000e3be3b000866866000fbbfbb000866866000fbbfbb0001c71c7ba73cf3c7ba71c71c70003cf1cfba7823823000a2b82b000823823ba7a2ba23ba7866ba3000babba3000866866ba7baba660000007971d81c71c700069c69c0001c71c71d869c1d70008238231d8c331d81d88231d8000c33c231d88661d8000c768760008668661d8c761d800000078f000ba7ba71d80001d86bb0006bb9070009079070009076bb0006bb)) (by decide) (by decide) (by decide +kernel) (verified_append group468_0 (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState469] from ⟨nodeBound469, True.intro⟩) (verified_append group468_1 (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState470] from ⟨nodeBound470, True.intro⟩) (verified_append group468_2 (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState471] from ⟨nodeBound471, True.intro⟩) (verified_append group468_3 (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState472] from ⟨nodeBound472, True.intro⟩) (verified_append group468_4 (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState473] from ⟨nodeBound473, True.intro⟩) (verified_append group468_5 (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro))))))))))))

def group456_3States : List Position := (readCodes 6 0xf31e31d31c31f21e21).map (stepNumber 0xffffffffcccccccc nodeState456)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group456_3 : verifiedNodes 0xffffffffcccccccc target 7 group456_3States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 3 [2117, 1088], .cut 3 [2117, 1088], .cut 6 [2117, 1088], .cut 13 [69, 1088], .cut 6 [2117, 1088], .cut 6 [2117, 1088]] (by decide +kernel)

def nodeState474 : Position := ([0xcccccccc, 0x33330000c0c0, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x33333333c0c0c0c0, 0x5555555544444444], 56294136398016, 281470681795788, 3689348817116774592, 0)

def group474_0States : List Position := (readCodes 15 0x841b31731331a31931531131831b21721710610510410).map (stepNumber 0xffffffffcccccccc nodeState474)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group474_0 : verifiedNodes 0xffffffffcccccccc target 6 group474_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 19 [2117, 1088, 6], .cut 48 [1061, 2150, 1120], .cut 6 [2181, 2150, 1120], .cut 1 [36, 2150, 1120], .cut 14 [2117, 1088], .cut 14 [2117, 1088], .cut 3 [2117, 1088], .cut 4 [2117, 1088], .cut 63 [2117, 1088], .cut 4 [2117, 1088], .cut 3 [2117, 1088, 6], .cut 3 [2117, 1088], .cut 3 [2117, 1088, 6], .cut 3 [2117, 1088], .cut 48 [65, 2150, 1120]] (by decide +kernel)

def nodeState475 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0xf0f3f3f0c0ccccc, 0x33333333c0c0c0c0, 0x5555555544444444], 1085155575237233868, 56294136398016, 1085102592520621068, 1)

def group475_0States : List Position := (readCodes 1 0x41).map (stepNumber 0xffffffffcccccccc nodeState475)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group475_0 : verifiedNodes 0xffffffffcccccccc target 5 group475_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 6 [2117, 1088, 6]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound475 : excluded 0xffffffffcccccccc target 6 nodeState475 :=
  joinSelected (ps := (group475_0States ++ [])) (codes := (readCodes 61 0x1c769c1c769c1c77a01c77a0823927823d3769c1c769c1c7823866087087bab1c73c71c71cf4dc7977974dc7974dc4dc7977974dc4dc7971c729c1c72dc2dc8338232dc78f78f2dc0008662dc2dcc660dc797ba7797d17907907d17)) (by decide) (by decide) (by decide +kernel) (verified_append group475_0 (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro))

def group474_1States : List Position := (readCodes 12 0x752a52952552b61a61961861b51751b41a41).map (stepNumber 0xffffffffcccccccc nodeState474)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group474_1 : verifiedNodes 0xffffffffcccccccc target 6 group474_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 19 [2117, 1088, 6], .cut 48 [3137, 2150, 1120], .cut 167 [2117, 1088], .cut 167 [2117, 1088], .cut 33 [2117, 1088], .cut 15 [2117, 1088], .cut 15 [2117, 1088], .cut 33 [2117, 1088], .cut 70 [1058], .cut 70 [1058], .cut 14 [2117, 1088], .cut 167 [2117, 1088]] (by decide +kernel)

def nodeState476 : Position := ([0xcccccccc, 0x33330000c0c0, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x33333333c0c0c0c0, 0x5555555544444444, 0x5555ffff4444cccc], 6149102338071383244, 281470681795788, 6148914690950186052, 1)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound476 : excluded 0xffffffffcccccccc target 6 nodeState476 :=
  joinSelected (ps := []) (codes := (readCodes 42 0x29cc742dcc232dc1c7c231c7bb02dc8662dcc768261c7bab1c7c238660970970dc7977972dc1c73c71c71cf4dc7977974dc7974dc4dc7971d82dc9079074e4)) (by decide) (by decide) (by decide +kernel) (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro)

def group474_2States : List Position := (readCodes 1 0xa62).map (stepNumber 0xffffffffcccccccc nodeState474)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group474_2 : verifiedNodes 0xffffffffcccccccc target 6 group474_2States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 15 [2117, 1088, 6]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound474 : excluded 0xffffffffcccccccc target 7 nodeState474 :=
  joinSelected (ps := (group474_0States ++ ([nodeState475] ++ (group474_1States ++ ([nodeState476] ++ (group474_2States ++ [])))))) (codes := (readCodes 147 0xc741c71c7c3369c69cc331c71c7c7469c69c86669c69cbab1c71c7bab69c69c8661c71c7babc33bab866d37866866c33497babd374974dc1c71c77973cf3c77971c71c74dc3cf1cf4dcc334dc797e3b797797c337974dce3b4dc7978667974dcbab4dc4dc8664dc797bab7972dc1c71c700069c29c0001c71c72dc69c2dc2dc0002dc000c33c33000000c230001c71c700069c69c0001c71c700069c69c000000823000866866000babbab000866866000babbab00000000000079779700000000000079779700000078fd17000d17907000907907000907d17000d17)) (by decide) (by decide) (by decide +kernel) (verified_append group474_0 (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState475] from ⟨nodeBound475, True.intro⟩) (verified_append group474_1 (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState476] from ⟨nodeBound476, True.intro⟩) (verified_append group474_2 (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro))))))

def group456_4States : List Position := (readCodes 2 0xe41d41).map (stepNumber 0xffffffffcccccccc nodeState456)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group456_4 : verifiedNodes 0xffffffffcccccccc target 7 group456_4States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 61 [3109], .cut 70 [1058]] (by decide +kernel)

def nodeState477 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x33330000c0c00000, 0x33333333c0c0c0c0, 0x5555555544444444], 3689292522980376576, 281470681795788, 3689348817116774592, 3)

def group477_0States : List Position := (readCodes 9 0x442a61961941541740640540440).map (stepNumber 0xffffffffcccccccc nodeState477)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group477_0 : verifiedNodes 0xffffffffcccccccc target 6 group477_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 48 [2117, 1088, 3078], .cut 48 [2117, 1088], .cut 12 [133, 1094], .cut 1 [3108, 2150, 1120], .cut 82 [2117, 3136], .cut 82 [2117, 3136], .cut 47 [2116, 1088], .cut 15 [2117, 1088, 3078], .cut 81 [2117, 1088]] (by decide +kernel)

def nodeState478 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x33333333c0c0c0c0, 0x33ff00ffc0cc00cc, 0x5555555544444444], 3746714513446797516, 71777214291247308, 3689292522980376576, 1)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound478 : excluded 0xffffffffcccccccc target 6 nodeState478 :=
  joinSelected (ps := []) (codes := (readCodes 41 0x1c73cf1c73cf1c769c1c769ca2b823823a2b69c1c769c1c7bab866866bab8238660870871c73cf1c73cf4dc823797797a2b2dc1d878f78fb0f907907b0f)) (by decide) (by decide) (by decide +kernel) (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro)

end Rowsffffffffcccccccch11

end SixInput128114
