import RowSlice0334

namespace SixInput128114
open SynthesisBounds TableRestriction

namespace Rowsffffffffcccccccch11
def nodeState600 : Position := ([0xc0c0c0c0, 0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xffffff00cccccc, 0xf0f0f0f0c0c0c0c, 0x33333333cccccccc, 0x5555555544444444], 72057589756382412, 281470681795788, 71777214291247308, 1)

def group600_0States : List Position := (readCodes 3 0x240140040).map (stepNumber 0xffffffffcccccccc nodeState600)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group600_0 : verifiedNodes 0xffffffffcccccccc target 6 group600_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 13 [69, 1094], .cut 13 [1124, 1094], .cut 13 [1061]] (by decide +kernel)

def nodeState601 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xffffff000c0c0c, 0xf0f0f0f0c0c0c0c, 0x33333333cccccccc, 0x5555555544444444], 72057589743750156, 3233857728, 72057589756382412, 3)

def group601_0States : List Position := (readCodes 5 0x131140330230010).map (stepNumber 0xffffffffcccccccc nodeState601)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group601_0 : verifiedNodes 0xffffffffcccccccc target 5 group601_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 70 [3170, 1094], .cut 12 [1061], .cut 11 [3205, 1094], .cut 65 [1124, 3075, 1127], .cut 8 [1124, 1094]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound601 : excluded 0xffffffffcccccccc target 6 nodeState601 :=
  joinSelected (ps := (group601_0States ++ [])) (codes := (readCodes 81 0x1c78231c786369c1c769c1c78238668239239261c79261c7823e3b823e3b087087866fbb1c73c71c71cf823797797a23797ba36976977974dcba77971c778f1c71d782378f78fc2378f87668f68f78f2dc00078f7877871d878f1c79261c7e1c0a30e60e6000866000000907907797f17797ba778ff0f78f000)) (by decide) (by decide) (by decide +kernel) (verified_append group601_0 (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro))

def group600_1States : List Position := (readCodes 4 0x341241141041).map (stepNumber 0xffffffffcccccccc nodeState600)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group600_1 : verifiedNodes 0xffffffffcccccccc target 6 group600_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 0 [2117, 1094], .cut 7 [2117, 1094], .cut 0 [2117, 1094], .cut 7 [2117, 1094]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound600 : excluded 0xffffffffcccccccc target 7 nodeState600 :=
  joinSelected (ps := (group600_0States ++ ([nodeState601] ++ (group600_1States ++ [])))) (codes := (readCodes 60 0x1c78231c786369c1c769c1c78238668239231c769c1c769c823e3b823e3b866fbb866fbb1c73c71c71cf82382b823a23ba3ba3866a667971c769c1c71d78231d81d8c231d88768661d878fba71d8000000000000000000000000)) (by decide) (by decide) (by decide +kernel) (verified_append group600_0 (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState601] from ⟨nodeBound601, True.intro⟩) (verified_append group600_1 (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro))))

def group592_3States : List Position := (readCodes 13 0xc62f52b52e52d52c52852f42e42d42c42f32e32).map (stepNumber 0xffffffffcccccccc nodeState592)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group592_3 : verifiedNodes 0xffffffffcccccccc target 7 group592_3States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 3 [2117, 1094], .cut 3 [2117, 1094], .cut 6 [2117, 1094], .cut 13 [69, 1094], .cut 6 [2117, 1094], .cut 6 [2117, 1094], .cut 29 [2113], .cut 29 [2113], .cut 7 [2117, 1094], .cut 2 [2117, 1094], .cut 29 [2113], .cut 29 [2113], .cut 33 [2117, 1094]] (by decide +kernel)

def nodeState602 : Position := ([0xc0c0c0c0, 0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x33333333cccccccc, 0x5555555544444444, 0x5555ffff4444cccc], 6149102338071383244, 281470681795788, 6148914690950186052, 1)

def group602_0States : List Position := (readCodes 3 0x270170070).map (stepNumber 0xffffffffcccccccc nodeState602)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group602_0 : verifiedNodes 0xffffffffcccccccc target 6 group602_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 27 [2117, 1094], .cut 27 [1061, 3109], .cut 27 [1061]] (by decide +kernel)

def nodeState603 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x33333333cccccccc, 0x5555555544444444, 0x5555ffff04040c0c], 6149102336993397772, 3233857728, 6149102338071383244, 3)

def group603_0States : List Position := (readCodes 4 0x161360260010).map (stepNumber 0xffffffffcccccccc nodeState603)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group603_0 : verifiedNodes 0xffffffffcccccccc target 5 group603_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 70 [1061, 3107], .cut 12 [1061], .cut 36 [1061], .cut 34 [1061]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound603 : excluded 0xffffffffcccccccc target 6 nodeState603 :=
  joinSelected (ps := (group603_0States ++ [])) (codes := (readCodes 81 0x1c769c9261c7c74823823c741c78231c78630870878664d84d81c74d71c78234d84d8923797ba7ba77971c73c71c71cf823797797a237974dc4d879778f2dc00078f1c778f1c71d782378f78fc2378f4d83dc78f7877871d878f0000009079071c79261c79260a34d80e64d8c58797ba7797c5c78f1f678f000)) (by decide) (by decide) (by decide +kernel) (verified_append group603_0 (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro))

def group602_1States : List Position := (readCodes 4 0x371271171071).map (stepNumber 0xffffffffcccccccc nodeState602)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group602_1 : verifiedNodes 0xffffffffcccccccc target 6 group602_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 0 [2117, 1094], .cut 36 [2117, 1094], .cut 0 [2117, 1094], .cut 36 [2117, 1094]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound602 : excluded 0xffffffffcccccccc target 7 nodeState602 :=
  joinSelected (ps := (group602_0States ++ ([nodeState603] ++ (group602_1States ++ [])))) (codes := (readCodes 48 0x69cc74823823c741c78231c7863c76866866c768261c7bab1c78238668239234dc7977974dc1c73c71c71cf823797797a237974dc4dc7971d81c778f000000000000000000000000)) (by decide) (by decide) (by decide +kernel) (verified_append group602_0 (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState603] from ⟨nodeBound603, True.intro⟩) (verified_append group602_1 (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro))))

def group592_4States : List Position := (readCodes 3 0xc43f62e62).map (stepNumber 0xffffffffcccccccc nodeState592)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group592_4 : verifiedNodes 0xffffffffcccccccc target 7 group592_4States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 15 [2117, 1094], .cut 34 [2117, 1094], .cut 50 [2117, 1094]] (by decide +kernel)

def nodeState604 : Position := ([0xc0c0c0c0, 0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0xfff0fff0ccc0ccc, 0x33333333cccccccc, 0x5555555544444444], 1152657617735912652, 71777214291247308, 1085102592520621068, 1)

def group604_0States : List Position := (readCodes 10 0x265065351251151051350250150050).map (stepNumber 0xffffffffcccccccc nodeState604)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group604_0 : verifiedNodes 0xffffffffcccccccc target 6 group604_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 8 [1061], .cut 8 [1093, 1094], .cut 8 [2117, 1094], .cut 8 [1061], .cut 12 [101, 1094], .cut 9 [2117, 1094], .cut 8 [2117, 1094], .cut 9 [2117, 1094], .cut 78 [34], .cut 9 [2117, 1094]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound604 : excluded 0xffffffffcccccccc target 7 nodeState604 :=
  joinSelected (ps := (group604_0States ++ [])) (codes := (readCodes 44 0x1c78231c78631c73cf1c73cf82300082300069c1c769c1c7823866823923bab1c73cf1c73cf8234dc4dca237978664dc78f1d81d878f000000000000000000000000)) (by decide) (by decide) (by decide +kernel) (verified_append group604_0 (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro))

def group592_5States : List Position := (readCodes 1 0xe43).map (stepNumber 0xffffffffcccccccc nodeState592)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group592_5 : verifiedNodes 0xffffffffcccccccc target 7 group592_5States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 8 [2117, 1094]] (by decide +kernel)

def nodeState605 : Position := ([0xc0c0c0c0, 0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf000f000c000c00, 0xf0f0f0f0c0c0c0c, 0x33333333cccccccc, 0x5555555544444444], 1080880403444665344, 71777214291247308, 1085102592520621068, 3)

def group605_0States : List Position := (readCodes 5 0x341241141041140).map (stepNumber 0xffffffffcccccccc nodeState605)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group605_0 : verifiedNodes 0xffffffffcccccccc target 6 group605_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 50 [1093, 1094], .cut 12 [1061], .cut 9 [2117, 1094], .cut 8 [2117, 1094], .cut 12 [3139, 1094]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound605 : excluded 0xffffffffcccccccc target 7 nodeState605 :=
  joinSelected (ps := (group605_0States ++ [])) (codes := (readCodes 39 0x1c78231c786369c1c769c1c782386682392369c1c769c1c7a2b823a2b823bab1c73c71c71cf823797797b274dc78f2dc2dc78f000000000000000)) (by decide) (by decide) (by decide +kernel) (verified_append group605_0 (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro))

def group592_6States : List Position := (readCodes 5 0xc63f53e53d53c53).map (stepNumber 0xffffffffcccccccc nodeState592)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group592_6 : verifiedNodes 0xffffffffcccccccc target 7 group592_6States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 81 [2117, 1094], .cut 9 [2117, 1094], .cut 8 [2117, 1094], .cut 29 [2113], .cut 41 [2117, 1094]] (by decide +kernel)

end Rowsffffffffcccccccch11

end SixInput128114
