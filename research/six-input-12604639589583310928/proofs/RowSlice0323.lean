import RowSlice0322

namespace SixInput128114
open SynthesisBounds TableRestriction

namespace Rowsffffffffcccccccch11
def group529_0States : List Position := (readCodes 3 0x240140040).map (stepNumber 0xffffffffcccccccc nodeState529)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group529_0 : verifiedNodes 0xffffffffcccccccc target 6 group529_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 13 [69, 1088], .cut 147 [2117, 1088], .cut 13 [69, 1088]] (by decide +kernel)

def nodeState530 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xffffff000c0c0c, 0xf0f0f0f0c0c0c0c, 0x33333333c0c0c0c0, 0x5555555544444444], 72057589743750156, 3233857728, 72057589756382412, 3)

def group530_0States : List Position := (readCodes 2 0x131150).map (stepNumber 0xffffffffcccccccc nodeState530)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group530_0 : verifiedNodes 0xffffffffcccccccc target 5 group530_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 1 [2117, 1157, 3073, 1160], .cut 8 [1124, 2150, 1120]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound530 : excluded 0xffffffffcccccccc target 6 nodeState530 :=
  joinSelected (ps := (group530_0States ++ [])) (codes := (readCodes 84 0x1c769c1c769c69c1c769c1c78238668239239261c79261c7823e3b823e3b866fbb866fbb1c73c71c71cf823797797a23797ba38667977974dcba77971c778f1c71d782378f78fc2378f87686678f78f2dc00078f7877871d878f1c70a31c7f200a38230000a30a70a30a38666bb0a3907907797f177972a378ff0f78f4a3)) (by decide) (by decide) (by decide +kernel) (verified_append group530_0 (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound529 : excluded 0xffffffffcccccccc target 7 nodeState529 :=
  joinSelected (ps := (group529_0States ++ ([nodeState530] ++ []))) (codes := (readCodes 60 0x1c769c1c769c69c1c769c1c78238668239231c769c1c769c823e3b823e3b866fbb866fbb1c73c71c71cf82382b823a23ba3ba3866a667971c769c1c71d78231d81d8c231d88768661d878fba71d86bb0a30a36bb000000000000)) (by decide) (by decide) (by decide +kernel) (verified_append group529_0 (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState530] from ⟨nodeBound530, True.intro⟩) (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro)))

def group515_5States : List Position := (readCodes 6 0xf42e42d42c42f32e32).map (stepNumber 0xffffffffcccccccc nodeState515)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group515_5 : verifiedNodes 0xffffffffcccccccc target 7 group515_5States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 3 [2117, 1088], .cut 3 [2117, 1088], .cut 6 [2117, 1088], .cut 13 [69, 1088], .cut 6 [2117, 1088], .cut 6 [2117, 1088]] (by decide +kernel)

def nodeState531 : Position := ([0xc0c0c0c0, 0xcccccccc, 0x33330000c0c0, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x33333333c0c0c0c0, 0x5555555544444444], 56294136398016, 281470681795788, 3689348817116774592, 0)

def group531_0States : List Position := (readCodes 8 0x342142221121320220120020).map (stepNumber 0xffffffffcccccccc nodeState531)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group531_0 : verifiedNodes 0xffffffffcccccccc target 6 group531_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 19 [2117, 1088, 6], .cut 48 [2117, 1088], .cut 12 [2181, 1094], .cut 1 [36, 2150, 1120], .cut 48 [2117, 1094, 1121], .cut 6 [2117, 2214, 1121], .cut 4 [2117, 1088], .cut 3 [2117, 1088]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound531 : excluded 0xffffffffcccccccc target 7 nodeState531 :=
  joinSelected (ps := (group531_0States ++ [])) (codes := (readCodes 53 0x1c769c1c769c69c1c769c1c7bab866866bab1c73c71c71cf4dc7977974dc7974dc4dc7971c729c1c72dc2dcc33c231c769c1c769c823866bab866bab00079700079778f0a30000000a3000000000000)) (by decide) (by decide) (by decide +kernel) (verified_append group531_0 (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro))

def group515_6States : List Position := (readCodes 2 0xe52d52).map (stepNumber 0xffffffffcccccccc nodeState515)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group515_6 : verifiedNodes 0xffffffffcccccccc target 7 group515_6States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 61 [3109], .cut 70 [1058]] (by decide +kernel)

def nodeState532 : Position := ([0xc0c0c0c0, 0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x33330000c0c00000, 0x33333333c0c0c0c0, 0x5555555544444444], 3689292522980376576, 281470681795788, 3689348817116774592, 3)

def group532_0States : List Position := (readCodes 6 0x251151350250150050).map (stepNumber 0xffffffffcccccccc nodeState532)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group532_0 : verifiedNodes 0xffffffffcccccccc target 6 group532_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 48 [2117, 1088, 3078], .cut 48 [2117, 1088], .cut 6 [133, 2150, 1120], .cut 1 [3108, 2150, 1120], .cut 48 [2117, 1088], .cut 12 [133, 1094]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound532 : excluded 0xffffffffcccccccc target 7 nodeState532 :=
  joinSelected (ps := (group532_0States ++ [])) (codes := (readCodes 50 0x1c769c1c769c7a01c77a01c7c3369c1c769c1c7823866823923866c76c768661c73c71c71cf4dc7977974dc4dc7977974dc7974dc4dc7971c729c1c72dc78f0a30000000a3000000000000)) (by decide) (by decide) (by decide +kernel) (verified_append group532_0 (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro))

def group515_7States : List Position := (readCodes 1 0xc62).map (stepNumber 0xffffffffcccccccc nodeState515)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group515_7 : verifiedNodes 0xffffffffcccccccc target 7 group515_7States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 33 [2117, 1088]] (by decide +kernel)

def nodeState533 : Position := ([0xc0c0c0c0, 0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x33333333c0c0c0c0, 0x5555555544444444, 0x5555ffff4444cccc], 6149102338071383244, 281470681795788, 6148914690950186052, 1)

def group533_0States : List Position := (readCodes 3 0x270170070).map (stepNumber 0xffffffffcccccccc nodeState533)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group533_0 : verifiedNodes 0xffffffffcccccccc target 6 group533_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 27 [2117, 1088], .cut 46 [2117, 1088], .cut 27 [2117, 1088]] (by decide +kernel)

def nodeState534 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x33333333c0c0c0c0, 0x5555555544444444, 0x5555ffff04040c0c], 6149102336993397772, 3233857728, 6149102338071383244, 3)

def group534_0States : List Position := (readCodes 2 0x161140).map (stepNumber 0xffffffffcccccccc nodeState534)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group534_0 : verifiedNodes 0xffffffffcccccccc target 5 group534_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 1 [1061, 2150, 1094, 3073], .cut 34 [2117, 1088]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound534 : excluded 0xffffffffcccccccc target 6 nodeState534 :=
  joinSelected (ps := (group534_0States ++ [])) (codes := (readCodes 84 0x1c769c9261c7c74823823c741c78231c7863c76866866c768261c7bab1c78238664d84d8797ba7ba77971c73c71c71cf4dc7977974dc7974dc4dc79778f2dc00078f1c778f1c71d782378f78fc2378ffab86678f7877871d878f4f40a39079071c70a31c70e30a38230000a30a70a3c58c587970a37972a378f0a378f4a3)) (by decide) (by decide) (by decide +kernel) (verified_append group534_0 (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound533 : excluded 0xffffffffcccccccc target 7 nodeState533 :=
  joinSelected (ps := (group533_0States ++ ([nodeState534] ++ []))) (codes := (readCodes 48 0x69cc74823823c741c78231c7863c76866866c768261c7bab1c78238668239234dc7977974dc1c73c71c71cf4dc7977974dc7974dc4dc7971d81c778f4f40a30a34f4000000000000)) (by decide) (by decide) (by decide +kernel) (verified_append group533_0 (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState534] from ⟨nodeBound534, True.intro⟩) (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro)))

def group515_8States : List Position := (readCodes 3 0xc43f62e62).map (stepNumber 0xffffffffcccccccc nodeState515)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group515_8 : verifiedNodes 0xffffffffcccccccc target 7 group515_8States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 15 [2117, 1088], .cut 34 [2117, 1088], .cut 50 [2117, 1088]] (by decide +kernel)

def nodeState535 : Position := ([0xc0c0c0c0, 0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0xfff0fff0ccc0ccc, 0x33333333c0c0c0c0, 0x5555555544444444], 1152657617735912652, 71777214291247308, 1085102592520621068, 1)

def group535_0States : List Position := (readCodes 8 0x265065351051350250150050).map (stepNumber 0xffffffffcccccccc nodeState535)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group535_0 : verifiedNodes 0xffffffffcccccccc target 6 group535_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 8 [2117, 1088], .cut 9 [2117, 1088], .cut 8 [2117, 1088], .cut 8 [2117, 1088], .cut 12 [101, 1094], .cut 9 [2117, 1088], .cut 8 [2117], .cut 8 [2117, 3170]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound535 : excluded 0xffffffffcccccccc target 7 nodeState535 :=
  joinSelected (ps := (group535_0States ++ [])) (codes := (readCodes 44 0x1c769c1c769c1c73cf1c73cf82300082300069c1c769c1c7823866823923bab1c73cf1c73cf4dc82b8234dc7978664dc78f1d81d878f0000a30a3000000000000000)) (by decide) (by decide) (by decide +kernel) (verified_append group535_0 (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro))

end Rowsffffffffcccccccch11

end SixInput128114
