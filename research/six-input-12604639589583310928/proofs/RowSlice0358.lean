import RowSlice0357

namespace SixInput128114
open SynthesisBounds TableRestriction

namespace Rowsffffffffcccccccch11
def group711_6States : List Position := (readCodes 4 0xf65e65d65c65).map (stepNumber 0xffffffffcccccccc nodeState711)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group711_6 : verifiedNodes 0xffffffffcccccccc target 7 group711_6States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 29 [2049], .cut 36 [1061], .cut 66 [2053, 1094], .cut 36 [1061]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound711 : excluded 0xffffffffcccccccc target 8 nodeState711 :=
  joinSelected (ps := (group711_0States ++ ([nodeState712] ++ (group711_1States ++ ([nodeState713] ++ (group711_2States ++ ([nodeState714] ++ (group711_3States ++ ([nodeState716] ++ (group711_4States ++ ([nodeState717] ++ (group711_5States ++ ([nodeState718] ++ (group711_6States ++ [])))))))))))))) (codes := (readCodes 224 0x864926824000823bb0823000823926823000864bb08630004d8e3a4d8000087926087000087e3a0870004d89264d8000bab823823000087927087000087823087000bab9279230004dc9264dc000797b2e7970007979267970004dcb2e4dc000ba7823823000797a2b797000797823797000ba7a2ba230007970870870004dc28f08f0004dc08708700079728f2870001d89261d800078fd3678f00078f92678f0001d8d361d800000082382300078fc3378f00078f82378f000000c33c2300078f0870870002dc4970970002dc08708700078f49748700078fba77870001d87977870001d8ba71d800078f79778f0000000006ba0000000001c70000000000000000004d84d80000000870870000004d84d80000000870870000004dc4dc0000007977970000004dc4dc0000007977970000001d81d800000078f78f0000001d81d800000078f78f0000000001e6)) (by decide) (by decide) (by decide +kernel) (verified_append group711_0 (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState712] from ⟨nodeBound712, True.intro⟩) (verified_append group711_1 (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState713] from ⟨nodeBound713, True.intro⟩) (verified_append group711_2 (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState714] from ⟨nodeBound714, True.intro⟩) (verified_append group711_3 (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState716] from ⟨nodeBound716, True.intro⟩) (verified_append group711_4 (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState717] from ⟨nodeBound717, True.intro⟩) (verified_append group711_5 (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState718] from ⟨nodeBound718, True.intro⟩) (verified_append group711_6 (show verifiedNodes 0xffffffffcccccccc target 7 [] from True.intro))))))))))))))

def nodeState719 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x33333333cccccccc, 0x5555555500000000, 0x5555555544444444], 6148914689804861440, 3435973836, 6148914690950186052, 3)

def group719_0States : List Position := (readCodes 4 0xc21d50950550).map (stepNumber 0xffffffffcccccccc nodeState719)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group719_0 : verifiedNodes 0xffffffffcccccccc target 7 group719_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 1 [1061, 1062], .cut 36 [1061], .cut 36 [1061], .cut 3 [1061, 3110]] (by decide +kernel)

def nodeState720 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xffffff00cccccc, 0xf0f0f0f0c0c0c0c, 0x33333333cccccccc, 0x5555555500000000, 0x5555555544444444], 72057589756382412, 281470681795788, 71777214291247308, 1)

def group720_0States : List Position := (readCodes 8 0x163063362062261161330030).map (stepNumber 0xffffffffcccccccc nodeState720)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group720_0 : verifiedNodes 0xffffffffcccccccc target 6 group720_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 0 [1061, 3110], .cut 7 [1061, 3110], .cut 7 [2148, 1094], .cut 2 [1124, 1094], .cut 41 [1124, 1094], .cut 9 [2179, 1094], .cut 7 [3077, 1094], .cut 7 [1061, 2181]] (by decide +kernel)

def nodeState721 : Position := ([0xcccccccc, 0xffff0000cccc, 0xaaaaaa00cccccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x33333333cccccccc, 0x5555555544444444], 48038393175395532, 72057589756382412, 6148914689804861440, 2)

def group721_0States : List Position := (readCodes 3 0x132021020).map (stepNumber 0xffffffffcccccccc nodeState721)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group721_0 : verifiedNodes 0xffffffffcccccccc target 5 group721_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 8 [133, 1094], .cut 75 [3077, 2053, 1127], .cut 9 [2179, 1094]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound721 : excluded 0xffffffffcccccccc target 6 nodeState721 :=
  joinSelected (ps := (group721_0States ++ [])) (codes := (readCodes 36 0x1c78231c78644980870870c78230870879231c769c1c769c864823864823087bab087bab797797000ba778f78f1d80009079071e6000)) (by decide) (by decide) (by decide +kernel) (verified_append group721_0 (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro))

def group720_1States : List Position := (readCodes 1 0x363).map (stepNumber 0xffffffffcccccccc nodeState720)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group720_1 : verifiedNodes 0xffffffffcccccccc target 6 group720_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 7 [1061]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound720 : excluded 0xffffffffcccccccc target 7 nodeState720 :=
  joinSelected (ps := (group720_0States ++ ([nodeState721] ++ (group720_1States ++ [])))) (codes := (readCodes 77 0x9261c78231c78648648238238644980870870c7087babbab0878230870879231c769c1c769c000000000000823e3b823e3b087fbb087fbb1c73c71c71cf000ba7ba700082382b823a2308708f0872877971c769c1c71d71d80000001d88231d81d8c2308709708748778fba71d80001e61e6000)) (by decide) (by decide) (by decide +kernel) (verified_append group720_0 (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState721] from ⟨nodeBound721, True.intro⟩) (verified_append group720_1 (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro))))

def group719_1States : List Position := (readCodes 25 0xc61f51751e51a51651251d51951551151c51451f41b41e41d41c41841f31e31d31c31f21e21).map (stepNumber 0xffffffffcccccccc nodeState719)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group719_1 : verifiedNodes 0xffffffffcccccccc target 7 group719_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 3 [1061, 3110], .cut 3 [1061, 3110], .cut 6 [1061, 3110], .cut 13 [1061, 3110], .cut 6 [1061, 3110], .cut 6 [1061, 3110], .cut 74 [1061], .cut 74 [1061], .cut 7 [1061, 3110], .cut 2 [1061, 3110], .cut 190 [1061], .cut 190 [1061], .cut 2 [1061], .cut 2 [1061, 3110], .cut 7 [1061], .cut 7 [1061], .cut 72 [1061], .cut 72 [1061], .cut 2 [1061], .cut 2 [1061], .cut 72 [1061], .cut 72 [1061], .cut 7 [1061], .cut 7 [1061, 3110], .cut 33 [1061, 3110]] (by decide +kernel)

def nodeState722 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x33333333cccccccc, 0x5555555500000000, 0x5555555544444444, 0x5555ffff4444cccc], 6149102338071383244, 281470681795788, 6148914690950186052, 1)

def group722_0States : List Position := (readCodes 3 0x375370070).map (stepNumber 0xffffffffcccccccc nodeState722)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group722_0 : verifiedNodes 0xffffffffcccccccc target 6 group722_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 0 [1061, 3110], .cut 36 [1061], .cut 15 [5, 1094]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound722 : excluded 0xffffffffcccccccc target 7 nodeState722 :=
  joinSelected (ps := (group722_0States ++ [])) (codes := (readCodes 58 0x69c000926c74823823c741c78231c78648648238238644d80870874d84d80870870c7087babbab0878230870879234dc7977974dc1c73c71c71cf797ba7ba7797823797797a2308708f0872871d81c778f0001e61e6000)) (by decide) (by decide) (by decide +kernel) (verified_append group722_0 (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro))

def group719_2States : List Position := (readCodes 3 0xc32f61e61).map (stepNumber 0xffffffffcccccccc nodeState719)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group719_2 : verifiedNodes 0xffffffffcccccccc target 7 group719_2States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 15 [1061, 3110], .cut 34 [1061, 3110], .cut 50 [1061, 3110]] (by decide +kernel)

def nodeState723 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0xfff0fff0ccc0ccc, 0x33333333cccccccc, 0x5555555500000000, 0x5555555544444444], 1152657617735912652, 71777214291247308, 1085102592520621068, 1)

def group723_0States : List Position := (readCodes 2 0x262162).map (stepNumber 0xffffffffcccccccc nodeState723)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group723_0 : verifiedNodes 0xffffffffcccccccc target 6 group723_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 9 [2115, 1094], .cut 8 [2051, 1094]] (by decide +kernel)

def nodeState724 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xfff0fff0ccc0ccc, 0x33333333cccccccc, 0x5555555544444444, 0x5f5f5f5f0c0c0c0c], 6872316418219314188, 1085102592520621068, 6148914689804861440, 1)

def group724_0States : List Position := (readCodes 3 0x64063243).map (stepNumber 0xffffffffcccccccc nodeState724)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group724_0 : verifiedNodes 0xffffffffcccccccc target 5 group724_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 9 [1061, 3110, 1028], .cut 8 [1061], .cut 16 [1058, 69]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound724 : excluded 0xffffffffcccccccc target 6 nodeState724 :=
  joinSelected (ps := (group724_0States ++ [])) (codes := (readCodes 36 0x874980870c70878230870001c78231c786308728f0870001c73cf1c73cf823000823b2b0874dc0872870870970874870870e6087807)) (by decide) (by decide) (by decide +kernel) (verified_append group724_0 (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro))

end Rowsffffffffcccccccch11

end SixInput128114
