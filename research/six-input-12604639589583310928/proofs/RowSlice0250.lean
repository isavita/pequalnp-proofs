import RowSlice0249

namespace SixInput128114
open SynthesisBounds TableRestriction

namespace Rowsffffffffcccccccch11
def nodeState87 : Position := ([0xcccccccc, 0xffffff00cccccc, 0xccc0ccc0ccc0000, 0xf0f0f0f0c0c0c0c, 0x333333330000cccc, 0x5555555544444444], 922126094231666688, 1152657617735912652, 3689348813882969292, 2)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound87 : excluded 0xffffffffcccccccc target 5 nodeState87 :=
  joinSelected (ps := []) (codes := (readCodes 21 0x1c769c1c769c69c1c769c1c71d84970874970877977974dc87a907b974a3907)) (by decide) (by decide) (by decide +kernel) (show verifiedNodes 0xffffffffcccccccc target 4 [] from True.intro)

def group86_1States : List Position := (readCodes 2 0xb53853).map (stepNumber 0xffffffffcccccccc nodeState86)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group86_1 : verifiedNodes 0xffffffffcccccccc target 5 group86_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 79 [1124, 166, 1120], .cut 42 [133, 1088, 2181]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound86 : excluded 0xffffffffcccccccc target 6 nodeState86 :=
  joinSelected (ps := (group86_0States ++ ([nodeState87] ++ (group86_1States ++ [])))) (codes := (readCodes 123 0x1d81c71c782369c69c8231c71c71d869c1d70001c71c7ba73cf3c7ba71c71c70003cf1cfba71d81d80000000000001d81d8ba70003d84d869c4980871c708708769c0874d81c70c74978230970871d80870878230874971d848700000008f4dc1c71c700069c49c0001c71c74dc69c4dc4dc1d878f87ae3b78f87a1d81d84dce3b4dc000ba77974dc0007974dcba74dc0000000000000870874dc0004dc4dc087087000000697b0f000b07907ba7907907000907b0fba790f)) (by decide) (by decide) (by decide +kernel) (verified_append group86_0 (verified_append (show verifiedNodes 0xffffffffcccccccc target 5 [nodeState87] from ⟨nodeBound87, True.intro⟩) (verified_append group86_1 (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro))))

def group85_1States : List Position := (readCodes 5 0xc41f31e31a31d31).map (stepNumber 0xffffffffcccccccc nodeState85)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group85_1 : verifiedNodes 0xffffffffcccccccc target 6 group85_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 80 [100, 1088], .cut 8 [1124, 166, 1120], .cut 8 [1124, 166, 1120], .cut 75 [133, 1088], .cut 81 [1124, 166, 1120]] (by decide +kernel)

def nodeState88 : Position := ([0xcccccccc, 0xffffff00cccccc, 0xf0f0f0f0c0c0c0c, 0x333333330000cccc, 0x33ff33ff00cccccc, 0x5555555544444444], 3746770585318640844, 71777214291247308, 3689348813882969292, 1)

def group88_0States : List Position := (readCodes 14 0x951b41641841441041b31631831431b21821740540).map (stepNumber 0xffffffffcccccccc nodeState88)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group88_0 : verifiedNodes 0xffffffffcccccccc target 5 group88_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 1 [1124, 166, 1120, 1224], .cut 1 [1124, 166, 1120, 3272], .cut 6 [67, 166, 1120, 1030], .cut 6 [3139, 166, 1120, 1030], .cut 1 [133, 1088, 1190, 1062], .cut 1 [133, 1088, 1029], .cut 82 [3109, 3076], .cut 1 [133, 1088, 1029], .cut 1 [133, 1088, 1029], .cut 1 [133, 1088, 1029, 1223], .cut 1 [133, 1088, 1029], .cut 9 [2179, 166, 1120], .cut 1 [133, 1088, 1029], .cut 45 [133, 1088, 1029]] (by decide +kernel)

def nodeState89 : Position := ([0xcccccccc, 0xaaaaaa00888888, 0xf0f0f0f0c0c0c0c, 0x333333330000cccc, 0x33ff33ff00cccccc, 0x5555555544444444], 48038393170921608, 72057589756382412, 6148914690950186052, 2)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound89 : excluded 0xffffffffcccccccc target 5 nodeState89 :=
  joinSelected (ps := []) (codes := (readCodes 38 0x49c79779769c1d869c8231d87874d80870874d8ba30870876970970870874871c74dc79787a7971d88231d88234d80874d80879074e44e4907)) (by decide) (by decide) (by decide +kernel) (show verifiedNodes 0xffffffffcccccccc target 4 [] from True.intro)

def group88_1States : List Position := (readCodes 1 0x542).map (stepNumber 0xffffffffcccccccc nodeState88)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group88_1 : verifiedNodes 0xffffffffcccccccc target 5 group88_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 55 [1124, 166, 1120]] (by decide +kernel)

def nodeState90 : Position := ([0xcccccccc, 0xffffff00cccccc, 0xf0f0f0f0c0c0c0c, 0x30f030f000c0c0c0, 0x333333330000cccc, 0x5555555544444444], 3526372315594014912, 1085102592520621068, 3746770585318640844, 3)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound90 : excluded 0xffffffffcccccccc target 5 nodeState90 :=
  joinSelected (ps := []) (codes := (readCodes 25 0x1c769c1c71d71c769c1c769c1d88231d882369c1c769c1c7087797797ba74dcb979079074a3)) (by decide) (by decide) (by decide +kernel) (show verifiedNodes 0xffffffffcccccccc target 4 [] from True.intro)

def group88_2States : List Position := (readCodes 2 0xb43743).map (stepNumber 0xffffffffcccccccc nodeState88)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group88_2 : verifiedNodes 0xffffffffcccccccc target 5 group88_2States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 3 [2083, 1157, 199, 1152], .cut 8 [1124, 166, 1120]] (by decide +kernel)

def nodeState91 : Position := ([0xcccccccc, 0xffffff00cccccc, 0xf0f0f0f0c0c0c0c, 0x1155115500444444, 0x333333330000cccc, 0x5555555544444444], 1248923528439546948, 3746770585318640844, 6148914690950186052, 0)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound91 : excluded 0xffffffffcccccccc target 5 nodeState91 :=
  joinSelected (ps := []) (codes := (readCodes 17 0x1c78231d88231d84d80870874d8797797ba74dcb979079074e4)) (by decide) (by decide) (by decide +kernel) (show verifiedNodes 0xffffffffcccccccc target 4 [] from True.intro)

def group88_3States : List Position := (readCodes 1 0xb54).map (stepNumber 0xffffffffcccccccc nodeState88)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group88_3 : verifiedNodes 0xffffffffcccccccc target 5 group88_3States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 42 [133, 1088, 2053]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound88 : excluded 0xffffffffcccccccc target 6 nodeState88 :=
  joinSelected (ps := (group88_0States ++ ([nodeState89] ++ (group88_1States ++ ([nodeState90] ++ (group88_2States ++ ([nodeState91] ++ (group88_3States ++ [])))))))) (codes := (readCodes 123 0x1c71c7ba769c69cba71c71c700069c69c1d81c71c782369c69c8231c71c71d869c1d700000082b4d869c4980871c708708769c0874d81c70c7bab000ba3087ba7087087000087babba7ba74978230970871d80870878230874971d848787a1c71c700069c69c0001c71c787a69c69c000ba779787a00079787aba7ba70000000000001d81d887a00087a87a1d81d8000000e2300008708787afbbfab87a087087000fbbbbb6bb000b97907ba79079070009076bbba7ba7)) (by decide) (by decide) (by decide +kernel) (verified_append group88_0 (verified_append (show verifiedNodes 0xffffffffcccccccc target 5 [nodeState89] from ⟨nodeBound89, True.intro⟩) (verified_append group88_1 (verified_append (show verifiedNodes 0xffffffffcccccccc target 5 [nodeState90] from ⟨nodeBound90, True.intro⟩) (verified_append group88_2 (verified_append (show verifiedNodes 0xffffffffcccccccc target 5 [nodeState91] from ⟨nodeBound91, True.intro⟩) (verified_append group88_3 (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro))))))))

def group85_2States : List Position := (readCodes 25 0xd52952c52f42b42e42d42c42842f32b32e32d32c32832f51b51e51d51c51851f41e41a41d41).map (stepNumber 0xffffffffcccccccc nodeState85)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group85_2 : verifiedNodes 0xffffffffcccccccc target 6 group85_2States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 80 [100, 1088], .cut 8 [1124, 166, 1120], .cut 8 [1124, 166, 1120], .cut 80 [100, 1088], .cut 41 [1124, 166, 1120], .cut 41 [1124, 166, 1120], .cut 83 [133, 1088], .cut 56 [1124, 166, 1120], .cut 42 [133, 1088], .cut 80 [100, 1088], .cut 6 [67, 166, 1120], .cut 43 [3236, 1088], .cut 13 [1124, 166, 1120], .cut 43 [3236, 1088], .cut 6 [3139, 166, 1120], .cut 43 [3236, 1088], .cut 1 [133, 1088], .cut 1 [133, 1088, 1190], .cut 1 [1124, 166, 1120], .cut 82 [3109], .cut 1 [133, 1088], .cut 1 [1124, 166, 1120], .cut 43 [3236, 1088], .cut 45 [133, 1088], .cut 45 [133, 1088]] (by decide +kernel)

def nodeState92 : Position := ([0xcccccccc, 0xaaaaaa00888888, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x333333330000cccc, 0x5555555544444444], 48038393170921608, 72057589756382412, 6148914690950186052, 2)

def group92_0States : List Position := (readCodes 13 0x951551b41841b31831721a21921521121710510).map (stepNumber 0xffffffffcccccccc nodeState92)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group92_0 : verifiedNodes 0xffffffffcccccccc target 5 group92_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 36 [133, 1088], .cut 36 [133, 1088], .cut 15 [133, 1088], .cut 15 [2051, 166, 1120], .cut 15 [133, 1088], .cut 3 [2052, 166, 1120], .cut 41 [1124, 2080, 199, 1152], .cut 46 [133, 1088], .cut 46 [133, 1088], .cut 36 [128, 166, 1120], .cut 84 [133, 1088], .cut 45 [133, 1088], .cut 56 [133, 1088, 1094]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound92 : excluded 0xffffffffcccccccc target 6 nodeState92 :=
  joinSelected (ps := (group92_0States ++ [])) (codes := (readCodes 87 0x1d8a3a1d878f69c78f78fa3a78f1d869c1d84d869c4d80877a008708769c0874d87a04d849782309708778f08708782308749778f4870000001c70001d81d8a7a78f78fa7a1d81d800078f78f0004d84d8a7a087087a7a4d84d8000087087a7a0004dc000797797000000000a7a7977979070009074e4a7a4e44e40004e4907a7a907)) (by decide) (by decide) (by decide +kernel) (verified_append group92_0 (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro))

def group85_3States : List Position := (readCodes 3 0xc43f52e52).map (stepNumber 0xffffffffcccccccc nodeState85)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group85_3 : verifiedNodes 0xffffffffcccccccc target 6 group85_3States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 43 [3236, 1088], .cut 34 [1124, 166, 1120], .cut 85 [1124, 166, 1120]] (by decide +kernel)

end Rowsffffffffcccccccch11

end SixInput128114
