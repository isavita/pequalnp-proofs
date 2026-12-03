import RowSlice0294

namespace SixInput128114
open SynthesisBounds TableRestriction

namespace Rowsffffffffcccccccch11
def nodeState364 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0xf0f0f0fcccccccc, 0x33333333cccccccc, 0x5555555544444444], 3689348817318890700, 3435973836, 3689348813882916864, 1)

def group364_0States : List Position := (readCodes 12 0xc21f60b60e60a60d60960c60860f50b50750).map (stepNumber 0xffffffffcccccccc nodeState364)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group364_0 : verifiedNodes 0xffffffffcccccccc target 7 group364_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 1 [1093], .cut 1 [1093, 1094], .cut 1 [1093, 1094], .cut 28 [1061], .cut 28 [1061], .cut 36 [1093, 1094], .cut 36 [1093, 1094], .cut 155 [1061], .cut 155 [1061], .cut 155 [1061], .cut 155 [1061], .cut 3 [1093, 1094]] (by decide +kernel)

def nodeState365 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xffffff00cccccc, 0xf0f0f0f0c0c0c0c, 0xf0f0f0fcccccccc, 0x33333333cccccccc, 0x5555555544444444], 72057589756382412, 281470681795788, 71777214291247308, 1)

def group365_0States : List Position := (readCodes 10 0x243043252152351051330230130030).map (stepNumber 0xffffffffcccccccc nodeState365)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group365_0 : verifiedNodes 0xffffffffcccccccc target 6 group365_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 0 [1093, 1094], .cut 7 [1093, 1094], .cut 0 [1093, 1094], .cut 7 [1093, 1094], .cut 6 [133, 1157, 1127], .cut 7 [2148, 1094], .cut 9 [2179, 1094], .cut 8 [1124, 1094], .cut 6 [67, 1126, 1127], .cut 13 [3141, 1094]] (by decide +kernel)

def nodeState366 : Position := ([0xcccccccc, 0xffff0000cccc, 0xf0f0f00cccccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x33333333cccccccc, 0x5555555544444444], 4238681763007692, 72057589756382412, 1085102595754478796, 0)

def group366_0States : List Position := (readCodes 4 0x132021120020).map (stepNumber 0xffffffffcccccccc nodeState366)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group366_0 : verifiedNodes 0xffffffffcccccccc target 5 group366_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 8 [133, 1094], .cut 53 [1061], .cut 6 [133, 1094], .cut 9 [2179, 1094]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound366 : excluded 0xffffffffcccccccc target 6 nodeState366 :=
  joinSelected (ps := (group366_0States ++ [])) (codes := (readCodes 36 0x1c78231c78634980870870c78230870879271c769c1c769c823927823927087866087fbb797797000ba778f78f1d8000907907000000)) (by decide) (by decide) (by decide +kernel) (verified_append group366_0 (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro))

def group365_1States : List Position := (readCodes 3 0x353253153).map (stepNumber 0xffffffffcccccccc nodeState365)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group365_1 : verifiedNodes 0xffffffffcccccccc target 6 group365_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 7 [1061], .cut 53 [3205, 1094], .cut 7 [2148, 1094]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound365 : excluded 0xffffffffcccccccc target 7 nodeState365 :=
  joinSelected (ps := (group365_0States ++ ([nodeState366] ++ (group365_1States ++ [])))) (codes := (readCodes 77 0x1c78231c78631c79261c79268239278239274980870870c78230870879278661c769c1c769c823e3b823e3b0000000000000870000870001c73c71c71cf82382b823a23ba7000000ba708708f0872877971c769c1c71d78231d81d8c230001d81d800008709708748778fba71d8000000000000)) (by decide) (by decide) (by decide +kernel) (verified_append group365_0 (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState366] from ⟨nodeBound366, True.intro⟩) (verified_append group365_1 (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro))))

def group364_1States : List Position := (readCodes 25 0xc61f51b51e51d51c51851f41b41741341e41641d41541c41841441041f31e31d31c31f21e21).map (stepNumber 0xffffffffcccccccc nodeState364)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group364_1 : verifiedNodes 0xffffffffcccccccc target 7 group364_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 3 [1093, 1094], .cut 3 [1093, 1094], .cut 6 [1093, 1094], .cut 13 [3141, 1094], .cut 6 [1093, 1094], .cut 6 [1093, 1094], .cut 6 [133, 1094], .cut 6 [133, 1094], .cut 65 [1061], .cut 65 [1061], .cut 7 [1061], .cut 7 [1093, 1094], .cut 6 [3205, 1094], .cut 2 [1093, 1094], .cut 7 [1061], .cut 7 [1061], .cut 65 [1061], .cut 65 [1061], .cut 67 [1061], .cut 67 [1061], .cut 7 [1093, 1094], .cut 2 [1093, 1094], .cut 20 [1061], .cut 20 [1061], .cut 33 [1093, 1094]] (by decide +kernel)

def nodeState367 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0xf0f0f0fcccccccc, 0x33333333cccccccc, 0x5555555544444444, 0x5555ffff4444cccc], 6149102338071383244, 281470681795788, 6148914690950186052, 1)

def group367_0States : List Position := (readCodes 4 0x370270170070).map (stepNumber 0xffffffffcccccccc nodeState367)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group367_0 : verifiedNodes 0xffffffffcccccccc target 6 group367_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 0 [1093, 1094], .cut 36 [1093, 1094], .cut 0 [1093, 1094], .cut 36 [1093, 1094]] (by decide +kernel)

def nodeState368 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0x5050f0f4444cccc, 0xf0f0f0f0c0c0c0c, 0x33333333cccccccc, 0x5555555544444444], 361711903317478604, 1085102595754478796, 6149102338071383244, 0)

def group368_0States : List Position := (readCodes 3 0x31130030).map (stepNumber 0xffffffffcccccccc nodeState368)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group368_0 : verifiedNodes 0xffffffffcccccccc target 5 group368_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 34 [133, 1094], .cut 36 [1093, 1094], .cut 6 [133, 1094]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound368 : excluded 0xffffffffcccccccc target 6 nodeState368 :=
  joinSelected (ps := (group368_0States ++ [])) (codes := (readCodes 28 0x1c78231c78631c769c1c79268239278239270874d80874d84dc7977974dc1d878f78f000907907000000)) (by decide) (by decide) (by decide +kernel) (verified_append group368_0 (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro))

def group367_1States : List Position := (readCodes 3 0x374274174).map (stepNumber 0xffffffffcccccccc nodeState367)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group367_1 : verifiedNodes 0xffffffffcccccccc target 6 group367_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 36 [1061], .cut 36 [2176, 1094], .cut 36 [1061, 1126]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound367 : excluded 0xffffffffcccccccc target 7 nodeState367 :=
  joinSelected (ps := (group367_0States ++ ([nodeState368] ++ (group367_1States ++ [])))) (codes := (readCodes 61 0x69cc74823823c741c78231c78630000000000001c79261c79268239278239274d80870874d84d80870870c78230870879278664dc7977974dc1c73c71c71cf823797797a23ba7797797ba708708f0872871d81c778f000000000000)) (by decide) (by decide) (by decide +kernel) (verified_append group367_0 (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState368] from ⟨nodeBound368, True.intro⟩) (verified_append group367_1 (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro))))

def group364_2States : List Position := (readCodes 3 0xc32f61e61).map (stepNumber 0xffffffffcccccccc nodeState364)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group364_2 : verifiedNodes 0xffffffffcccccccc target 7 group364_2States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 15 [1093, 1094], .cut 34 [1093, 1094], .cut 50 [1093, 1094]] (by decide +kernel)

def nodeState369 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0xf0f0f0fcccccccc, 0xfff0fff0ccc0ccc, 0x33333333cccccccc, 0x5555555544444444], 1152657617735912652, 71777214291247308, 1085102592520621068, 1)

def group369_0States : List Position := (readCodes 10 0x354254154054342042350250150050).map (stepNumber 0xffffffffcccccccc nodeState369)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group369_0 : verifiedNodes 0xffffffffcccccccc target 6 group369_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 51 [1093, 1094], .cut 8 [1093, 1094], .cut 65 [2146, 1094], .cut 9 [1093, 1094], .cut 8 [1061], .cut 9 [2115, 1094], .cut 8 [1061], .cut 8 [1093, 1094], .cut 8 [2117, 1094], .cut 8 [1061]] (by decide +kernel)

def nodeState370 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0x33303330ccc0ccc, 0xf0f0f0f0c0c0c0c, 0xf0f0f0fcccccccc, 0x5555555544444444], 230531523718941900, 1152657617735912652, 3689348817318890700, 0)

def group370_0States : List Position := (readCodes 1 0x130).map (stepNumber 0xffffffffcccccccc nodeState370)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group370_0 : verifiedNodes 0xffffffffcccccccc target 5 group370_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 1 [1061, 1126]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound370 : excluded 0xffffffffcccccccc target 6 nodeState370 :=
  joinSelected (ps := (group370_0States ++ [])) (codes := (readCodes 24 0x1c73cf1c73cf92782382392708728f0879277977974dca2378f1d81d878f0a30a3000823)) (by decide) (by decide) (by decide +kernel) (verified_append group370_0 (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro))

def group369_1States : List Position := (readCodes 1 0x265).map (stepNumber 0xffffffffcccccccc nodeState369)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group369_1 : verifiedNodes 0xffffffffcccccccc target 6 group369_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 9 [1061, 1126]] (by decide +kernel)

end Rowsffffffffcccccccch11

end SixInput128114
