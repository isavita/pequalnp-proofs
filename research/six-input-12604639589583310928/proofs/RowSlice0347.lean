import RowSlice0346

namespace SixInput128114
open SynthesisBounds TableRestriction

namespace Rowsffffffffcccccccch11
def group663_0States : List Position := (readCodes 2 0x360140).map (stepNumber 0xffffffffcccccccc nodeState663)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group663_0 : verifiedNodes 0xffffffffcccccccc target 6 group663_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 155 [1061], .cut 16 [3108, 2085]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound663 : excluded 0xffffffffcccccccc target 7 nodeState663 :=
  joinSelected (ps := (group663_0States ++ [])) (codes := (readCodes 76 0x8248238238634d80870874d8823087087927e3a926e3a9268239278239278664dc7977974dc823797797a2308708f087287797c7ac7a7971d878f78f1d882378f78fc2308709708748778fa7aa7a78f7877871d878f1e6926d181c70000874d80874d80007974dc7974dc78f1d878f1d8907)) (by decide) (by decide) (by decide +kernel) (verified_append group663_0 (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro))

def group662_1States : List Position := (readCodes 4 0xc21f60e60d60).map (stepNumber 0xffffffffcccccccc nodeState662)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group662_1 : verifiedNodes 0xffffffffcccccccc target 7 group662_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 36 [3141, 1094], .cut 120 [1061], .cut 120 [1061], .cut 3 [3141, 1094]] (by decide +kernel)

def nodeState664 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xffffff00cccccc, 0xf0f0f0f00000000, 0xf0f0f0f0c0c0c0c, 0x33333333cccccccc, 0x5555555544444444], 72057589756382412, 281470681795788, 71777214291247308, 1)

def group664_0States : List Position := (readCodes 12 0x253053343243143043242142241141330030).map (stepNumber 0xffffffffcccccccc nodeState664)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group664_0 : verifiedNodes 0xffffffffcccccccc target 6 group664_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 0 [3141, 1094], .cut 7 [3141, 1094], .cut 7 [2148, 1094], .cut 6 [1124, 1094], .cut 9 [2179, 1094], .cut 8 [1124, 1094], .cut 53 [1061], .cut 7 [2148, 1094], .cut 53 [1155, 1094], .cut 53 [3141, 1094], .cut 6 [67, 3174, 1127], .cut 13 [1093, 1094]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound664 : excluded 0xffffffffcccccccc target 7 nodeState664 :=
  joinSelected (ps := (group664_0States ++ [])) (codes := (readCodes 77 0x1c78231c78634980870870c7823087087927e3a1c7e3a1c78239278239278661c769c1c769c823e3b823e3b0870000870000000000000001c73c71c71cf82382b823a2308708f087287ba7000000ba77971c769c1c71d78231d81d8c230870970874871d80000001d878fba71d8000907907000)) (by decide) (by decide) (by decide +kernel) (verified_append group664_0 (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro))

def group662_2States : List Position := (readCodes 21 0xc61f51b51e51d51c51851f41e41d41c41f31731e31631d31531c31431f21e21).map (stepNumber 0xffffffffcccccccc nodeState662)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group662_2 : verifiedNodes 0xffffffffcccccccc target 7 group662_2States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 3 [3141, 1094], .cut 3 [3141, 1094], .cut 6 [1061], .cut 6 [3141, 1094], .cut 7 [1061], .cut 71 [1061], .cut 6 [1061], .cut 6 [3141, 1094], .cut 6 [3141, 1094], .cut 6 [3141, 1094], .cut 6 [3141, 1094], .cut 13 [1093, 1094], .cut 6 [3141, 1094], .cut 6 [3141, 1094], .cut 29 [3137], .cut 29 [3137], .cut 7 [3141, 1094], .cut 2 [3141, 1094], .cut 71 [1061], .cut 71 [1061], .cut 33 [3141, 1094]] (by decide +kernel)

def nodeState665 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f00000000, 0xf0f0f0f0c0c0c0c, 0x33333333cccccccc, 0x5555555544444444, 0x5555ffff4444cccc], 6149102338071383244, 281470681795788, 6148914690950186052, 1)

def group665_0States : List Position := (readCodes 7 0x273173073363163370070).map (stepNumber 0xffffffffcccccccc nodeState665)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group665_0 : verifiedNodes 0xffffffffcccccccc target 6 group665_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 0 [3141, 1094], .cut 36 [3141, 1094], .cut 36 [1061, 2209], .cut 26 [1061, 1061], .cut 36 [3141, 1094], .cut 36 [1061, 2209], .cut 36 [1061]] (by decide +kernel)

def nodeState666 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x33333333cccccccc, 0x5050f0f04444cccc, 0x5555555544444444], 5787390435899264204, 1085102592318504960, 6149102338071383244, 3)

def group666_0States : List Position := (readCodes 2 0x350050).map (stepNumber 0xffffffffcccccccc nodeState666)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group666_0 : verifiedNodes 0xffffffffcccccccc target 5 group666_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 34 [133, 1094], .cut 36 [1061, 1126]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound666 : excluded 0xffffffffcccccccc target 6 nodeState666 :=
  joinSelected (ps := (group666_0States ++ [])) (codes := (readCodes 36 0x1c769c1c7e3a1c78231c78638239279278234d80870870c74d80870874d88230870879274dc7977974dc1d878f78fa7a000907907000)) (by decide) (by decide) (by decide +kernel) (verified_append group666_0 (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound665 : excluded 0xffffffffcccccccc target 7 nodeState665 :=
  joinSelected (ps := (group665_0States ++ ([nodeState666] ++ []))) (codes := (readCodes 61 0x69cc74823823c741c78231c78634d80870874d84d80870870c78230870879270000000000000001c70001c78239278239278664dc7977974dc1c73c71c71cf823797797a2308708f087287797c7ac7a7971d81c778f000907907000)) (by decide) (by decide) (by decide +kernel) (verified_append group665_0 (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState666] from ⟨nodeBound666, True.intro⟩) (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro)))

def group662_3States : List Position := (readCodes 11 0xc42f32732e32632d32532c32432f61e61).map (stepNumber 0xffffffffcccccccc nodeState662)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group662_3 : verifiedNodes 0xffffffffcccccccc target 7 group662_3States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 15 [3141, 1094], .cut 34 [3141, 1094], .cut 8 [1061], .cut 50 [3141, 1094], .cut 9 [1061], .cut 71 [1061], .cut 8 [1061], .cut 8 [3141, 1094], .cut 9 [1061], .cut 9 [3141, 1094], .cut 50 [3141, 1094]] (by decide +kernel)

def nodeState667 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f00000000, 0xf0f0f0f0c0c0c0c, 0xfff0fff0ccc0ccc, 0x33333333cccccccc, 0x5555555544444444], 1152657617735912652, 71777214291247308, 1085102592520621068, 1)

def group667_0States : List Position := (readCodes 3 0x265065353).map (stepNumber 0xffffffffcccccccc nodeState667)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group667_0 : verifiedNodes 0xffffffffcccccccc target 6 group667_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 8 [69, 1094], .cut 78 [34], .cut 9 [1061, 3174]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound667 : excluded 0xffffffffcccccccc target 7 nodeState667 :=
  joinSelected (ps := (group667_0States ++ [])) (codes := (readCodes 50 0x1c78231c78631c73cf1c73cf8230008230004980870870c782308708792728fe3a1c7e3a1c78239278239270008661c73cf1c73cf8234dc4dca237970874dc78f1d81d878fb0f907907b0f)) (by decide) (by decide) (by decide +kernel) (verified_append group667_0 (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro))

def group662_4States : List Position := (readCodes 1 0xe42).map (stepNumber 0xffffffffcccccccc nodeState662)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group662_4 : verifiedNodes 0xffffffffcccccccc target 7 group662_4States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 8 [3141, 1094]] (by decide +kernel)

def nodeState668 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf000f000c000c00, 0xf0f0f0f00000000, 0xf0f0f0f0c0c0c0c, 0x33333333cccccccc, 0x5555555544444444], 1080880403444665344, 71777214291247308, 1085102592520621068, 3)

def group668_0States : List Position := (readCodes 6 0x343243143043230130).map (stepNumber 0xffffffffcccccccc nodeState668)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group668_0 : verifiedNodes 0xffffffffcccccccc target 6 group668_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 9 [3141, 1094], .cut 12 [1061], .cut 50 [3141, 1094], .cut 8 [1061], .cut 8 [69, 1094], .cut 8 [1061]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound668 : excluded 0xffffffffcccccccc target 7 nodeState668 :=
  joinSelected (ps := (group668_0States ++ [])) (codes := (readCodes 51 0x1c78231c78634980870870c7823087087927e3a1c7e3a1c782392782392786669c1c769c1c7a2b823a2b82328f0000000000001c73c71c71cf823797797b274dc78f2dc2dc78f907000000907)) (by decide) (by decide) (by decide +kernel) (verified_append group668_0 (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro))

def group662_5States : List Position := (readCodes 5 0xc62f52e52d52c52).map (stepNumber 0xffffffffcccccccc nodeState662)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group662_5 : verifiedNodes 0xffffffffcccccccc target 7 group662_5States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 81 [3141, 1094], .cut 9 [3141, 1094], .cut 8 [3141, 1094], .cut 134 [1061], .cut 41 [3141, 1094]] (by decide +kernel)

def nodeState669 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f00000000, 0xf0f0f0f0c0c0c0c, 0x33333333cccccccc, 0x5555555544444444, 0x55ff55ff44cc44cc], 6196766167144350924, 71777214291247308, 6148914690950186052, 1)

end Rowsffffffffcccccccch11

end SixInput128114
