import RowSlice0316

namespace SixInput128114
open SynthesisBounds TableRestriction

namespace Rowsffffffffcccccccch11
def group491_0States : List Position := (readCodes 2 0x251151).map (stepNumber 0xffffffffcccccccc nodeState491)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group491_0 : verifiedNodes 0xffffffffcccccccc target 5 group491_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 34 [2117, 1088], .cut 4 [2052, 2150, 1120]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound491 : excluded 0xffffffffcccccccc target 6 nodeState491 :=
  joinSelected (ps := (group491_0States ++ [])) (codes := (readCodes 25 0x1c73cf8233cf864864823823864866babbab866797797ba74dc78f00000078fb0f907907b0f)) (by decide) (by decide) (by decide +kernel) (verified_append group491_0 (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound488 : excluded 0xffffffffcccccccc target 7 nodeState488 :=
  joinSelected (ps := (group488_0States ++ ([nodeState489] ++ (group488_1States ++ ([nodeState490] ++ (group488_2States ++ ([nodeState491] ++ []))))))) (codes := (readCodes 102 0x8641c71c782369c69c8231c71c786469c69c0003cf3cf0001c71c70003cf3cf0001c71c7000000a2b86669c69cbab1c71c7bab69c69c8661c71c7bab823823866927866866823087bab927087866000866a6e000a6ea6e000a6e8660008664dc1c71c7ba73cf3cfba71c71c74dc3cf3cf0000007971d80001d878f00078f78f00078f1d80001d8907000907b0f000b0fb0f000b0f907000907)) (by decide) (by decide) (by decide +kernel) (verified_append group488_0 (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState489] from ⟨nodeBound489, True.intro⟩) (verified_append group488_1 (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState490] from ⟨nodeBound490, True.intro⟩) (verified_append group488_2 (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState491] from ⟨nodeBound491, True.intro⟩) (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro)))))))

def group456_10States : List Position := (readCodes 1 0xc52).map (stepNumber 0xffffffffcccccccc nodeState456)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group456_10 : verifiedNodes 0xffffffffcccccccc target 7 group456_10States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 41 [2117, 1088]] (by decide +kernel)

def nodeState492 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x33333333c0c0c0c0, 0x5555555544444444, 0x55ff55ff44cc44cc], 6196766167144350924, 71777214291247308, 6148914690950186052, 1)

def group492_0States : List Position := (readCodes 13 0x553b62762b52652761661561461760660560460).map (stepNumber 0xffffffffcccccccc nodeState492)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group492_0 : verifiedNodes 0xffffffffcccccccc target 6 group492_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 136 [2117, 1088], .cut 36 [2117, 1088], .cut 35 [2117, 1088], .cut 36 [2117, 1088], .cut 3 [4, 2150, 1120], .cut 45 [2117, 1088], .cut 3 [2052, 2150, 1120], .cut 108 [2117, 1088], .cut 56 [2117, 1088], .cut 106 [2117, 1088], .cut 1 [2117, 1088, 3141], .cut 106 [2117, 1088], .cut 27 [2117, 1088, 3141]] (by decide +kernel)

def nodeState493 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x33333333c0c0c0c0, 0x5050505040404040, 0x55ff55ff44cc44cc], 5787213826776645696, 1085102592520621068, 6148914690950186052, 3)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound493 : excluded 0xffffffffcccccccc target 6 nodeState493 :=
  joinSelected (ps := []) (codes := (readCodes 26 0x3cfa2c69c82369c1c79271c782369c82669ca6ebab1c77971c71cf1c778f1c71d71c79071c7d18)) (by decide) (by decide) (by decide +kernel) (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro)

def group492_1States : List Position := (readCodes 4 0x763663563463).map (stepNumber 0xffffffffcccccccc nodeState492)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group492_1 : verifiedNodes 0xffffffffcccccccc target 6 group492_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 54 [2117, 1088], .cut 27 [2117, 1088], .cut 46 [2117, 1088], .cut 27 [2117, 1088]] (by decide +kernel)

def nodeState494 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x1111111140404040, 0x33333333c0c0c0c0, 0x55ff55ff44cc44cc], 1229782939038924864, 3689348817116774592, 6148914690950186052, 0)

def nodeState495 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0x1f1f1f1f4c4c4c4c, 0x33333333c0c0c0c0, 0x55ff55ff44cc44cc], 2242545358738312268, 1085102592520621068, 1229782939038924864, 1)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound495 : excluded 0xffffffffcccccccc target 5 nodeState495 :=
  joinSelected (ps := []) (codes := (readCodes 24 0x2cf08708769c3cf1c71c7bac0871c70874981c77971c71cf1c778f1c71d71c78071c7c18)) (by decide) (by decide) (by decide +kernel) (show verifiedNodes 0xffffffffcccccccc target 4 [] from True.intro)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound494 : excluded 0xffffffffcccccccc target 6 nodeState494 :=
  joinSelected (ps := ([nodeState495] ++ [])) (codes := (readCodes 22 0xa6c69c86369c3cf8238261c70001c71c77971c71cf1c778f1c71d71c79071c7d18)) (by decide) (by decide) (by decide +kernel) (verified_append (show verifiedNodes 0xffffffffcccccccc target 5 [nodeState495] from ⟨nodeBound495, True.intro⟩) (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro))

def nodeState496 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x2222222280808080, 0x33333333c0c0c0c0, 0x55ff55ff44cc44cc], 2459565878077849728, 3689348817116774592, 6148914690950186052, 2)

def group496_0States : List Position := (readCodes 1 0x364).map (stepNumber 0xffffffffcccccccc nodeState496)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group496_0 : verifiedNodes 0xffffffffcccccccc target 5 group496_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 8 [2117, 1088]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound496 : excluded 0xffffffffcccccccc target 6 nodeState496 :=
  joinSelected (ps := (group496_0States ++ [])) (codes := (readCodes 25 0xa2c69c82369c0001c71c73cf863bab1c78261c71c71cf1c77971c71d71c778f1c7d181c7907)) (by decide) (by decide) (by decide +kernel) (verified_append group496_0 (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro))

def nodeState497 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x1133113340c040c0, 0x33333333c0c0c0c0, 0x5555555544444444], 1239353234284363968, 3689348817116774592, 6196766167144350924, 0)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound497 : excluded 0xffffffffcccccccc target 6 nodeState497 :=
  joinSelected (ps := []) (codes := (readCodes 21 0x1c73cf1c769c823bab866866bab4dc7977974dc2dc78f78f2dc0a39079070a3)) (by decide) (by decide) (by decide +kernel) (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro)

def group492_2States : List Position := (readCodes 2 0x664564).map (stepNumber 0xffffffffcccccccc nodeState492)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group492_2 : verifiedNodes 0xffffffffcccccccc target 6 group492_2States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 46 [2117, 1088], .cut 106 [2117, 1088]] (by decide +kernel)

def nodeState498 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x33333333c0c0c0c0, 0x44cc44cc040c040c, 0x5555555544444444], 4957412932859986956, 3689348817116774592, 6196766167144350924, 3)

def group498_0States : List Position := (readCodes 3 0x165251151).map (stepNumber 0xffffffffcccccccc nodeState498)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group498_0 : verifiedNodes 0xffffffffcccccccc target 5 group498_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 108 [2117, 1088], .cut 14 [2117, 1088], .cut 8 [2117, 1088]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound498 : excluded 0xffffffffcccccccc target 6 nodeState498 :=
  joinSelected (ps := (group498_0States ++ [])) (codes := (readCodes 21 0x69c1c70001c7823866babbab8667974dcba779778f00000078f9070a30a3907)) (by decide) (by decide) (by decide +kernel) (verified_append group498_0 (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro))

def group492_3States : List Position := (readCodes 2 0xb65765).map (stepNumber 0xffffffffcccccccc nodeState492)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group492_3 : verifiedNodes 0xffffffffcccccccc target 6 group492_3States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 1 [2051, 2150, 1120], .cut 56 [2117, 1088]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound492 : excluded 0xffffffffcccccccc target 7 nodeState492 :=
  joinSelected (ps := (group492_0States ++ ([nodeState493] ++ (group492_1States ++ ([nodeState494] ++ ([nodeState496] ++ ([nodeState497] ++ (group492_2States ++ ([nodeState498] ++ (group492_3States ++ [])))))))))) (codes := (readCodes 96 0x3cfa6c000a6c823000823823000823a6c000a6c8641c71c78230008238231c71c7864000863a6e000a6e866000866866000866a6e000a6e866000826bab1c71c7bab000bab8661c71c7bab823823866927866866823087bab9270870000004dc0001c71c77970007972dc0002dc78f00078f78f00078f2dc0002dc2ec0002ec9070009079070009072ec0002ec)) (by decide) (by decide) (by decide +kernel) (verified_append group492_0 (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState493] from ⟨nodeBound493, True.intro⟩) (verified_append group492_1 (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState494] from ⟨nodeBound494, True.intro⟩) (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState496] from ⟨nodeBound496, True.intro⟩) (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState497] from ⟨nodeBound497, True.intro⟩) (verified_append group492_2 (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState498] from ⟨nodeBound498, True.intro⟩) (verified_append group492_3 (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro))))))))))

end Rowsffffffffcccccccch11

end SixInput128114
