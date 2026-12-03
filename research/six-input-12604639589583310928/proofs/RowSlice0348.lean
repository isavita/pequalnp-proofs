import RowSlice0347

namespace SixInput128114
open SynthesisBounds TableRestriction

namespace Rowsffffffffcccccccch11
def group669_0States : List Position := (readCodes 5 0x273173073363163).map (stepNumber 0xffffffffcccccccc nodeState669)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group669_0 : verifiedNodes 0xffffffffcccccccc target 6 group669_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 36 [1061, 2177], .cut 26 [1061, 1060], .cut 36 [3141, 1094], .cut 36 [1061, 2177], .cut 36 [1061]] (by decide +kernel)

def nodeState670 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x33333333cccccccc, 0x50f050f044cc44cc, 0x5555555544444444], 5832250510321403084, 1085102592318504960, 6196766167144350924, 3)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound670 : excluded 0xffffffffcccccccc target 6 nodeState670 :=
  joinSelected (ps := []) (codes := (readCodes 36 0x1c73cf1c7e3a1c78231c78638239279278234980870870c7a6e0870878668230870879274dc797797c7a2dc78f78f2dc3ee9079073ee)) (by decide) (by decide) (by decide +kernel) (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro)

def group669_1States : List Position := (readCodes 2 0x374074).map (stepNumber 0xffffffffcccccccc nodeState669)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group669_1 : verifiedNodes 0xffffffffcccccccc target 6 group669_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 22 [98, 1094], .cut 27 [3141, 1094]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound669 : excluded 0xffffffffcccccccc target 7 nodeState669 :=
  joinSelected (ps := (group669_0States ++ ([nodeState670] ++ (group669_1States ++ [])))) (codes := (readCodes 45 0x3cfa6c823823a6c1c78231c78630000870870004980870870c78230870879270000000000000001c70001c78239278239278664dc1c77972dc78f78f2dc3ee9079073ee)) (by decide) (by decide) (by decide +kernel) (verified_append group669_0 (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState670] from ⟨nodeBound670, True.intro⟩) (verified_append group669_1 (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro))))

def group662_6States : List Position := (readCodes 1 0xe62).map (stepNumber 0xffffffffcccccccc nodeState662)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group662_6 : verifiedNodes 0xffffffffcccccccc target 7 group662_6States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 56 [3141, 1094]] (by decide +kernel)

def nodeState671 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f00000000, 0xf0f0f0f0c0c0c0c, 0x33333333cccccccc, 0x5500550044004400, 0x5555555544444444], 6124988952853103616, 71777214291247308, 6148914690950186052, 3)

def group671_0States : List Position := (readCodes 6 0x373173363263163063).map (stepNumber 0xffffffffcccccccc nodeState671)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group671_0 : verifiedNodes 0xffffffffcccccccc target 6 group671_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 26 [1061], .cut 182 [1061], .cut 26 [3141, 1094], .cut 26 [1061, 3108], .cut 36 [1061, 1153], .cut 26 [1061, 3108]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound671 : excluded 0xffffffffcccccccc target 7 nodeState671 :=
  joinSelected (ps := (group671_0States ++ [])) (codes := (readCodes 43 0x3cf1c78231c7863823a2ba2b8234980870870c708728f28f0878230870879270001c70001c70000000000008239278239278667971d878f78f1d8907b0fb0f907)) (by decide) (by decide) (by decide +kernel) (verified_append group671_0 (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro))

def group662_7States : List Position := (readCodes 25 0xf54b54e54d54c54854f63b63e63a63d63963c63863f53b53e53a53d53953c53853f43b43743).map (stepNumber 0xffffffffcccccccc nodeState662)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group662_7 : verifiedNodes 0xffffffffcccccccc target 7 group662_7States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 12 [1061], .cut 1 [69, 1094], .cut 12 [1061], .cut 1 [65, 1094], .cut 24 [3141, 1094], .cut 24 [1061, 1126], .cut 71 [1061], .cut 25 [3141, 1094], .cut 25 [3141, 1094], .cut 24 [1061], .cut 24 [3141, 1094], .cut 26 [1061], .cut 26 [3141, 1094], .cut 36 [1061], .cut 71 [1061], .cut 36 [1061], .cut 36 [3141, 1094], .cut 26 [1061], .cut 71 [1061], .cut 71 [1061], .cut 71 [1061], .cut 71 [1061], .cut 25 [3141, 1094], .cut 29 [3137], .cut 29 [3137]] (by decide +kernel)

def group662_8States : List Position := (readCodes 8 0xf65e65d65c65f64e64d64c64).map (stepNumber 0xffffffffcccccccc nodeState662)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group662_8 : verifiedNodes 0xffffffffcccccccc target 7 group662_8States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 26 [3141, 1094], .cut 27 [3141, 1094], .cut 22 [1061], .cut 22 [1061], .cut 29 [3137], .cut 36 [3141, 1094], .cut 120 [1061], .cut 120 [1061]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound662 : excluded 0xffffffffcccccccc target 8 nodeState662 :=
  joinSelected (ps := (group662_0States ++ ([nodeState663] ++ (group662_1States ++ ([nodeState664] ++ (group662_2States ++ ([nodeState665] ++ (group662_3States ++ ([nodeState667] ++ (group662_4States ++ ([nodeState668] ++ (group662_5States ++ ([nodeState669] ++ (group662_6States ++ ([nodeState671] ++ (group662_7States ++ (group662_8States ++ []))))))))))))))))) (codes := (readCodes 248 0x8641c71c7000823bb08230008231c71c7000864bb08630004d869c4980000871c708700008769c0870004d81c70c7000000823823000087927087000087823087000000927927000000e3ae3a0000001c71c7000000e3ae3a0000001c71c70000008238230000009279270000008238230000009279270000000008660004dc1c71c70007973cf3c70007971c71c70004dc3cf1cf000ba7823823000797a2b797000797823797000ba7a2ba230007970870870004dc28f08f0004dc08708700079728f287000797000797000c7a000c7a000c7a000c7a0007970007970001d81c71c700078f69c78f00078f1c71c70001d869c1d700000082382300078fc3378f00078f82378f000000c33c2300078f0870870002dc4970970002dc08708700078f49748700078f00078f000a7a000a7a000a7a000a7a00078f00078f00078fba77870001d87977870001d8ba71d800078f79778f0001e61c71c70009079269070009071c71c70001e6926d18000000000b8f)) (by decide) (by decide) (by decide +kernel) (verified_append group662_0 (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState663] from ⟨nodeBound663, True.intro⟩) (verified_append group662_1 (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState664] from ⟨nodeBound664, True.intro⟩) (verified_append group662_2 (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState665] from ⟨nodeBound665, True.intro⟩) (verified_append group662_3 (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState667] from ⟨nodeBound667, True.intro⟩) (verified_append group662_4 (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState668] from ⟨nodeBound668, True.intro⟩) (verified_append group662_5 (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState669] from ⟨nodeBound669, True.intro⟩) (verified_append group662_6 (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState671] from ⟨nodeBound671, True.intro⟩) (verified_append group662_7 (verified_append group662_8 (show verifiedNodes 0xffffffffcccccccc target 7 [] from True.intro)))))))))))))))))

def group661_1States : List Position := (readCodes 2 0xd50950).map (stepNumber 0xffffffffcccccccc nodeState661)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group661_1 : verifiedNodes 0xffffffffcccccccc target 8 group661_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 16 [3108], .cut 16 [3108]] (by decide +kernel)

def nodeState672 : Position := ([0x44444444, 0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f00000000, 0xf0f0f0f0c0c0c0c, 0x3333333300000000, 0x5555555544444444], 1145324612, 3435973836, 6148914690950186052, 0)

def group672_0States : List Position := (readCodes 14 0x850940540140b30a30930830b20a20920820b10710).map (stepNumber 0xffffffffcccccccc nodeState672)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group672_0 : verifiedNodes 0xffffffffcccccccc target 7 group672_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 120 [3232], .cut 1 [2053, 3174], .cut 33 [3141], .cut 34 [3141], .cut 34 [3141], .cut 33 [3141], .cut 8 [3141], .cut 134 [2051], .cut 134 [3], .cut 8 [3141], .cut 155 [], .cut 62 [3141], .cut 71 [5], .cut 26 [3141]] (by decide +kernel)

def nodeState673 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f00000000, 0xf0f0f0f0c0c0c0c, 0xf0f0f0f4c4c4c4c, 0x3333333300000000, 0x5555555544444444], 1085102593598573644, 1145324612, 1085102592520621068, 1)

def group673_0States : List Position := (readCodes 4 0x353343150240).map (stepNumber 0xffffffffcccccccc nodeState673)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group673_0 : verifiedNodes 0xffffffffcccccccc target 6 group673_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 12 [5, 1120], .cut 1 [3141, 1126], .cut 1 [69, 38, 1152], .cut 12 [5]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound673 : excluded 0xffffffffcccccccc target 7 nodeState673 :=
  joinSelected (ps := (group673_0States ++ [])) (codes := (readCodes 95 0x82469c82369c1c71c769c92682392782392769c0870870c70879278230874d8e3a69ce3a69c82392782392700000049c7977974dc79782b823797ba7797797ba708708f087287797c7ac7a7971d878f78f1d878f83382378f1d878f78f1d808709708748778fa7aa7a78f7877871d878f69c92669cfa01e6b8f0001e80000871e80a3797ba7797ba778f1e878fa7a)) (by decide) (by decide) (by decide +kernel) (verified_append group673_0 (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro))

def group672_1States : List Position := (readCodes 2 0xb50a50).map (stepNumber 0xffffffffcccccccc nodeState672)

end Rowsffffffffcccccccch11

end SixInput128114
