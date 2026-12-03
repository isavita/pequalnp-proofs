import RowSlice0288

namespace SixInput128114
open SynthesisBounds TableRestriction

namespace Rowsffffffffcccccccch11
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound334 : excluded 0xffffffffcccccccc target 6 nodeState334 :=
  joinSelected (ps := ([nodeState335] ++ [])) (codes := (readCodes 22 0x3cf0870870c73cf1c73cf1c7927000087ba3087ba708778f087487087b0f0871e4)) (by decide) (by decide) (by decide +kernel) (verified_append (show verifiedNodes 0xffffffffcccccccc target 5 [nodeState335] from ⟨nodeBound335, True.intro⟩) (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro))

def group331_1States : List Position := (readCodes 4 0xb65865754a54).map (stepNumber 0xffffffffcccccccc nodeState331)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group331_1 : verifiedNodes 0xffffffffcccccccc target 6 group331_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 149 [2149, 1088], .cut 149 [2149, 1088], .cut 152 [34], .cut 153 [1059, 3]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound331 : excluded 0xffffffffcccccccc target 7 nodeState331 :=
  joinSelected (ps := (group331_0States ++ ([nodeState332] ++ ([nodeState334] ++ (group331_1States ++ []))))) (codes := (readCodes 87 0x3cf3cf9271c71c79273cf3cf0001c71c74d869c4980871c708708769c0874d81c70c708700008700092792700000092300069c69c0001c71c700069c69c0001c71c700000082300000028fba7000ba7c7a000c7ac7a000c7aba7000ba778f00078f2dc0002dc2dc0002dc78f00078fb0f000b0f000000000000000000b0f000b0f)) (by decide) (by decide) (by decide +kernel) (verified_append group331_0 (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState332] from ⟨nodeBound332, True.intro⟩) (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState334] from ⟨nodeBound334, True.intro⟩) (verified_append group331_1 (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro)))))

def nodeState336 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x33333333cc00cc00, 0x3f3f3f3fcc0ccc0c, 0x5555555544444444], 4557430891161111564, 1085102592520621068, 3689348817305521152, 1)

def group336_0States : List Position := (readCodes 13 0x643752652552452751651551451750650550450).map (stepNumber 0xffffffffcccccccc nodeState336)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group336_0 : verifiedNodes 0xffffffffcccccccc target 6 group336_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 8 [1061], .cut 24 [2149, 1088, 1159], .cut 8 [1061], .cut 24 [2149, 1088, 3207], .cut 132 [1059], .cut 13 [2149, 1088], .cut 140 [2149, 1088], .cut 13 [2149, 1088], .cut 24 [67, 2182, 1120], .cut 8 [1061, 1126], .cut 24 [2115, 2182, 1120], .cut 9 [1059], .cut 116 [2149, 1088]] (by decide +kernel)

def nodeState337 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0x30303030c000c000, 0x33333333cc00cc00, 0x3f3f3f3fcc0ccc0c, 0x5555555544444444], 3472328298640490496, 1085102592520621068, 3689348817305521152, 3)

def group337_0States : List Position := (readCodes 1 0x353).map (stepNumber 0xffffffffcccccccc nodeState337)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group337_0 : verifiedNodes 0xffffffffcccccccc target 5 group337_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 1 [2149, 1088]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound337 : excluded 0xffffffffcccccccc target 6 nodeState337 :=
  joinSelected (ps := (group337_0States ++ [])) (codes := (readCodes 27 0x3cf0870870c73cf1c73cf1c78272cf1c728f1c700092386628f86628f28f68f28f1d828fa0f28f0a3)) (by decide) (by decide) (by decide +kernel) (verified_append group337_0 (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro))

def group336_1States : List Position := (readCodes 1 0x753).map (stepNumber 0xffffffffcccccccc nodeState336)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group336_1 : verifiedNodes 0xffffffffcccccccc target 6 group336_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 8 [2117, 1094]] (by decide +kernel)

def nodeState338 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0x30303030c000c000, 0x33333333cc00cc00, 0x3f3f3f3fcc0ccc0c, 0x5555555544444444], 3472328298640490496, 1085102592520621068, 4557430891161111564, 3)

def group338_0States : List Position := (readCodes 1 0x353).map (stepNumber 0xffffffffcccccccc nodeState338)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group338_0 : verifiedNodes 0xffffffffcccccccc target 5 group338_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 1 [2149, 1088]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound338 : excluded 0xffffffffcccccccc target 6 nodeState338 :=
  joinSelected (ps := (group338_0States ++ [])) (codes := (readCodes 27 0x3cf0870870c73cf1c73cf1c78272cf1c728f1c700092386628f86628f28f68f28f1d828fa0f28f0a3)) (by decide) (by decide) (by decide +kernel) (verified_append group338_0 (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro))

def group336_2States : List Position := (readCodes 6 0xb65a65965865b54754).map (stepNumber 0xffffffffcccccccc nodeState336)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group336_2 : verifiedNodes 0xffffffffcccccccc target 6 group336_2States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 151 [3141, 1094], .cut 116 [2149, 1088], .cut 153 [1059], .cut 27 [2149, 1088], .cut 27 [2149, 1088], .cut 135 [2149, 1088]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound336 : excluded 0xffffffffcccccccc target 7 nodeState336 :=
  joinSelected (ps := (group336_0States ++ ([nodeState337] ++ (group336_1States ++ ([nodeState338] ++ (group336_2States ++ [])))))) (codes := (readCodes 84 0x3cf3cf0001c71c70003cf3cf0001c71c78643cf3cf8231c71c78233cf3cf8641c71c700000092786669c69c28f1c71c728f69c28f8661c71c700000008700082382328f00028fba7000ba7c7a000c7ac7a000c7aba7000ba71d80001d878f00078f78f00078f1d80001d81e80001e8b0f000b0fb0f000b0f1e80001e8)) (by decide) (by decide) (by decide +kernel) (verified_append group336_0 (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState337] from ⟨nodeBound337, True.intro⟩) (verified_append group336_1 (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState338] from ⟨nodeBound338, True.intro⟩) (verified_append group336_2 (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro))))))

def nodeState339 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xc0c0c0c000c000c, 0xf0f0f0f0c0c0c0c, 0x33333333cc00cc00, 0x5555555544444444], 868082073855590412, 1085102592520621068, 3689348817305521152, 2)

def group339_0States : List Position := (readCodes 25 0x863953553b43743732a32632232932532132432731a31631231931531131431730630530430).map (stepNumber 0xffffffffcccccccc nodeState339)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group339_0 : verifiedNodes 0xffffffffcccccccc target 6 group339_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 8 [1061], .cut 25 [1093, 2182, 1120], .cut 8 [1061], .cut 25 [3141, 2182, 1120], .cut 6 [2149, 1088], .cut 131 [1061], .cut 131 [1061], .cut 116 [2149, 1088], .cut 6 [2149, 1088], .cut 6 [2149, 1088], .cut 6 [2149, 1088, 2052], .cut 6 [2149, 1088, 2052], .cut 25 [67, 2182, 1120], .cut 9 [1059], .cut 9 [1059], .cut 9 [1059, 2051], .cut 25 [2115, 2182, 1120], .cut 25 [2115, 2182, 1120], .cut 8 [1061, 2051], .cut 8 [1061, 2051], .cut 149 [2149, 1088], .cut 151 [69, 1094], .cut 116 [2149, 1088], .cut 8 [1061, 1126], .cut 26 [2149, 1088]] (by decide +kernel)

def group339_1States : List Position := (readCodes 7 0xb63763363a63963563163).map (stepNumber 0xffffffffcccccccc nodeState339)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group339_1 : verifiedNodes 0xffffffffcccccccc target 6 group339_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 129 [1061], .cut 116 [2149, 1088], .cut 129 [1061], .cut 46 [2149, 1088], .cut 26 [2149, 1088], .cut 116 [2149, 1088], .cut 26 [2149, 1088]] (by decide +kernel)

def nodeState340 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xc0c0c0c000c000c, 0xf0f0f0f0c0c0c0c, 0x30303030c000c000, 0x5555555544444444], 3472328298640490496, 1085102592520621068, 3689348817305521152, 3)

def group340_0States : List Position := (readCodes 1 0x252).map (stepNumber 0xffffffffcccccccc nodeState340)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group340_0 : verifiedNodes 0xffffffffcccccccc target 5 group340_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 24 [2149, 1088, 2052]] (by decide +kernel)

def nodeState341 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x3c3c3c3cc00cc00c, 0x5555555544444444], 4340410372496080908, 868082073855590412, 3472328298640490496, 1)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound341 : excluded 0xffffffffcccccccc target 5 nodeState341 :=
  joinSelected (ps := []) (codes := (readCodes 24 0x3cf1c73cf1c769c1c769c1c708708728f28f4dc4dc7977971d878f78f1d8b8fb0f907907)) (by decide) (by decide) (by decide +kernel) (show verifiedNodes 0xffffffffcccccccc target 4 [] from True.intro)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound340 : excluded 0xffffffffcccccccc target 6 nodeState340 :=
  joinSelected (ps := (group340_0States ++ ([nodeState341] ++ []))) (codes := (readCodes 22 0x3cf1c73cf1c769c1c769c1c728f0009270007977971d878f78f1d8b8fb0f907907)) (by decide) (by decide) (by decide +kernel) (verified_append group340_0 (verified_append (show verifiedNodes 0xffffffffcccccccc target 5 [nodeState341] from ⟨nodeBound341, True.intro⟩) (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro)))

def nodeState342 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xc0c0c0c000c000c, 0x30303030c000c000, 0x33333333cc00cc00, 0x5555555544444444], 3472328298640490496, 1085102592520621068, 3689348817305521152, 3)

end Rowsffffffffcccccccch11

end SixInput128114
