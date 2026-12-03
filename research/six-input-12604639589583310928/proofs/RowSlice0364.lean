import RowSlice0363

namespace SixInput128114
open SynthesisBounds TableRestriction

namespace Rowsffffffffcccccccch11
def group742_2States : List Position := (readCodes 23 0xf65e65d65c65f64b64e64a64d64964c64864f54b54e54a54654254d54954c54854454).map (stepNumber 0xffffffffcccccccc nodeState742)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group742_2 : verifiedNodes 0xffffffffcccccccc target 7 group742_2States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 55 [1061], .cut 29 [1091], .cut 29 [1091], .cut 9 [1061], .cut 9 [2115, 1094], .cut 9 [1061], .cut 29 [1091], .cut 9 [1061], .cut 29 [1091], .cut 29 [1091], .cut 29 [1091], .cut 79 [1061], .cut 55 [1061], .cut 27 [1061], .cut 27 [1091, 1094], .cut 27 [1061], .cut 38 [1061], .cut 55 [1061], .cut 55 [1061], .cut 29 [1091], .cut 36 [1091, 1094], .cut 29 [1091], .cut 29 [1091]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound742 : excluded 0xffffffffcccccccc target 8 nodeState742 :=
  joinSelected (ps := (group742_0States ++ (group742_1States ++ ([nodeState743] ++ ([nodeState745] ++ (group742_2States ++ [])))))) (codes := (readCodes 160 0x8641c71c7000823bb08230008231c71c7000864bb08630000001c71c70000003cf3cf0000001c71c70000003cf3cf0000008238230000000000000000008238230000000000000004d869c4980000871c708700008769c0870004d81c70c700000082382300008792708700008782308700000092792300000000028f0004dc1c71c70000003cf3cf0000001c71c70004dc3cf3cf0000008238230004dca2b4dc0004dc8234dc000000a2ba230000000007970000000870870004dc0004dc00078f00078f0001d80001d80001d80001d800078f00078f000b0f000b0f000907000907000907000907000b0f000b0f)) (by decide) (by decide) (by decide +kernel) (verified_append group742_0 (verified_append group742_1 (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState743] from ⟨nodeBound743, True.intro⟩) (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState745] from ⟨nodeBound745, True.intro⟩) (verified_append group742_2 (show verifiedNodes 0xffffffffcccccccc target 7 [] from True.intro))))))

def group689_5States : List Position := (readCodes 1 0xe32).map (stepNumber 0xffffffffcccccccc nodeState689)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group689_5 : verifiedNodes 0xffffffffcccccccc target 8 group689_5States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 8 [1061]] (by decide +kernel)

def nodeState752 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf000f000c000c00, 0xf0f0f0f0c0c0c0c, 0x33333333cccccccc, 0x5555555544444444], 1080880403444665344, 71777214291247308, 1085102592520621068, 3)

def group752_0States : List Position := (readCodes 25 0xd52c52d32932532f31731e31631d31531c31431f30730e30a30630230d30930530130c30430).map (stepNumber 0xffffffffcccccccc nodeState752)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group752_0 : verifiedNodes 0xffffffffcccccccc target 7 group752_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 12 [1061], .cut 12 [3139, 1094], .cut 9 [1061], .cut 9 [1061], .cut 38 [1061], .cut 38 [1061], .cut 12 [1061], .cut 12 [1061], .cut 38 [1061], .cut 38 [1061], .cut 9 [1061], .cut 9 [67, 1094], .cut 3 [68, 1094], .cut 6 [3139, 1094], .cut 103 [1061], .cut 38 [1061], .cut 3 [2116, 1094], .cut 6 [3139, 1094], .cut 6 [3139, 1094], .cut 6 [3139, 1094], .cut 1 [1091, 1094], .cut 38 [1061], .cut 80 [1060], .cut 81 [3139, 1094], .cut 162 [1061]] (by decide +kernel)

def group752_1States : List Position := (readCodes 25 0xe63a63d63963c63863f53b53e53a53d53953c53853f43b43743f62b62e62d62c62862f52e52).map (stepNumber 0xffffffffcccccccc nodeState752)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group752_1 : verifiedNodes 0xffffffffcccccccc target 7 group752_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 8 [3139, 1094], .cut 80 [1060], .cut 41 [3139, 1094], .cut 41 [3139, 1094], .cut 184 [1061], .cut 56 [3139, 1094], .cut 77 [1061], .cut 80 [1060], .cut 50 [1061], .cut 1 [67, 1094], .cut 50 [1061], .cut 38 [1061], .cut 38 [1061], .cut 9 [1061], .cut 38 [1061], .cut 9 [1061], .cut 9 [67, 1094], .cut 29 [3139], .cut 38 [1061], .cut 26 [1061], .cut 26 [3139, 1094], .cut 104 [1061], .cut 38 [1061], .cut 46 [1061], .cut 99 [1061]] (by decide +kernel)

def group752_2States : List Position := (readCodes 11 0xe64d64c64f54b54e54d54c54854f63b63).map (stepNumber 0xffffffffcccccccc nodeState752)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group752_2 : verifiedNodes 0xffffffffcccccccc target 7 group752_2States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 26 [1061], .cut 38 [1061], .cut 29 [3139], .cut 29 [3139], .cut 29 [3139], .cut 29 [3139], .cut 29 [3139], .cut 29 [3139], .cut 26 [3139, 1094], .cut 27 [3139, 1094], .cut 99 [1061]] (by decide +kernel)

def nodeState753 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf000f000c000c00, 0xf0f0f0f0c0c0c0c, 0x33333333cccccccc, 0x5050505040404040, 0x5555555544444444], 5787213826776645696, 1085102592520621068, 6148914690950186052, 3)

def group753_0States : List Position := (readCodes 3 0x163362062).map (stepNumber 0xffffffffcccccccc nodeState753)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group753_0 : verifiedNodes 0xffffffffcccccccc target 6 group753_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 8 [3139, 1094], .cut 38 [1061, 3108], .cut 50 [1061, 1059]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound753 : excluded 0xffffffffcccccccc target 7 nodeState753 :=
  joinSelected (ps := (group753_0States ++ [])) (codes := (readCodes 23 0x1c769c82369c8638239279278230870000007977970001d878f78f1d81e69079071e6)) (by decide) (by decide) (by decide +kernel) (verified_append group753_0 (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro))

def group752_3States : List Position := (readCodes 4 0xf65e65d65c65).map (stepNumber 0xffffffffcccccccc nodeState752)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group752_3 : verifiedNodes 0xffffffffcccccccc target 7 group752_3States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 29 [3139], .cut 36 [3139, 1094], .cut 189 [1061], .cut 189 [1061]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound752 : excluded 0xffffffffcccccccc target 8 nodeState752 :=
  joinSelected (ps := (group752_0States ++ (group752_1States ++ (group752_2States ++ ([nodeState753] ++ (group752_3States ++ [])))))) (codes := (readCodes 152 0x8641c71c7000823bb08230008231c71c7000864bb08630004d869c4980000871c708700008769c0870004d81c70c700000082382300008792708700008782308700000092792300000069c69c0000001c71c700000069c69c0000001c71c7000000a2ba2b000000823823000000a2ba2b00000082382300000000028f0000001c71c70007973cf3c70007971c71c70000003cf1cf000ba7823823000797a2b797000797823797000ba7a2bb270000000004dc00078f00078f0002dc0002dc0002dc0002dc00078f00078f000907000907000000000000000000000000000907000907)) (by decide) (by decide) (by decide +kernel) (verified_append group752_0 (verified_append group752_1 (verified_append group752_2 (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState753] from ⟨nodeBound753, True.intro⟩) (verified_append group752_3 (show verifiedNodes 0xffffffffcccccccc target 7 [] from True.intro))))))

def group689_6States : List Position := (readCodes 5 0xc52f42e42d42c42).map (stepNumber 0xffffffffcccccccc nodeState689)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group689_6 : verifiedNodes 0xffffffffcccccccc target 8 group689_6States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 81 [1061], .cut 9 [1061], .cut 8 [1061], .cut 29 [], .cut 41 [1061]] (by decide +kernel)

def nodeState754 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x33333333cccccccc, 0x5555555544444444, 0x55ff55ff44cc44cc], 6196766167144350924, 71777214291247308, 6148914690950186052, 1)

def group754_0States : List Position := (readCodes 25 0xd43c43f62b62762f52b52e52652f61761e61661d61561c61461f60760e60660d60560c60460).map (stepNumber 0xffffffffcccccccc nodeState754)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group754_0 : verifiedNodes 0xffffffffcccccccc target 7 group754_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 136 [1061], .cut 106 [1061], .cut 36 [1061], .cut 36 [1061, 2177], .cut 35 [1061], .cut 106 [1061], .cut 36 [1061], .cut 106 [1061], .cut 3 [4, 1094], .cut 106 [1061], .cut 45 [1061], .cut 96 [1061], .cut 3 [2052, 1094], .cut 15 [1061, 1060], .cut 108 [1061], .cut 194 [1061], .cut 56 [1061], .cut 56 [1061], .cut 106 [1061], .cut 80 [1060], .cut 1 [1061, 3108], .cut 106 [1061], .cut 80 [1060], .cut 29 [1027], .cut 29 [1027]] (by decide +kernel)

def group754_1States : List Position := (readCodes 6 0xe53d53553c53f43e43).map (stepNumber 0xffffffffcccccccc nodeState754)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group754_1 : verifiedNodes 0xffffffffcccccccc target 7 group754_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 29 [1027], .cut 29 [1027], .cut 26 [1061, 1060], .cut 27 [1061, 3108], .cut 27 [1061, 3108], .cut 195 [1061]] (by decide +kernel)

def nodeState755 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x33333333cccccccc, 0x5050505040404040, 0x55ff55ff44cc44cc], 5787213826776645696, 1085102592520621068, 6148914690950186052, 3)

def group755_0States : List Position := (readCodes 14 0xb65765664464654454663463953553b52652852452).map (stepNumber 0xffffffffcccccccc nodeState755)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group755_0 : verifiedNodes 0xffffffffcccccccc target 6 group755_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 8 [1061, 1060], .cut 8 [1061, 3107, 1093], .cut 8 [1061, 1060], .cut 77 [1061, 1059], .cut 1 [1061, 1060, 1092], .cut 27 [1061, 3108], .cut 26 [67, 1094], .cut 26 [3139, 1094], .cut 29 [3074, 1060], .cut 29 [3074, 1060], .cut 29 [1027, 3107], .cut 106 [1061, 1121], .cut 26 [2051, 1094], .cut 56 [2, 1094]] (by decide +kernel)

end Rowsffffffffcccccccch11

end SixInput128114
