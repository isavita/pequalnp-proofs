import RowSlice0361

namespace SixInput128114
open SynthesisBounds TableRestriction

namespace Rowsffffffffcccccccch11
def nodeState738 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x33333333cccccccc, 0x5500ff004400cc00, 0x5555555544444444], 6125175869829860352, 71777214291247308, 6149102338071383244, 3)

def group738_0States : List Position := (readCodes 15 0x563753653553453952552751651551451750650550450).map (stepNumber 0xffffffffcccccccc nodeState738)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group738_0 : verifiedNodes 0xffffffffcccccccc target 6 group738_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 0 [2149, 1094], .cut 36 [1061, 3206], .cut 0 [101, 1094], .cut 36 [1061, 1158], .cut 1 [2148, 1094], .cut 3 [1061, 1061, 3077], .cut 1 [100, 1094], .cut 41 [1061, 3109], .cut 56 [1061, 1061], .cut 45 [1061], .cut 99 [1061], .cut 27 [1061, 2148], .cut 99 [1061], .cut 27 [1061, 1124], .cut 27 [1061, 3109, 1029]] (by decide +kernel)

def nodeState739 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x33333333cccccccc, 0x5050505040404040, 0x5500ff004400cc00], 5787213826776645696, 1085102592520621068, 6148914690950186052, 3)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound739 : excluded 0xffffffffcccccccc target 6 nodeState739 :=
  joinSelected (ps := []) (codes := (readCodes 25 0x1c73cf3cf1c769ca2b69c8231c79271c78230871c73cf1c73cf1c778f1c71d71c79071c7d18)) (by decide) (by decide) (by decide +kernel) (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro)

def group738_1States : List Position := (readCodes 8 0xb65a65965865754654554454).map (stepNumber 0xffffffffcccccccc nodeState738)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group738_1 : verifiedNodes 0xffffffffcccccccc target 6 group738_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 29 [1028, 3076], .cut 191 [1061, 3206], .cut 159 [1061], .cut 192 [1061, 1158], .cut 1 [1061, 3108], .cut 3 [1061, 1061], .cut 3 [2052, 1094], .cut 1 [3, 1094]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound738 : excluded 0xffffffffcccccccc target 7 nodeState738 :=
  joinSelected (ps := (group738_0States ++ ([nodeState739] ++ (group738_1States ++ [])))) (codes := (readCodes 99 0x3cf3cf0001c71c70003cf3cf0001c71c78641c71c7823bb08238231c71c7864bb0863823000823a2b000a2ba2b000a2b8230008234d80004980871c70870870000874d81c70c708700008728f00028f28f00028f087000087bab823823087927087087823087bab9279230000007971d80001d878f00078f78f00078f1d80001d8907000907b0f000b0fb0f000b0f907000907)) (by decide) (by decide) (by decide +kernel) (verified_append group738_0 (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState739] from ⟨nodeBound739, True.intro⟩) (verified_append group738_1 (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro))))

def group735_2States : List Position := (readCodes 9 0xe53d53553c53f43e43d43c43f62).map (stepNumber 0xffffffffcccccccc nodeState735)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group735_2 : verifiedNodes 0xffffffffcccccccc target 7 group735_2States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 45 [1061], .cut 29 [1028], .cut 29 [1028], .cut 29 [1028], .cut 29 [1028], .cut 26 [1061, 1061], .cut 27 [1061, 3109], .cut 27 [1061, 3109], .cut 101 [1061]] (by decide +kernel)

def nodeState740 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x33333333cccccccc, 0x5050505040404040, 0x5555ffff4444cccc], 5787213826776645696, 1085102592520621068, 6148914690950186052, 3)

def group740_0States : List Position := (readCodes 12 0xb65765664464663463953553b51651851451).map (stepNumber 0xffffffffcccccccc nodeState740)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group740_0 : verifiedNodes 0xffffffffcccccccc target 6 group740_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 6 [4, 1094, 1094], .cut 34 [2112, 1094], .cut 6 [2052, 1094, 1094], .cut 34 [1061, 2145], .cut 1 [1061, 1061, 1092], .cut 27 [1061, 3109], .cut 6 [2, 1094, 3140], .cut 6 [2050, 1094, 3140], .cut 29 [1028, 3107], .cut 45 [1061, 1121], .cut 26 [2052, 1094], .cut 15 [2, 1094]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound740 : excluded 0xffffffffcccccccc target 7 nodeState740 :=
  joinSelected (ps := (group740_0States ++ [])) (codes := (readCodes 78 0x7a0c7469c69c82300082382369c69cc74000c738231c71c7927bb09279271c71c7823bb08234d869c49882600049882669c69c4d80004d80000000874dc1c71c77973cf3c77971c71c74dc3cf1cf0001c71c778f00078f78f1c71c70000001d71e61c71c79079269079071c71c71e69261e6)) (by decide) (by decide) (by decide +kernel) (verified_append group740_0 (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro))

def nodeState741 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x33333333cccccccc, 0x5050505040404040, 0x5555555544444444, 0x5555ffff4444cccc], 5787213826776645696, 1085102592520621068, 6148914690950186052, 3)

def group741_0States : List Position := (readCodes 3 0x375351051).map (stepNumber 0xffffffffcccccccc nodeState741)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group741_0 : verifiedNodes 0xffffffffcccccccc target 6 group741_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 6 [4, 1094, 1094], .cut 34 [1061], .cut 26 [2052, 1094]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound741 : excluded 0xffffffffcccccccc target 7 nodeState741 :=
  joinSelected (ps := (group741_0States ++ [])) (codes := (readCodes 32 0x69c0001c7c74823823c748248238238638239279278234d88668664d80874dc7977974dc00078f78f0001e69079071e6)) (by decide) (by decide) (by decide +kernel) (verified_append group741_0 (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro))

def group735_3States : List Position := (readCodes 23 0xf65b65765f64764e64664d64564c64464f54e54d54c54f63763e63663d63563c63463).map (stepNumber 0xffffffffcccccccc nodeState735)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group735_3 : verifiedNodes 0xffffffffcccccccc target 7 group735_3States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 6 [2, 1094], .cut 45 [1061], .cut 27 [1061], .cut 27 [1061, 3109], .cut 6 [2050, 1094], .cut 45 [1061], .cut 27 [1061], .cut 45 [1061], .cut 29 [1028], .cut 36 [1061, 2209], .cut 29 [1028], .cut 29 [1028], .cut 29 [1028], .cut 45 [1061], .cut 36 [1061], .cut 36 [1061, 2209], .cut 45 [1061], .cut 45 [1061], .cut 36 [1061], .cut 45 [1061], .cut 1 [2052, 1094], .cut 15 [1061], .cut 15 [1061]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound735 : excluded 0xffffffffcccccccc target 8 nodeState735 :=
  joinSelected (ps := (group735_0States ++ ([nodeState736] ++ (group735_1States ++ ([nodeState738] ++ (group735_2States ++ ([nodeState740] ++ ([nodeState741] ++ (group735_3States ++ []))))))))) (codes := (readCodes 176 0x69c000c74000c74000823000823000823000823000c74000c740008641c71c7000823bb08230008231c71c7000864bb08630004d80004d80000870000870000870000870004d80004d80004d80004d80000871c70870000870000870004d81c70c7000bab823823000087927087000087823087000bab9279230004dc0004dc0007970007970007970007970004dc0004dc0004dc1c71c70007973cf3c70007971c71c70004dc3cf1cf000ba7823823000797a2b797000797823797000ba7a2ba230007970870870004dc28f08f0004dc08708700079728f2870000000001d80000001c71c700078f00078f000000000000000907000907000907000907000000000000)) (by decide) (by decide) (by decide +kernel) (verified_append group735_0 (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState736] from ⟨nodeBound736, True.intro⟩) (verified_append group735_1 (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState738] from ⟨nodeBound738, True.intro⟩) (verified_append group735_2 (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState740] from ⟨nodeBound740, True.intro⟩) (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState741] from ⟨nodeBound741, True.intro⟩) (verified_append group735_3 (show verifiedNodes 0xffffffffcccccccc target 7 [] from True.intro)))))))))

def group689_4States : List Position := (readCodes 3 0xc32f51e51).map (stepNumber 0xffffffffcccccccc nodeState689)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group689_4 : verifiedNodes 0xffffffffcccccccc target 8 group689_4States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 15 [1061], .cut 34 [1061], .cut 50 [1061]] (by decide +kernel)

def nodeState742 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0xfff0fff0ccc0ccc, 0x33333333cccccccc, 0x5555555544444444], 1152657617735912652, 71777214291247308, 1085102592520621068, 1)

def group742_0States : List Position := (readCodes 25 0xc52852f42b42742f32b32e32632f41741e41641d41541c41441f40740e40640d40540c40440).map (stepNumber 0xffffffffcccccccc nodeState742)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group742_0 : verifiedNodes 0xffffffffcccccccc target 7 group742_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 51 [1061], .cut 78 [1061], .cut 9 [1061], .cut 9 [2115, 1094], .cut 69 [1061], .cut 55 [1061], .cut 9 [1061], .cut 55 [1061], .cut 3 [68, 1094], .cut 102 [1061], .cut 13 [1061], .cut 13 [2146, 1094], .cut 3 [2116, 1094], .cut 4 [1091, 1094], .cut 13 [1061], .cut 55 [1061], .cut 8 [1061], .cut 8 [1061], .cut 38 [1061], .cut 80 [1060], .cut 1 [3139, 1094], .cut 38 [1061], .cut 80 [1060], .cut 8 [1061], .cut 8 [1061]] (by decide +kernel)

def group742_1States : List Position := (readCodes 22 0xe63d63c63f53b53e53d53c53853f43b43743f62e62a62d62962c62f52b52e52d52).map (stepNumber 0xffffffffcccccccc nodeState742)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group742_1 : verifiedNodes 0xffffffffcccccccc target 7 group742_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 8 [1061], .cut 8 [1061], .cut 29 [1091], .cut 80 [1060], .cut 41 [1091, 1094], .cut 77 [1061], .cut 80 [1060], .cut 56 [1091, 1094], .cut 56 [1091, 1094], .cut 193 [1061], .cut 1 [2115, 1094], .cut 8 [1061], .cut 8 [1061], .cut 29 [1091], .cut 29 [1091], .cut 29 [1091], .cut 29 [1091], .cut 29 [1091], .cut 29 [1091], .cut 26 [1091, 1094], .cut 27 [1091, 1094], .cut 38 [1061]] (by decide +kernel)

end Rowsffffffffcccccccch11

end SixInput128114
