import RowSlice0298

namespace SixInput128114
open SynthesisBounds TableRestriction

namespace Rowsffffffffcccccccch11
def group386_1States : List Position := (readCodes 2 0xb63a63).map (stepNumber 0xffffffffcccccccc nodeState386)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group386_1 : verifiedNodes 0xffffffffcccccccc target 6 group386_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 36 [128], .cut 36 [1093]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound386 : excluded 0xffffffffcccccccc target 7 nodeState386 :=
  joinSelected (ps := (group386_0States ++ (group386_1States ++ []))) (codes := (readCodes 84 0x8649268248231c71c78239268238641c71c70001c71c700092669c0001c71c70009269260008238230009279270008238230009279270000870870004d84d80000870870004d84d84dc0004dc7970007977970007974dc0004dc0000001d878f00078f78f00078f0000000004f4000b8f0a3000b8f0a30000a34f40004f4)) (by decide) (by decide) (by decide +kernel) (verified_append group386_0 (verified_append group386_1 (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro)))

def group383_3States : List Position := (readCodes 17 0xb76776775675575475b74774374a74674274974574174874474).map (stepNumber 0xffffffffcccccccc nodeState383)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group383_3 : verifiedNodes 0xffffffffcccccccc target 7 group383_3States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 65 [1028], .cut 45 [1093], .cut 36 [], .cut 36 [1093], .cut 36 [2176], .cut 36 [2176], .cut 65 [1028], .cut 36 [2176], .cut 36 [1093], .cut 36 [1093], .cut 65 [1028], .cut 48 [1093], .cut 48 [1093, 1061], .cut 48 [1093], .cut 16 [1060, 1060], .cut 1 [2052, 1126], .cut 15 [1093]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound383 : excluded 0xffffffffcccccccc target 8 nodeState383 :=
  joinSelected (ps := (group383_0States ++ ([nodeState384] ++ (group383_1States ++ ([nodeState385] ++ (group383_2States ++ ([nodeState386] ++ (group383_3States ++ [])))))))) (codes := (readCodes 183 0x69cc74000c74823000823823000823c74000c748649268248231c71c78239268238641c71c70000000000000000000000000000000000000001c71c70009269260001c71c70009269260008238230009279270008238230009279274d80004d80870000870870000874d80004d84d80004d80871c70870870000874d81c70c70878230870009279270008238230879270870000008664dc0004dc7970007977970007974dc0004dc4dc1c71c77973cf3c77971c71c74dc3cf1cf797823797c7aa2b82bc7a823823797a2b797ba7000ba7797000797797000797ba7000ba77970870874dc28f08f4dc08708779728f2870000001d80001c71c778f00078f4f40004f40a30000a30a30000a34f40004f4)) (by decide) (by decide) (by decide +kernel) (verified_append group383_0 (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState384] from ⟨nodeBound384, True.intro⟩) (verified_append group383_1 (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState385] from ⟨nodeBound385, True.intro⟩) (verified_append group383_2 (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState386] from ⟨nodeBound386, True.intro⟩) (verified_append group383_3 (show verifiedNodes 0xffffffffcccccccc target 7 [] from True.intro))))))))

def group351_3States : List Position := (readCodes 3 0xc32f61e61).map (stepNumber 0xffffffffcccccccc nodeState351)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group351_3 : verifiedNodes 0xffffffffcccccccc target 8 group351_3States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 15 [1093], .cut 34 [1093], .cut 50 [1093]] (by decide +kernel)

def nodeState387 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0xf0f0f0fcccccccc, 0xfff0fff0ccc0ccc, 0x3333333300000000, 0x5555555544444444], 1152657617735912652, 71777214291247308, 1085102592520621068, 1)

def group387_0States : List Position := (readCodes 25 0x972b52752b42742342642542842442042b32632751651551451b50750350650550850450050).map (stepNumber 0xffffffffcccccccc nodeState387)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group387_0 : verifiedNodes 0xffffffffcccccccc target 7 group387_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 51 [1093], .cut 51 [1093], .cut 78 [1093], .cut 8 [1093], .cut 65 [2146], .cut 9 [1093], .cut 9 [1093], .cut 65 [2146], .cut 3 [68, 1126], .cut 13 [3141], .cut 3 [2116, 1126], .cut 13 [3141], .cut 8 [1093], .cut 38 [1093], .cut 8 [], .cut 8 [], .cut 8 [1093], .cut 8 [1093], .cut 8 [], .cut 9 [2115], .cut 9 [2115], .cut 65 [2146], .cut 1 [3139, 1126], .cut 38 [1093], .cut 77 [1093]] (by decide +kernel)

def group387_1States : List Position := (readCodes 23 0xb64a64964864b54754354a54654254954554154854454054a63963b53753b43743a72).map (stepNumber 0xffffffffcccccccc nodeState387)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group387_1 : verifiedNodes 0xffffffffcccccccc target 7 group387_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 56 [1093, 1124], .cut 1 [2117, 1124], .cut 65 [2146], .cut 1 [2115, 1126], .cut 8 [1093], .cut 24 [1093, 1124], .cut 25 [1093, 1124], .cut 8 [], .cut 8 [1093], .cut 8 [], .cut 8 [1093], .cut 8 [1093], .cut 8 [1093], .cut 8 [2117], .cut 65 [2146], .cut 8 [2117], .cut 8 [], .cut 8 [1093], .cut 8 [], .cut 1 [65, 1124], .cut 24 [1091, 1126], .cut 25 [1093, 1124], .cut 1 [1091, 2146]] (by decide +kernel)

def nodeState388 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0x505050544444444, 0xf0f0f0f0c0c0c0c, 0xfff0fff0ccc0ccc, 0x3333333300000000, 0x5555555544444444], 361700865251492932, 1085102595754478796, 6148914690950186052, 0)

def group388_0States : List Position := (readCodes 7 0x65353253153053232132).map (stepNumber 0xffffffffcccccccc nodeState388)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group388_0 : verifiedNodes 0xffffffffcccccccc target 6 group388_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 9 [2051, 2148], .cut 8 [2051], .cut 8 [2], .cut 68 [2051], .cut 51 [5], .cut 8 [2050], .cut 1 [1093, 32]] (by decide +kernel)

def nodeState389 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0x505050544444444, 0xccc0ccc0ccc0ccc, 0xf0f0f0f0c0c0c0c, 0x5555555544444444], 922126094231669964, 1152657617735912652, 3689348813882916864, 2)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound389 : excluded 0xffffffffcccccccc target 6 nodeState389 :=
  joinSelected (ps := []) (codes := (readCodes 24 0x86482382386408728f0878668238648238647977974dc82b78f1d81d878f1e60a30a3823)) (by decide) (by decide) (by decide +kernel) (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound388 : excluded 0xffffffffcccccccc target 7 nodeState388 :=
  joinSelected (ps := (group388_0States ++ ([nodeState389] ++ []))) (codes := (readCodes 37 0x864823823864926b2e926b2e8230008230001c78238648238640000000000000874d80874d84dc0000004dc1d878f78f1d8b8fb8f0a30e4)) (by decide) (by decide) (by decide +kernel) (verified_append group388_0 (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState389] from ⟨nodeBound389, True.intro⟩) (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro)))

def group387_2States : List Position := (readCodes 7 0x965865465065b74a74974).map (stepNumber 0xffffffffcccccccc nodeState387)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group387_2 : verifiedNodes 0xffffffffcccccccc target 7 group387_2States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 36 [1091], .cut 36 [1091], .cut 72 [1091], .cut 1 [1093], .cut 1 [1093, 1124], .cut 1 [1093], .cut 1 [1093, 1124]] (by decide +kernel)

def nodeState390 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xccc0ccc0ccc0ccc, 0xf0f0f0f0c0c0c0c, 0xf0f0f0fcccccccc, 0x5555555544444444], 922126094231669964, 1152657617735912652, 3689348813882916864, 2)

def group390_0States : List Position := (readCodes 11 0x753653553453643443b30730330530830).map (stepNumber 0xffffffffcccccccc nodeState390)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group390_0 : verifiedNodes 0xffffffffcccccccc target 6 group390_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 51 [2082, 1126], .cut 9 [1093], .cut 9 [1061, 1126], .cut 9 [1061, 1126], .cut 160 [2113], .cut 25 [1091, 2112, 1159], .cut 8 [3137, 1126], .cut 8 [3137], .cut 8 [3137, 1126], .cut 8 [3137], .cut 161 [2084]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound390 : excluded 0xffffffffcccccccc target 7 nodeState390 :=
  joinSelected (ps := (group390_0States ++ [])) (codes := (readCodes 72 0x8641c71c78233cf3cf8231c71c78643cf3cf92700092782300082382300082392700092792708708782300028f823087087927000927c7a8237974dca2b7974dc8234dcc7aa2b82b78f82378f1d8c331d81d88231d878fc3378f0000000000a38230a30a30000a3000823823)) (by decide) (by decide) (by decide +kernel) (verified_append group390_0 (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro))

def group387_3States : List Position := (readCodes 7 0xb75a75975875b65a65665).map (stepNumber 0xffffffffcccccccc nodeState387)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group387_3 : verifiedNodes 0xffffffffcccccccc target 7 group387_3States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 55 [3141], .cut 16 [1058, 1093], .cut 1 [1093], .cut 79 [1093], .cut 27 [1093], .cut 27 [1093], .cut 17 [2144]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound387 : excluded 0xffffffffcccccccc target 8 nodeState387 :=
  joinSelected (ps := (group387_0States ++ (group387_1States ++ ([nodeState388] ++ (group387_2States ++ ([nodeState390] ++ (group387_3States ++ []))))))) (codes := (readCodes 171 0x8649268248231c71c78239268238641c71c70001c71c70003cf3cf0001c71c70003cf3cf0008238230000000000008238230000000000001c71c70009269260001c71c70009269260008238230009279270008238230009279270000000000000000000000000000000000004d869c4980871c708708769c0874d81c70c708782308700092792700082382308792708700000028f0000008664dc1c71c70003cf3cf0001c71c74dc3cf3cf4dc8234dcc7aa2b82bc7a8238234dca2b4dc0000007970000000004dc0004dc4dc0004dc0000000000000870874dc0004dc78f00078f1d80001d81d80001d878f00078f0000000000a30000a30a30000a3000000000)) (by decide) (by decide) (by decide +kernel) (verified_append group387_0 (verified_append group387_1 (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState388] from ⟨nodeBound388, True.intro⟩) (verified_append group387_2 (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState390] from ⟨nodeBound390, True.intro⟩) (verified_append group387_3 (show verifiedNodes 0xffffffffcccccccc target 7 [] from True.intro)))))))

end Rowsffffffffcccccccch11

end SixInput128114
