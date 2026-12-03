import RowSlice0350

namespace SixInput128114
open SynthesisBounds TableRestriction

namespace Rowsffffffffcccccccch11
def group680_2States : List Position := (readCodes 16 0xb76776775675575475774674574474764564a54954b73773).map (stepNumber 0xffffffffcccccccc nodeState680)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group680_2 : verifiedNodes 0xffffffffcccccccc target 7 group680_2States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 71 [2052], .cut 45 [3141], .cut 24 [3141, 1061], .cut 25 [3141, 1061], .cut 27 [3141, 3109], .cut 22 [1028], .cut 6 [2, 3174], .cut 27 [3141], .cut 6 [2050, 3174], .cut 27 [3141], .cut 48 [3141], .cut 48 [3141, 1061], .cut 48 [3141], .cut 16 [3108, 1060], .cut 1 [2052, 3174], .cut 15 [3141]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound680 : excluded 0xffffffffcccccccc target 8 nodeState680 :=
  joinSelected (ps := (group680_0States ++ ([nodeState681] ++ (group680_1States ++ ([nodeState682] ++ (group680_2States ++ [])))))) (codes := (readCodes 183 0x69cc74000c74823000823823000823c74000c748649268248231c71c78239268238641c71c74d80004d80870000870870000874d80004d84d80004d80871c70870870000874d81c70c70878230870009279270008238230879270870000000000000000000000000000000000000000000000001c71c70000000000001c71c70008238230009279270008238230009279270000008664dc0004dc7970007977970007974dc0004dc4dc1c71c77973cf3c77971c71c74dc3cf1cf797823797c7aa2b82bc7a823823797a2b7977970870874dc28f08f4dc08708779728f287797000797c7a000c7ac7a000c7a7970007970000001d80001c71c778f00078f000000000b8f000b8fb8f000b8f000000000)) (by decide) (by decide) (by decide +kernel) (verified_append group680_0 (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState681] from ⟨nodeBound681, True.intro⟩) (verified_append group680_1 (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState682] from ⟨nodeBound682, True.intro⟩) (verified_append group680_2 (show verifiedNodes 0xffffffffcccccccc target 7 [] from True.intro))))))

def group661_4States : List Position := (readCodes 11 0xc42f32732e32632d32532c32432f61e61).map (stepNumber 0xffffffffcccccccc nodeState661)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group661_4 : verifiedNodes 0xffffffffcccccccc target 8 group661_4States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 15 [3141], .cut 34 [3141], .cut 8 [], .cut 50 [3141], .cut 9 [], .cut 71 [], .cut 8 [], .cut 8 [3141], .cut 9 [], .cut 9 [3141], .cut 50 [3141]] (by decide +kernel)

def nodeState683 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f00000000, 0xf0f0f0f0c0c0c0c, 0xfff0fff0ccc0ccc, 0x3333333300000000, 0x5555555544444444], 1152657617735912652, 71777214291247308, 1085102592520621068, 1)

def group683_0States : List Position := (readCodes 25 0x973873b63a63963863b53753353b43743a72972b52752b42642751651551451750650550450).map (stepNumber 0xffffffffcccccccc nodeState683)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group683_0 : verifiedNodes 0xffffffffcccccccc target 7 group683_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 12 [101], .cut 9 [3141], .cut 12 [2149], .cut 8 [3141], .cut 3 [68, 3174], .cut 13 [1093], .cut 3 [2116, 3174], .cut 13 [1093], .cut 8 [3141], .cut 38 [3141], .cut 1 [3139, 3174], .cut 38 [3141], .cut 77 [3141], .cut 56 [3141, 1124], .cut 12 [1091], .cut 1 [69, 1124], .cut 8 [69], .cut 12 [2115], .cut 8 [69], .cut 1 [65, 1124], .cut 24 [1091, 3174], .cut 25 [3141, 1124], .cut 1 [1091, 2146], .cut 26 [1091], .cut 36 [1091]] (by decide +kernel)

def group683_1States : List Position := (readCodes 10 0x965865465065a64964b54754b73a73).map (stepNumber 0xffffffffcccccccc nodeState683)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group683_1 : verifiedNodes 0xffffffffcccccccc target 7 group683_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 36 [1091], .cut 26 [1091], .cut 1 [2115, 3174], .cut 8 [3141], .cut 24 [3141, 1124], .cut 25 [3141, 1124], .cut 1 [3141], .cut 1 [3141, 1124], .cut 1 [3141], .cut 1 [3141, 1124]] (by decide +kernel)

def nodeState684 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xccc0ccc0ccc0ccc, 0xf0f0f0f00000000, 0xf0f0f0f0c0c0c0c, 0x5555555544444444], 922126094231669964, 1152657617735912652, 3689348813882916864, 2)

def group684_0States : List Position := (readCodes 8 0x653453743643543443730530).map (stepNumber 0xffffffffcccccccc nodeState684)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group684_0 : verifiedNodes 0xffffffffcccccccc target 6 group684_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 9 [3141], .cut 9 [1061, 3174], .cut 25 [3141, 1124, 2144], .cut 24 [1091, 2112], .cut 8 [69, 3170], .cut 1 [65, 1124, 2144], .cut 25 [1091, 2112, 3207], .cut 8 [3137, 3174]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound684 : excluded 0xffffffffcccccccc target 7 nodeState684 :=
  joinSelected (ps := (group684_0States ++ [])) (codes := (readCodes 72 0x8641c71c78233cf3cf8231c71c78643cf3cf92708708782300028f823087087927000927927000927823000823823000823927000927c7a8237974dca2b7974dc8234dcc7aa2b82b78f82378f1d8c331d81d88231d878fc3378fb0f0009071e88239071e80001e8b0f823b0f)) (by decide) (by decide) (by decide +kernel) (verified_append group684_0 (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro))

def group683_2States : List Position := (readCodes 7 0xb75a75975875b65a65665).map (stepNumber 0xffffffffcccccccc nodeState683)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group683_2 : verifiedNodes 0xffffffffcccccccc target 7 group683_2States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 55 [1093], .cut 16 [1058, 3141], .cut 1 [3141], .cut 79 [3141], .cut 27 [3141], .cut 27 [3141], .cut 22 [3075]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound683 : excluded 0xffffffffcccccccc target 8 nodeState683 :=
  joinSelected (ps := (group683_0States ++ (group683_1States ++ ([nodeState684] ++ (group683_2States ++ []))))) (codes := (readCodes 150 0x8649268248231c71c78239268238641c71c70001c71c70003cf3cf0001c71c70003cf3cf0008238230000000000008238230000000004d869c4980871c708708769c0874d81c70c708782308700092792700082382308792708700000028f000e3ae3a0001c71c7000e3ae3a0001c71c70008238230009279270008238230009279270000000000000008664dc1c71c70003cf3cf0001c71c74dc3cf3cf4dc8234dcc7aa2b82bc7a8238234dca2b4dc0000007970000870874dc0004dc78f00078f1d80001d81d80001d878f00078fb8f000b8f1e80001e81e80001e8b8f000b8f)) (by decide) (by decide) (by decide +kernel) (verified_append group683_0 (verified_append group683_1 (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState684] from ⟨nodeBound684, True.intro⟩) (verified_append group683_2 (show verifiedNodes 0xffffffffcccccccc target 7 [] from True.intro)))))

def group661_5States : List Position := (readCodes 1 0xe42).map (stepNumber 0xffffffffcccccccc nodeState661)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group661_5 : verifiedNodes 0xffffffffcccccccc target 8 group661_5States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 8 [3141]] (by decide +kernel)

def nodeState685 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf000f000c000c00, 0xf0f0f0f00000000, 0xf0f0f0f0c0c0c0c, 0x3333333300000000, 0x5555555544444444], 1080880403444665344, 71777214291247308, 1085102592520621068, 3)

def group685_0States : List Position := (readCodes 25 0x243943543143843443043b72872a62962932532731631531431730a30630230930530130430).map (stepNumber 0xffffffffcccccccc nodeState685)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group685_0 : verifiedNodes 0xffffffffcccccccc target 7 group685_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 12 [], .cut 9 [3141], .cut 9 [3141], .cut 71 [2146], .cut 12 [], .cut 12 [], .cut 12 [3139], .cut 50 [3141], .cut 3 [68, 3174], .cut 103 [1093], .cut 3 [2116, 3174], .cut 6 [3139, 3174], .cut 1 [3141, 1124], .cut 38 [3141], .cut 1 [3139, 3174], .cut 40 [3139, 3174], .cut 41 [3139, 3174], .cut 77 [3141], .cut 50 [3141], .cut 50 [3141], .cut 50 [3141], .cut 8 [], .cut 8 [3139], .cut 8 [3141], .cut 8 [69]] (by decide +kernel)

def group685_1States : List Position := (readCodes 25 0xb74a74974874b64a64964864b54754b73a73973873b63a63963863b53753b43743343a43643).map (stepNumber 0xffffffffcccccccc nodeState685)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group685_1 : verifiedNodes 0xffffffffcccccccc target 7 group685_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 50 [69], .cut 12 [], .cut 8 [], .cut 8 [3139], .cut 8 [3141], .cut 50 [3141], .cut 1 [67, 3174], .cut 1 [3141], .cut 16 [3108, 3139], .cut 1 [3139, 3174], .cut 1 [3141], .cut 26 [3141], .cut 104 [3141], .cut 46 [3141], .cut 26 [3141], .cut 12 [3139], .cut 1 [69, 3172], .cut 1 [65, 3172], .cut 24 [3139, 3174], .cut 25 [3141, 3172], .cut 1 [3139, 2146], .cut 26 [3139], .cut 36 [3139], .cut 36 [3139], .cut 26 [3139]] (by decide +kernel)

def group685_2States : List Position := (readCodes 2 0xa65965).map (stepNumber 0xffffffffcccccccc nodeState685)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group685_2 : verifiedNodes 0xffffffffcccccccc target 7 group685_2States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 24 [3139, 3174], .cut 25 [3139, 3174]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound685 : excluded 0xffffffffcccccccc target 8 nodeState685 :=
  joinSelected (ps := (group685_0States ++ (group685_1States ++ (group685_2States ++ [])))) (codes := (readCodes 153 0x8649268248231c71c78239268238641c71c74d869c4980871c708708769c0874d81c70c7087823087000927927000823823087927087000e3ae3a0001c71c7000e3ae3a0001c71c700082382300092792700082382300092792700000086600069c69c0001c71c700069c69c0001c71c7000a2ba2b000823823000a2ba2b00082382300000028f0000000000000000000000000000000000000001c71c77973cf3c77971c71c70003cf1cf797823797000a2ba2b000823823797a2b7970000004dc78f00078f2dc0002dc2dc0002dc78f00078fb8f000b8f000000000000000000b8f000b8f)) (by decide) (by decide) (by decide +kernel) (verified_append group685_0 (verified_append group685_1 (verified_append group685_2 (show verifiedNodes 0xffffffffcccccccc target 7 [] from True.intro))))

end Rowsffffffffcccccccch11

end SixInput128114
