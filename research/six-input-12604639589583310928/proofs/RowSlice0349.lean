import RowSlice0348

namespace SixInput128114
open SynthesisBounds TableRestriction

namespace Rowsffffffffcccccccch11
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group672_1 : verifiedNodes 0xffffffffcccccccc target 7 group672_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 12 [5], .cut 26 [3141]] (by decide +kernel)

def nodeState674 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f00000000, 0xf0f0f0f0c0c0c0c, 0x3333333344444444, 0x5555555544444444], 3689348815028241476, 1145324612, 3689348813882916864, 1)

def group674_0States : List Position := (readCodes 25 0x863b53a53953853b43743732632532432731631531431760560750550a40640940440930530).map (stepNumber 0xffffffffcccccccc nodeState674)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group674_0 : verifiedNodes 0xffffffffcccccccc target 6 group674_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 1 [1093, 38, 1120], .cut 71 [5, 1088], .cut 12 [5, 1088], .cut 71 [5, 1088], .cut 12 [5, 1088], .cut 12 [5, 1088], .cut 1 [3141, 1094], .cut 1 [3141], .cut 36 [3141, 3265, 1120], .cut 72 [3141, 1089], .cut 6 [5, 1088], .cut 7 [5, 1088], .cut 6 [5, 1088], .cut 6 [3141, 38, 1120], .cut 8 [5, 1088], .cut 9 [5, 1088], .cut 8 [5, 1088], .cut 9 [5, 1088], .cut 12 [5, 1088], .cut 1 [69, 38, 1120], .cut 1 [65, 38, 1120], .cut 29 [2049], .cut 25 [3141, 38, 1120], .cut 24 [5, 1088], .cut 26 [5, 1088]] (by decide +kernel)

def group674_1States : List Position := (readCodes 3 0xb63a63963).map (stepNumber 0xffffffffcccccccc nodeState674)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group674_1 : verifiedNodes 0xffffffffcccccccc target 6 group674_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 36 [3232, 1088], .cut 36 [3232, 1088], .cut 26 [5, 1088]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound674 : excluded 0xffffffffcccccccc target 7 nodeState674 :=
  joinSelected (ps := (group674_0States ++ (group674_1States ++ []))) (codes := (readCodes 231 0x8649261c7823bb01c7823926823864bb08634d8e3a4d8087926087087e3a0874d89264d84d88234d80879270870878230874d89274d8000e3ae3a000926926000e3ae3a0009269260008238230009279270008238230009279270000008664dc9264dc797b2e7977979267974dcb2e4dc4dc8234dc797a2b7977978237974dca2b4dc7970870874dc28f08f4dc08708779728f287797000797c7a000c7ac7a000c7a7970007971d89261d878fd3678f78f92678f1d8d361d81d88231d878fc3378f78f82378f1d8c331d878f0870872dc4970972dc08708778f49748778f00078fa7a000a7aa7a000a7a78f00078f78fba77871d87977871d8ba71d878f79778f1e80001e89079269079070009071e8926fa01e8000b8f9078239079070009071e88238230000000e80000870879070009070000000e4b0f797b07907ba7907907797907b0fba790fd1778fd07907a7a90790778f907d17a7a917)) (by decide) (by decide) (by decide +kernel) (verified_append group674_0 (verified_append group674_1 (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro)))

def group672_2States : List Position := (readCodes 25 0xa74974874b64a64964864b54754743643543443742642542442771a71971571b70770960560).map (stepNumber 0xffffffffcccccccc nodeState672)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group672_2 : verifiedNodes 0xffffffffcccccccc target 7 group672_2States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 62 [3141], .cut 16 [3108, 37], .cut 72 [3141], .cut 1 [3141, 3110], .cut 36 [3232, 3174], .cut 36 [3232, 3174], .cut 120 [3232], .cut 72 [3141], .cut 6 [5], .cut 7 [5], .cut 6 [5], .cut 6 [5, 3174], .cut 8 [5], .cut 9 [5], .cut 8 [5], .cut 9 [5], .cut 12 [5], .cut 1 [69, 38], .cut 1 [5, 98], .cut 24 [5, 3174], .cut 25 [5, 3174], .cut 1 [5, 2146], .cut 26 [5], .cut 36 [3232], .cut 36 [3232]] (by decide +kernel)

def group672_3States : List Position := (readCodes 3 0xa65965b74).map (stepNumber 0xffffffffcccccccc nodeState672)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group672_3 : verifiedNodes 0xffffffffcccccccc target 7 group672_3States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 26 [5], .cut 24 [5, 3174], .cut 25 [5, 3174]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound672 : excluded 0xffffffffcccccccc target 8 nodeState672 :=
  joinSelected (ps := (group672_0States ++ ([nodeState673] ++ (group672_1States ++ ([nodeState674] ++ (group672_2States ++ (group672_3States ++ []))))))) (codes := (readCodes 228 0x864926824823bb0823823926823864bb08634d8e3a4d8087926087087e3a0874d89264d8087823087000927927000823823087927087000e3ae3a000926926000e3ae3a0009269260008238230009279270008238230009279270000008664dc9264dc797b2e7977979267974dcb2e4dc797823797c7aa2b82bc7a823823797a2b7977970870874dc28f08f4dc08708779728f287797000797c7a000c7ac7a000c7a7970007971d89261d878fd3678f78f92678f1d8d361d878f82378fa7ac33833a7a82382378fc3378f78f0870872dc4970972dc08708778f49748778f00078fa7a000a7aa7a000a7a78f00078f78fba77871d87977871d8ba71d878f79778f1e80001e8000926926000000fa00000001c70000000000000870870004d84d80000870870004d84d80000000000007977970004dc4dc0007977970004dc4dc00078f78f0001d81d800078f78f0001d81d8000000b8f)) (by decide) (by decide) (by decide +kernel) (verified_append group672_0 (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState673] from ⟨nodeBound673, True.intro⟩) (verified_append group672_1 (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState674] from ⟨nodeBound674, True.intro⟩) (verified_append group672_2 (verified_append group672_3 (show verifiedNodes 0xffffffffcccccccc target 7 [] from True.intro)))))))

def group661_2States : List Position := (readCodes 4 0xc21f60e60d60).map (stepNumber 0xffffffffcccccccc nodeState661)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group661_2 : verifiedNodes 0xffffffffcccccccc target 8 group661_2States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 36 [3141], .cut 120 [], .cut 120 [], .cut 3 [3141]] (by decide +kernel)

def nodeState675 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xffffff00cccccc, 0xf0f0f0f00000000, 0xf0f0f0f0c0c0c0c, 0x3333333300000000, 0x5555555544444444], 72057589756382412, 281470681795788, 71777214291247308, 1)

def group675_0States : List Position := (readCodes 25 0x971a61961a51951741a41641241941541141441b31731b21621b30730330630530830430030).map (stepNumber 0xffffffffcccccccc nodeState675)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group675_0 : verifiedNodes 0xffffffffcccccccc target 7 group675_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 0 [3141], .cut 0 [3141], .cut 43 [3141], .cut 7 [3141], .cut 0 [3141], .cut 7 [3141], .cut 7 [3141], .cut 71 [2148], .cut 3 [1124, 3174], .cut 3 [1124, 3174], .cut 1 [3172, 3174], .cut 3 [1124, 3174], .cut 6 [1124], .cut 7 [2148], .cut 7 [2148], .cut 71 [2148], .cut 6 [1124], .cut 6 [1124], .cut 6 [1124, 3174], .cut 6 [1124, 3174], .cut 13 [1124, 1126], .cut 6 [1124, 3174], .cut 48 [1124, 3174], .cut 19 [1124, 3174], .cut 45 [3141]] (by decide +kernel)

def group675_1States : List Position := (readCodes 11 0x742a42642242942542142442b32732a71).map (stepNumber 0xffffffffcccccccc nodeState675)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group675_1 : verifiedNodes 0xffffffffcccccccc target 7 group675_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 15 [1124, 3174], .cut 1 [2148, 3174], .cut 3 [1124, 3174], .cut 8 [1124], .cut 9 [2179], .cut 9 [2179], .cut 71 [2148], .cut 8 [1124], .cut 8 [1124], .cut 8 [1124, 3174], .cut 75 [3141]] (by decide +kernel)

def nodeState676 : Position := ([0xcccccccc, 0xffff0000cccc, 0xffffff00cccccc, 0xf0f0f0f00000000, 0xf0f0f0f0c0c0c0c, 0xfff0fff0ccc0ccc, 0x3333333300000000, 0x5555555544444444], 1152657617735912652, 71777214291247308, 1085102592520621068, 1)

def group676_0States : List Position := (readCodes 2 0x353052).map (stepNumber 0xffffffffcccccccc nodeState676)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group676_0 : verifiedNodes 0xffffffffcccccccc target 6 group676_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 6 [3141], .cut 8 [69, 1157]] (by decide +kernel)

def nodeState677 : Position := ([0xcccccccc, 0xffff0000cccc, 0xffffff00cccccc, 0xccc0ccc0ccc0ccc, 0xf0f0f0f00000000, 0xf0f0f0f0c0c0c0c, 0x5555555544444444], 922126094231669964, 1152657617735912652, 3689348813882916864, 2)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound677 : excluded 0xffffffffcccccccc target 6 nodeState677 :=
  joinSelected (ps := []) (codes := (readCodes 24 0x1c73c71c71cf08708f0879279278238239277977974dcc7a8231d81d83d89079071e890f)) (by decide) (by decide) (by decide +kernel) (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound676 : excluded 0xffffffffcccccccc target 7 nodeState676 :=
  joinSelected (ps := (group676_0States ++ ([nodeState677] ++ []))) (codes := (readCodes 59 0x8241c78231c71c73c71c71cf823000823b274980870870c708792782308708fe3a1c7e3a1c78239278239270008661c749c1c74dc4dcc7a8234dc7977974dc0000874dc0876974dcc7ac7a4dcba71d81d83d8b87b871e8b8f)) (by decide) (by decide) (by decide +kernel) (verified_append group676_0 (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState677] from ⟨nodeBound677, True.intro⟩) (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro)))

def group675_2States : List Position := (readCodes 25 0xb53a53653253953853453053b43743343a43643243943543143843443043b72872a62962a52).map (stepNumber 0xffffffffcccccccc nodeState675)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group675_2 : verifiedNodes 0xffffffffcccccccc target 7 group675_2States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 8 [1124, 3174], .cut 1 [1124, 3174], .cut 40 [1124, 3174], .cut 41 [1124, 3174], .cut 42 [3141], .cut 53 [], .cut 53 [1155], .cut 53 [3141], .cut 7 [2148], .cut 7 [2148], .cut 71 [2148], .cut 53 [1155], .cut 53 [1155], .cut 71 [2148], .cut 53 [3141], .cut 7 [2148], .cut 53 [3141], .cut 6 [67, 3174], .cut 43 [3141], .cut 6 [67, 3174], .cut 13 [1093], .cut 13 [1093], .cut 43 [3141], .cut 13 [1093], .cut 6 [3139, 3174]] (by decide +kernel)

end Rowsffffffffcccccccch11

end SixInput128114
