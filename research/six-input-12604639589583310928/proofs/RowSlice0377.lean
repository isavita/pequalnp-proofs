import RowSlice0376

namespace SixInput128114
open SynthesisBounds TableRestriction

namespace Rowsffffffffcccccccch11
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound824 : excluded 0xffffffffcccccccc target 7 nodeState824 :=
  joinSelected (ps := (group824_0States ++ (group824_1States ++ []))) (codes := (readCodes 201 0x8649261c7823bb01c7823926823864bb0863866e3a826bab926826babe3abab866926866bab823823866927866866823823bab9279234dc9264dc797b2e7977979267974dcb2e4dc4dc8234dc797a2b7977978237974dca2b4dc7978667974dcbab4dc4dc8664dc797bab7971d89261d878fd3678f78f92678f1d8d361d81d88231d878fc3378f78f82378f1d8c331d878f86678f2dcc762dc2dc8662dc78fc7678f78fba77871d87977871d8ba71d878f79778f0e40000e40009269260000000e30e49260e30e40000a30008230a30000000000e48238230000000e80000000000009269260000000000009269260000000000008238230000000000008238230000000870007977970004dc4dc0007977970004dc4dc00078f78f0002dc2dc00078f78f0002dc2dc000000907)) (by decide) (by decide) (by decide +kernel) (verified_append group824_0 (verified_append group824_1 (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro)))

def nodeState825 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f00000000, 0xf0f0f0f0c0c0c0c, 0x3333333344444444, 0x5555555544444444], 1085102592318504960, 3435973836, 1085102592520621068, 3)

def group825_0States : List Position := (readCodes 24 0xb63a63963863b53a53953853b43743732632532432731631531431760560750550930530).map (stepNumber 0xffffffffcccccccc nodeState825)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group825_0 : verifiedNodes 0xffffffffcccccccc target 6 group825_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 1 [1093, 38, 1120], .cut 71 [5, 1088], .cut 1 [3141, 1094], .cut 1 [3141], .cut 36 [3141, 3265, 1120], .cut 72 [3141, 1089], .cut 6 [5, 1088], .cut 7 [5, 1088], .cut 6 [5, 1088], .cut 6 [3141, 38, 1120], .cut 8 [5, 1088], .cut 9 [5, 1088], .cut 8 [5, 1088], .cut 9 [5, 1088], .cut 12 [5, 1088], .cut 1 [69, 38, 1120], .cut 1 [65, 38, 1120], .cut 29 [2049], .cut 25 [3141, 38, 1120], .cut 24 [5, 1088], .cut 26 [5, 1088], .cut 36 [3232, 1088], .cut 36 [3232, 1088], .cut 26 [5, 1088]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound825 : excluded 0xffffffffcccccccc target 7 nodeState825 :=
  joinSelected (ps := (group825_0States ++ [])) (codes := (readCodes 198 0x8649261c7823bb01c7823926823864bb08634d8e3a4d8087926087087e3a0874d89264d84d88234d80879270870878230874d89274d8000e3ae3a000926926000e3ae3a0009269260008238230009279270008238230009279270000008664dc9264dc797b2e7977979267974dcb2e4dc4dc8234dc797a2b7977978237974dca2b4dc7970870874dc28f08f4dc08708779728f287797000797c7a000c7ac7a000c7a7970007971d89261d878fd3678f78f92678f1d8d361d81d88231d878fc3378f78f82378f1d8c331d878f0870872dc4970972dc08708778f49748778f00078fa7a000a7aa7a000a7a78f00078f78fba77871d87977871d8ba71d878f79778f1e80001e89079269079070009071e8926fa01e8000b8f9078239079070009071e88238230000000e4)) (by decide) (by decide) (by decide +kernel) (verified_append group825_0 (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro))

def group819_1States : List Position := (readCodes 13 0xc21f50750e50d50550c50f40740e40d40540c40).map (stepNumber 0xffffffffcccccccc nodeState819)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group819_1 : verifiedNodes 0xffffffffcccccccc target 7 group819_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 1 [5, 1088], .cut 1 [1061], .cut 16 [4], .cut 35 [1061], .cut 1 [], .cut 1 [5, 1088], .cut 1 [5, 1088], .cut 36 [3232, 1088], .cut 36 [3232, 1088], .cut 35 [1061], .cut 72 [1056], .cut 72 [1056], .cut 3 [5, 1088]] (by decide +kernel)

def nodeState826 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xffffff00cccccc, 0xf0f0f0f0c0c0c0c, 0x3333333344444444, 0x5555555544444444], 72057589756382412, 281470681795788, 71777214291247308, 1)

def group826_0States : List Position := (readCodes 15 0x951a41941b31731b21621b30730330630530830430030).map (stepNumber 0xffffffffcccccccc nodeState826)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group826_0 : verifiedNodes 0xffffffffcccccccc target 6 group826_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 0 [5, 1088], .cut 0 [5, 1088], .cut 43 [5, 1088], .cut 7 [5, 1088], .cut 0 [5, 1088], .cut 7 [5, 1088], .cut 7 [5, 1088], .cut 43 [5, 1088], .cut 3 [1124, 38, 1120], .cut 3 [1124, 38, 1120], .cut 1 [3172, 38, 1120], .cut 3 [1124, 38, 1120], .cut 13 [1124, 38, 1120], .cut 6 [1124, 38, 1120], .cut 82 [5, 3136]] (by decide +kernel)

def nodeState827 : Position := ([0xcccccccc, 0xcccc00008888, 0xff00ff00cc00cc, 0xffffff00cccccc, 0xf0f0f0f0c0c0c0c, 0x3333333344444444, 0x5555555544444444], 225176545429640, 281470681795788, 3689348815028241476, 2)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound827 : excluded 0xffffffffcccccccc target 6 nodeState827 :=
  joinSelected (ps := []) (codes := (readCodes 55 0x69c69c926bb04d80870874d84d80870874d892678f78ff2e83378f78fe3b087a7a08768f926ba7926b26ba7e3b833ba708708f0872877871d8926bb01d88230d8087bab0872dcba71d81d83d89070e41d8907)) (by decide) (by decide) (by decide +kernel) (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro)

def group826_1States : List Position := (readCodes 4 0xb32732a61961).map (stepNumber 0xffffffffcccccccc nodeState826)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group826_1 : verifiedNodes 0xffffffffcccccccc target 6 group826_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 45 [2053, 1088], .cut 15 [1124, 38, 1120], .cut 1 [2148, 38, 1120], .cut 3 [1124, 38, 1120]] (by decide +kernel)

def nodeState828 : Position := ([0xcccccccc, 0xffff0000cccc, 0xffffff00cccccc, 0xf0f0f0f0c0c0c0c, 0xfff0fff0ccc0ccc, 0x3333333344444444, 0x5555555544444444], 1152657617735912652, 71777214291247308, 1085102592520621068, 1)

def group828_0States : List Position := (readCodes 2 0x254042).map (stepNumber 0xffffffffcccccccc nodeState828)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group828_0 : verifiedNodes 0xffffffffcccccccc target 5 group828_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 6 [5, 1088], .cut 51 [1124, 2115]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound828 : excluded 0xffffffffcccccccc target 6 nodeState828 :=
  joinSelected (ps := (group828_0States ++ [])) (codes := (readCodes 45 0x1c71c7823863926ba7926b26823000823b274d80870874d84d80870874d808f4dcc3a9264dc4dcc7a8234dc7977974dc0000874dc087697ba71d81d83d8b0790790790f)) (by decide) (by decide) (by decide +kernel) (verified_append group828_0 (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro))

def group826_2States : List Position := (readCodes 1 0xa42).map (stepNumber 0xffffffffcccccccc nodeState826)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group826_2 : verifiedNodes 0xffffffffcccccccc target 6 group826_2States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 8 [1124, 38, 1120]] (by decide +kernel)

def nodeState829 : Position := ([0xcccccccc, 0xffff0000cccc, 0xffffff00cccccc, 0xf0f0f0f0c0c0c0c, 0x3333333344444444, 0x33ff33ff44cc44cc, 0x5555555544444444], 3746770586459456716, 71777214291247308, 3689348815028241476, 1)

def group829_0States : List Position := (readCodes 1 0x52).map (stepNumber 0xffffffffcccccccc nodeState829)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group829_0 : verifiedNodes 0xffffffffcccccccc target 5 group829_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 4 [5, 1088]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound829 : excluded 0xffffffffcccccccc target 6 nodeState829 :=
  joinSelected (ps := (group829_0States ++ [])) (codes := (readCodes 45 0x926ba7926ba81c71c782386382b4d80870874d8ba3087087ba74d80870874d8926797797f364dc797797000823797797e33087c7a087697ba71d81d83d80ec9079072e4)) (by decide) (by decide) (by decide +kernel) (verified_append group829_0 (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro))

def group826_3States : List Position := (readCodes 7 0xb43a43943843b62862a52).map (stepNumber 0xffffffffcccccccc nodeState826)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group826_3 : verifiedNodes 0xffffffffcccccccc target 6 group826_3States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 8 [1124, 38, 1120], .cut 41 [1124, 38, 1120], .cut 42 [5, 1088], .cut 6 [67, 38, 1120], .cut 13 [5, 1088], .cut 13 [5, 1088], .cut 6 [3139, 38, 1120]] (by decide +kernel)

def nodeState830 : Position := ([0xcccccccc, 0xffff0000cccc, 0x33333300444444, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x3333333344444444, 0x5555555544444444], 14411517953066052, 72057589756382412, 3689348815028241476, 0)

def group830_0States : List Position := (readCodes 2 0x132121).map (stepNumber 0xffffffffcccccccc nodeState830)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group830_0 : verifiedNodes 0xffffffffcccccccc target 5 group830_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 8 [1124, 38, 1120], .cut 4 [5, 1088]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound830 : excluded 0xffffffffcccccccc target 6 nodeState830 :=
  joinSelected (ps := (group830_0States ++ [])) (codes := (readCodes 33 0x69c69c926bb04d80870874d84d80870874d8926bb0926bb08230874d80874d87977970004dc78f78f0001d80e49079070e4)) (by decide) (by decide) (by decide +kernel) (verified_append group830_0 (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro))

def group826_4States : List Position := (readCodes 1 0x953).map (stepNumber 0xffffffffcccccccc nodeState826)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group826_4 : verifiedNodes 0xffffffffcccccccc target 6 group826_4States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 82 [5, 3136]] (by decide +kernel)

end Rowsffffffffcccccccch11

end SixInput128114
