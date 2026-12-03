import RowSlice0400

namespace SixInput128114
open SynthesisBounds TableRestriction

namespace Rowsffffffffcccccccch11
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group967_0 : verifiedNodes 0xffffffffcccccccc target 5 group967_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 9 [3077, 1027], .cut 9 [1061, 3110, 1028], .cut 8 [3137, 3110, 1028], .cut 72 [34]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound967 : excluded 0xffffffffcccccccc target 6 nodeState967 :=
  joinSelected (ps := (group967_0States ++ [])) (codes := (readCodes 72 0x1c708708769c4d849869c0870871c74d80c700008708782386628f8230870870008668668641c71c78233cf3cf8231c71c78643cf3cfc7a8237974dca2b7974dc8234dcc7aa2b82b78f82378f1d8c331d81d88231d878fc3378f3ee0001e60a38230a30a30000a33ee823823)) (by decide) (by decide) (by decide +kernel) (verified_append group967_0 (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro))

def group966_1States : List Position := (readCodes 10 0x864b63663863463063b53853a43643).map (stepNumber 0xffffffffcccccccc nodeState966)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group966_1 : verifiedNodes 0xffffffffcccccccc target 6 group966_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 55 [3077, 2051], .cut 16 [1058, 3109, 1027], .cut 79 [3077, 1027], .cut 27 [1091, 2150], .cut 8 [], .cut 8 [], .cut 8 [3077, 1027], .cut 8 [], .cut 9 [3077, 1027], .cut 24 [1091, 3110, 1028]] (by decide +kernel)

def nodeState968 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xfff0fff0ccc0ccc, 0x4c4c4c4c0c0c0c0c, 0x5555555544444444, 0x5f5f5f5f0c0c0c0c], 5497853134615874572, 3689348813882916864, 6872316418219314188, 3)

def group968_0States : List Position := (readCodes 1 0x43).map (stepNumber 0xffffffffcccccccc nodeState968)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group968_0 : verifiedNodes 0xffffffffcccccccc target 5 group968_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 8 [3137, 3110, 1028]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound968 : excluded 0xffffffffcccccccc target 6 nodeState968 :=
  joinSelected (ps := (group968_0States ++ [])) (codes := (readCodes 25 0x1c769c69c1c708769c1c769c1c7823b2b8230008234dc4dc82b78f2dc2dc78f1e60a30a3823)) (by decide) (by decide) (by decide +kernel) (verified_append group968_0 (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound966 : excluded 0xffffffffcccccccc target 7 nodeState966 :=
  joinSelected (ps := (group966_0States ++ ([nodeState967] ++ (group966_1States ++ ([nodeState968] ++ []))))) (codes := (readCodes 108 0x1c708708769c4d849869c0870871c74d80c7000866866823087087823866823000087087864e3a8248231c71c7823e3a8238641c71c7000087087bab00028fbab0870870000000000001c71c7bab3cf3cfbab1c71c70003cf3cfbab823823000000000000823823bab000b2b0000870874dc0004dc4dc08708700000028778f0870872dc4970972dc08708778f4974871e80870870a38660a30a30870871e8866b8f)) (by decide) (by decide) (by decide +kernel) (verified_append group966_0 (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState967] from ⟨nodeBound967, True.intro⟩) (verified_append group966_1 (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState968] from ⟨nodeBound968, True.intro⟩) (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro)))))

def nodeState969 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0xfff0fff0ccc0ccc, 0x3333333300000000, 0x5555555544444444, 0x5f5f5f5f0c0c0c0c], 6872316418219314188, 1085102592520621068, 6148914689804861440, 1)

def group969_0States : List Position := (readCodes 3 0x54372072).map (stepNumber 0xffffffffcccccccc nodeState969)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group969_0 : verifiedNodes 0xffffffffcccccccc target 6 group969_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 8 [], .cut 9 [2115, 100], .cut 1 [3077, 1027]] (by decide +kernel)

def nodeState970 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xccc0ccc0ccc0ccc, 0xf0f0f0f0c0c0c0c, 0x5555555544444444, 0x5f5f5f5f0c0c0c0c], 922126094231669964, 1152657617735912652, 3689348813882916864, 2)

def group970_0States : List Position := (readCodes 2 0x363063).map (stepNumber 0xffffffffcccccccc nodeState970)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group970_0 : verifiedNodes 0xffffffffcccccccc target 5 group970_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 8 [3137], .cut 72 [34]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound970 : excluded 0xffffffffcccccccc target 6 nodeState970 :=
  joinSelected (ps := (group970_0States ++ [])) (codes := (readCodes 28 0x1c769c69c1c70008238230001c73cf1c73cf9238238238277977974dc82b78f1d81d878f1e60a30a3823)) (by decide) (by decide) (by decide +kernel) (verified_append group970_0 (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro))

def group969_1States : List Position := (readCodes 5 0x75374274174074).map (stepNumber 0xffffffffcccccccc nodeState969)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group969_1 : verifiedNodes 0xffffffffcccccccc target 6 group969_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 8 [], .cut 8 [3077, 1027], .cut 8 [], .cut 9 [], .cut 64 [1091, 67]] (by decide +kernel)

def nodeState971 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0xfff0fff0ccc0ccc, 0x4c4c4c4c0c0c0c0c, 0x5555555544444444], 5497853134615874572, 3689348813882916864, 6872316418219314188, 3)

def group971_0States : List Position := (readCodes 2 0x254054).map (stepNumber 0xffffffffcccccccc nodeState971)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group971_0 : verifiedNodes 0xffffffffcccccccc target 5 group971_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 8 [3137], .cut 8 []] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound971 : excluded 0xffffffffcccccccc target 6 nodeState971 :=
  joinSelected (ps := (group971_0States ++ [])) (codes := (readCodes 24 0x69c1c769c1c78230008230000870878238668234dc4dc82b78f2dc2dc78f9070a3b8f907)) (by decide) (by decide) (by decide +kernel) (verified_append group971_0 (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound969 : excluded 0xffffffffcccccccc target 7 nodeState969 :=
  joinSelected (ps := (group969_0States ++ ([nodeState970] ++ (group969_1States ++ ([nodeState971] ++ []))))) (codes := (readCodes 41 0x1c769c69c1c70008238230008241c78231c70000000000001c73cf1c73cf82300082300008769c1c769c1c70004dc4dc00078f2dc2dc78f1e80a3b8fb8f)) (by decide) (by decide) (by decide +kernel) (verified_append group969_0 (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState970] from ⟨nodeBound970, True.intro⟩) (verified_append group969_1 (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState971] from ⟨nodeBound971, True.intro⟩) (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro)))))

def group965_1States : List Position := (readCodes 9 0x954854454054763a63663263963).map (stepNumber 0xffffffffcccccccc nodeState965)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group965_1 : verifiedNodes 0xffffffffcccccccc target 7 group965_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 72 [1091], .cut 26 [1091], .cut 26 [1091], .cut 72 [1091], .cut 72 [1091], .cut 1 [3077], .cut 1 [1091, 3110], .cut 1 [3077], .cut 1 [1091, 3110]] (by decide +kernel)

def nodeState972 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xccc0ccc0ccc0ccc, 0xf0f0f0f0c0c0c0c, 0x5555555500000000, 0x5555555544444444], 922126094231669964, 1152657617735912652, 3689348813882916864, 2)

def group972_0States : List Position := (readCodes 4 0x553453730530).map (stepNumber 0xffffffffcccccccc nodeState972)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group972_0 : verifiedNodes 0xffffffffcccccccc target 6 group972_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 9 [3077], .cut 9 [1061, 3110], .cut 72 [1091, 2112], .cut 55 [2049]] (by decide +kernel)

def nodeState973 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0x88808880ccc0ccc, 0xccc0ccc0ccc0ccc, 0xf0f0f0f0c0c0c0c, 0x5555555544444444], 614750729559346380, 922126094231669964, 6148914689804861440, 2)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound973 : excluded 0xffffffffcccccccc target 6 nodeState973 :=
  joinSelected (ps := []) (codes := (readCodes 29 0x4980870870c71c73cf1c73cf1c73cf1c73cf087866087866864c7a4dc4dcc7a78f1d81d878fb0f0a30e4b0f)) (by decide) (by decide) (by decide +kernel) (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro)

def group972_1States : List Position := (readCodes 3 0xb65765753).map (stepNumber 0xffffffffcccccccc nodeState972)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group972_1 : verifiedNodes 0xffffffffcccccccc target 6 group972_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 72 [1091, 2112], .cut 72 [1091, 2112], .cut 1 [5, 1124, 2144]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound972 : excluded 0xffffffffcccccccc target 7 nodeState972 :=
  joinSelected (ps := (group972_0States ++ ([nodeState973] ++ (group972_1States ++ [])))) (codes := (readCodes 75 0x9268641c71c78233cf3cf8231c71c78643cf3cf86400086482300082382300082386400086492708708782386628f823087087927866866c7a8237974dca2b7974dc8234dcc7aa2b82b78f82378f1d8c331d81d88231d878fc3378f3ee0001e60e48238230e40000e43ee823823)) (by decide) (by decide) (by decide +kernel) (verified_append group972_0 (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState973] from ⟨nodeBound973, True.intro⟩) (verified_append group972_1 (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro))))

end Rowsffffffffcccccccch11

end SixInput128114
