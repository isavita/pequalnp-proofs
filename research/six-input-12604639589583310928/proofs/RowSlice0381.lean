import RowSlice0380

namespace SixInput128114
open SynthesisBounds TableRestriction

namespace Rowsffffffffcccccccch11
def group819_5States : List Position := (readCodes 1 0xc42).map (stepNumber 0xffffffffcccccccc nodeState819)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group819_5 : verifiedNodes 0xffffffffcccccccc target 7 group819_5States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 81 [5, 1088]] (by decide +kernel)

def nodeState852 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x3333333344444444, 0x33ff33ff44cc44cc, 0x5555555544444444], 3746770586459456716, 71777214291247308, 3689348815028241476, 1)

def group852_0States : List Position := (readCodes 9 0x642751651551451750650550450).map (stepNumber 0xffffffffcccccccc nodeState852)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group852_0 : verifiedNodes 0xffffffffcccccccc target 6 group852_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 8 [5, 1088], .cut 1 [5, 1088, 1191], .cut 35 [1061], .cut 1 [5, 1088, 3239], .cut 4 [5, 1088], .cut 82 [5, 3136], .cut 4 [5, 1088], .cut 47 [4, 1088], .cut 8 [5, 1088]] (by decide +kernel)

def nodeState853 : Position := ([0xcccccccc, 0xffff0000cccc, 0xf0f0f0f0c0c0c0c, 0x3300330044004400, 0x3333333344444444, 0x33ff33ff44cc44cc, 0x5555555544444444], 3674993372168209408, 71777214291247308, 3689348815028241476, 3)

def group853_0States : List Position := (readCodes 1 0x353).map (stepNumber 0xffffffffcccccccc nodeState853)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group853_0 : verifiedNodes 0xffffffffcccccccc target 5 group853_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 1 [5, 1088]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound853 : excluded 0xffffffffcccccccc target 6 nodeState853 :=
  joinSelected (ps := (group853_0States ++ [])) (codes := (readCodes 39 0x4dcba79264dc1c71c782386382bb26797797926000a234d80870874d84dc087087ba74d80870874d808728708f0871d878f78778790790fb07907)) (by decide) (by decide) (by decide +kernel) (verified_append group853_0 (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro))

def group852_1States : List Position := (readCodes 1 0x752).map (stepNumber 0xffffffffcccccccc nodeState852)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group852_1 : verifiedNodes 0xffffffffcccccccc target 6 group852_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 81 [5, 1088]] (by decide +kernel)

def nodeState854 : Position := ([0xcccccccc, 0xffff0000cccc, 0xf0f0f0f0c0c0c0c, 0x3300330044004400, 0x3333333344444444, 0x33ff33ff44cc44cc, 0x5555555544444444], 3674993372168209408, 71777214291247308, 3746770586459456716, 3)

def group854_0States : List Position := (readCodes 1 0x353).map (stepNumber 0xffffffffcccccccc nodeState854)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group854_0 : verifiedNodes 0xffffffffcccccccc target 5 group854_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 1 [5, 1088]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound854 : excluded 0xffffffffcccccccc target 6 nodeState854 :=
  joinSelected (ps := (group854_0States ++ [])) (codes := (readCodes 39 0x4dcba79264dc1c71c782386382bb26797797926000a234d80870874d84dc087087ba74d80870874d808728708f0871d878f78778790790fb07907)) (by decide) (by decide) (by decide +kernel) (verified_append group854_0 (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro))

def nodeState855 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0x30f030f040c040c, 0xf0f0f0f0c0c0c0c, 0x3333333344444444, 0x5555555544444444], 220398269791732748, 1085102592520621068, 3746770586459456716, 0)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound855 : excluded 0xffffffffcccccccc target 6 nodeState855 :=
  joinSelected (ps := []) (codes := (readCodes 29 0x1c71c7823863e3a926bab926e3a926e3a9268239278239270877974dcc7a79778fa7aa7a78f9070e40e4907)) (by decide) (by decide) (by decide +kernel) (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro)

def group852_2States : List Position := (readCodes 2 0x653553).map (stepNumber 0xffffffffcccccccc nodeState852)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group852_2 : verifiedNodes 0xffffffffcccccccc target 6 group852_2States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 55 [5, 1088], .cut 38 [5, 1088]] (by decide +kernel)

def nodeState856 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x30f030f040c040c0, 0x3333333344444444, 0x5555555544444444], 3526372316667723968, 1085102592520621068, 3746770586459456716, 3)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound856 : excluded 0xffffffffcccccccc target 6 nodeState856 :=
  joinSelected (ps := []) (codes := (readCodes 29 0x1c71c7823863926bb0926bb0927823927823e3a926bab9260874dc7977974dc2dc78f78f2dc0e49079070e4)) (by decide) (by decide) (by decide +kernel) (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro)

def group852_3States : List Position := (readCodes 6 0xb65a65965865b54754).map (stepNumber 0xffffffffcccccccc nodeState852)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group852_3 : verifiedNodes 0xffffffffcccccccc target 6 group852_3States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 8 [5, 1088], .cut 8 [5, 1088], .cut 92 [5, 1088], .cut 1 [5, 1088, 1093], .cut 1 [2051, 38, 1120], .cut 9 [5, 1088]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound852 : excluded 0xffffffffcccccccc target 7 nodeState852 :=
  joinSelected (ps := (group852_0States ++ ([nodeState853] ++ (group852_1States ++ ([nodeState854] ++ ([nodeState855] ++ (group852_2States ++ ([nodeState856] ++ (group852_3States ++ []))))))))) (codes := (readCodes 108 0x926926000bb0bb0000926926000bb0bb08649261c7823bb01c7823926823864bb0863000000a2b4d8e3a4d8087926087087e3a0874d89264d8bab000bab087000087087000087bab000bab4d88234d80879270870878230874d89274d8c7a926926797b2e797797926797c7ab2eb260000004dc0008238237970007972dc0002dc78f00078f78f00078f2dc0002dc2ec0002ec9070009079070009072ec0002ec)) (by decide) (by decide) (by decide +kernel) (verified_append group852_0 (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState853] from ⟨nodeBound853, True.intro⟩) (verified_append group852_1 (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState854] from ⟨nodeBound854, True.intro⟩) (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState855] from ⟨nodeBound855, True.intro⟩) (verified_append group852_2 (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState856] from ⟨nodeBound856, True.intro⟩) (verified_append group852_3 (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro)))))))))

def group819_6States : List Position := (readCodes 1 0xe42).map (stepNumber 0xffffffffcccccccc nodeState819)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group819_6 : verifiedNodes 0xffffffffcccccccc target 7 group819_6States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 8 [5, 1088]] (by decide +kernel)

def nodeState857 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x3300330044004400, 0x3333333344444444, 0x5555555544444444], 3674993372168209408, 71777214291247308, 3689348815028241476, 3)

def group857_0States : List Position := (readCodes 9 0x542741641541441740640540440).map (stepNumber 0xffffffffcccccccc nodeState857)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group857_0 : verifiedNodes 0xffffffffcccccccc target 6 group857_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 1 [5, 1088, 3077], .cut 1 [5, 1088], .cut 112 [1061], .cut 1 [5, 1088], .cut 4 [5, 1088], .cut 82 [5, 3136], .cut 4 [5, 1088], .cut 43 [5, 1088], .cut 8 [5, 1088]] (by decide +kernel)

def nodeState858 : Position := ([0xcccccccc, 0xffff0000cccc, 0xf0f0f0f0c0c0c0c, 0x3300330044004400, 0x3333333344444444, 0x33ff33ff44cc44cc, 0x5555555544444444], 3746770586459456716, 71777214291247308, 3674993372168209408, 1)

def group858_0States : List Position := (readCodes 1 0x353).map (stepNumber 0xffffffffcccccccc nodeState858)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group858_0 : verifiedNodes 0xffffffffcccccccc target 5 group858_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 1 [5, 1088]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound858 : excluded 0xffffffffcccccccc target 6 nodeState858 :=
  joinSelected (ps := (group858_0States ++ [])) (codes := (readCodes 39 0x4dcba79264dc1c71c782386382bb26797797926000a234d80870874d84dc087087ba74d80870874d808728708f0870dc78f78f3d84dc9079072e4)) (by decide) (by decide) (by decide +kernel) (verified_append group858_0 (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro))

def group857_1States : List Position := (readCodes 1 0x443).map (stepNumber 0xffffffffcccccccc nodeState857)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group857_1 : verifiedNodes 0xffffffffcccccccc target 6 group857_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 38 [5, 1088]] (by decide +kernel)

def nodeState859 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x3333333344444444, 0x3f0f3f0f4c0c4c0c, 0x5555555544444444], 4543919883973053452, 1085102592520621068, 3674993372168209408, 1)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound859 : excluded 0xffffffffcccccccc target 6 nodeState859 :=
  joinSelected (ps := []) (codes := (readCodes 33 0xb2e926b2e9261c71c7823863927823823927a2e28f28f92608782328f28f927ba74dc7977971d878f78f1d8907b0fb0f907)) (by decide) (by decide) (by decide +kernel) (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro)

end Rowsffffffffcccccccch11

end SixInput128114
