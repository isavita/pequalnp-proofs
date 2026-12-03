import RowSlice0041

namespace SixInput128114
open SynthesisBounds TableRestriction

namespace Rowsfffff0f0ccccc0c0h10
def nodeState16 : Position := ([0xccccc0c0, 0xff00f000cc00c0, 0xf0f00000c0c0000, 0x333330300000c0c0, 0x5555505044444040, 0x773370304400c0c0], 8589332266927308992, 3689345502463180992, 6124983455294963712, 1)

def group16_0States : List Position := (readCodes 1 0x54).map (stepNumber 0xfffff0f0ccccc0c0 nodeState16)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group16_0 : verifiedNodes 0xfffff0f0ccccc0c0 target 4 group16_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 5 [67]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound16 : excluded 0xfffff0f0ccccc0c0 target 5 nodeState16 :=
  joinSelected (ps := (group16_0States ++ [])) (codes := (readCodes 21 0x69c1c71c70001d81c778f1c7bae497c66c664974dcc7a7977974b39079074b3)) (by decide) (by decide) (by decide +kernel) (verified_append group16_0 (show verifiedNodes 0xfffff0f0ccccc0c0 target 4 [] from True.intro))

def group14_2States : List Position := (readCodes 6 0xb54754653453743643).map (stepNumber 0xfffff0f0ccccc0c0 nodeState14)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group14_2 : verifiedNodes 0xfffff0f0ccccc0c0 target 5 group14_2States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 19 [], .cut 18 [100, 1088], .cut 20 [3075], .cut 21 [1120], .cut 5 [67], .cut 1 [2, 133]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound14 : excluded 0xfffff0f0ccccc0c0 target 6 nodeState14 :=
  joinSelected (ps := (group14_0States ++ ([nodeState15] ++ (group14_1States ++ ([nodeState16] ++ (group14_2States ++ [])))))) (codes := (readCodes 78 0x3cf1d81c71c778f00078f78f1c71c71d80001d71d80001d878f00078f78f00078f1d80001d84d80004984971c71c74970004974d81c71c7497000497bbb000bbbbbb000bbb497000497497c33497c6678f78fc66c3348749778f487000000797907000907b0f000b0fb0f000b0f907000907)) (by decide) (by decide) (by decide +kernel) (verified_append group14_0 (verified_append (show verifiedNodes 0xfffff0f0ccccc0c0 target 5 [nodeState15] from ⟨nodeBound15, True.intro⟩) (verified_append group14_1 (verified_append (show verifiedNodes 0xfffff0f0ccccc0c0 target 5 [nodeState16] from ⟨nodeBound16, True.intro⟩) (verified_append group14_2 (show verifiedNodes 0xfffff0f0ccccc0c0 target 5 [] from True.intro))))))

def group9_3States : List Position := (readCodes 1 0xc32).map (stepNumber 0xfffff0f0ccccc0c0 nodeState9)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group9_3 : verifiedNodes 0xfffff0f0ccccc0c0 target 6 group9_3States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 1 [100]] (by decide +kernel)

def nodeState17 : Position := ([0xccccc0c0, 0xff00f000cc00c0, 0xf0f00000c0c0000, 0x333330300000c0c0, 0x3f3f30300c0cc0c0, 0x5555505044444040], 4557414330840957120, 1085086035421691904, 3689345502463180992, 1)

def group17_0States : List Position := (readCodes 2 0x440040).map (stepNumber 0xfffff0f0ccccc0c0 nodeState17)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group17_0 : verifiedNodes 0xfffff0f0ccccc0c0 target 5 group17_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 6 [133, 1088], .cut 6 [133, 1088]] (by decide +kernel)

def nodeState18 : Position := ([0xc0cc0c0, 0xff00f000cc00c0, 0xf0f00000c0c0000, 0x333330300000c0c0, 0x3f3f30300c0cc0c0, 0x5555505044444040], 202162368, 3435970752, 4557414330840957120, 0)

def group18_0States : List Position := (readCodes 1 0x340).map (stepNumber 0xfffff0f0ccccc0c0 nodeState18)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group18_0 : verifiedNodes 0xfffff0f0ccccc0c0 target 4 group18_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 1 [100, 3141]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound18 : excluded 0xfffff0f0ccccc0c0 target 5 nodeState18 :=
  joinSelected (ps := (group18_0States ++ [])) (codes := (readCodes 50 0x1c77a01c77a01c769c1c769c91769c1c769c1c77bbc33c664871c73c71c71cf7974dc4dc797797c7ac337977974dc4dc7971c79071c77a00004b39079074b3907c66c07907b0790790790f)) (by decide) (by decide) (by decide +kernel) (verified_append group18_0 (show verifiedNodes 0xfffff0f0ccccc0c0 target 4 [] from True.intro))

def group17_1States : List Position := (readCodes 17 0xb43743a52952b42742b32632741641541441b40740340640540).map (stepNumber 0xfffff0f0ccccc0c0 nodeState17)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group17_1 : verifiedNodes 0xfffff0f0ccccc0c0 target 5 group17_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 1 [100, 1093], .cut 2 [1059], .cut 1 [100, 3141], .cut 1 [100, 3141], .cut 2 [1059], .cut 5 [67], .cut 18 [100, 1088], .cut 5 [67], .cut 18 [100, 1088], .cut 1 [100, 1026], .cut 1 [100, 1026], .cut 1 [100], .cut 1 [100, 1026], .cut 17 [1058], .cut 15 [100, 1026], .cut 1 [100], .cut 1 [100, 1026]] (by decide +kernel)

def nodeState19 : Position := ([0xccccc0c0, 0xff00f000cc00c0, 0xf0f00000c0c0000, 0x1515101004044040, 0x333330300000c0c0, 0x5555505044444040], 1519138110280319040, 4557414330840957120, 6148909171917209664, 0)

def group19_0States : List Position := (readCodes 3 0x132231131).map (stepNumber 0xfffff0f0ccccc0c0 nodeState19)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group19_0 : verifiedNodes 0xfffff0f0ccccc0c0 target 4 group19_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 18 [100, 1088], .cut 5 [67], .cut 21 [1058]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound19 : excluded 0xfffff0f0ccccc0c0 target 5 nodeState19 :=
  joinSelected (ps := (group19_0States ++ [])) (codes := (readCodes 17 0x1c778f78fc331d84974970004d87970000007971e69079071e6)) (by decide) (by decide) (by decide +kernel) (verified_append group19_0 (show verifiedNodes 0xfffff0f0ccccc0c0 target 4 [] from True.intro))

def group17_2States : List Position := (readCodes 2 0xa54954).map (stepNumber 0xfffff0f0ccccc0c0 nodeState17)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group17_2 : verifiedNodes 0xfffff0f0ccccc0c0 target 5 group17_2States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 22 [67], .cut 22 [67]] (by decide +kernel)

def nodeState20 : Position := ([0xccccc0c0, 0xff00f000cc00c0, 0xf0f00000c0c0000, 0x333330300000c0c0, 0x4040404040400000, 0x5555505044444040], 4629771061636890624, 4557414330840957120, 6148909171917209664, 3)

def group20_0States : List Position := (readCodes 2 0x240140).map (stepNumber 0xfffff0f0ccccc0c0 nodeState20)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group20_0 : verifiedNodes 0xfffff0f0ccccc0c0 target 4 group20_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 14 [100, 1061], .cut 7 [36]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound20 : excluded 0xfffff0f0ccccc0c0 target 5 nodeState20 :=
  joinSelected (ps := (group20_0States ++ [])) (codes := (readCodes 11 0x7a078f4974dc7977974dc907000000907)) (by decide) (by decide) (by decide +kernel) (verified_append group20_0 (show verifiedNodes 0xfffff0f0ccccc0c0 target 4 [] from True.intro))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound17 : excluded 0xfffff0f0ccccc0c0 target 6 nodeState17 :=
  joinSelected (ps := (group17_0States ++ ([nodeState18] ++ (group17_1States ++ ([nodeState19] ++ (group17_2States ++ ([nodeState20] ++ []))))))) (codes := (readCodes 72 0x1c71c70007a07a00001c71c70007a07a0c741c71c7c3369c69cc331c71c7c7469c69c00000078fc6669c69c0001c71c700069c69cc661c71c7000000497000c33c33c66000c667970007974dc0004dc4dc0004dc797000797000000000907000907907000907000000000)) (by decide) (by decide) (by decide +kernel) (verified_append group17_0 (verified_append (show verifiedNodes 0xfffff0f0ccccc0c0 target 5 [nodeState18] from ⟨nodeBound18, True.intro⟩) (verified_append group17_1 (verified_append (show verifiedNodes 0xfffff0f0ccccc0c0 target 5 [nodeState19] from ⟨nodeBound19, True.intro⟩) (verified_append group17_2 (verified_append (show verifiedNodes 0xfffff0f0ccccc0c0 target 5 [nodeState20] from ⟨nodeBound20, True.intro⟩) (show verifiedNodes 0xfffff0f0ccccc0c0 target 5 [] from True.intro)))))))

def group9_4States : List Position := (readCodes 5 0xe42d42c42f32e32).map (stepNumber 0xfffff0f0ccccc0c0 nodeState9)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group9_4 : verifiedNodes 0xfffff0f0ccccc0c0 target 6 group9_4States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 1 [100], .cut 1 [100], .cut 14 [100], .cut 17 [], .cut 15 [100]] (by decide +kernel)

def nodeState21 : Position := ([0xccccc0c0, 0xff00f000cc00c0, 0xf0f00000c0c0000, 0x333330300000c0c0, 0x5050505040404040, 0x5555505044444040], 5787213826776645696, 1085086035421691904, 6148909171917209664, 3)

def group21_0States : List Position := (readCodes 11 0x443942542741641541441740640540440).map (stepNumber 0xfffff0f0ccccc0c0 nodeState21)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group21_0 : verifiedNodes 0xfffff0f0ccccc0c0 target 5 group21_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 2 [3073], .cut 2 [], .cut 2 [3073], .cut 2 [], .cut 5 [67], .cut 23 [1059], .cut 5 [67], .cut 18 [100, 1088], .cut 1 [100, 1058], .cut 22 [67], .cut 2 [3]] (by decide +kernel)

def nodeState22 : Position := ([0xccccc0c0, 0xff00f000cc00c0, 0xf0f00000c0c0000, 0x333330300000c0c0, 0x5555505044444040, 0x737370704040c0c0], 8319116564100071616, 3689345502463180992, 5787213826776645696, 1)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound22 : excluded 0xfffff0f0ccccc0c0 target 5 nodeState22 :=
  joinSelected (ps := []) (codes := (readCodes 21 0x69c1c71c769c1d81c778f1c71d74d8c664974974dc7977974dc4b39079074b3)) (by decide) (by decide) (by decide +kernel) (show verifiedNodes 0xfffff0f0ccccc0c0 target 4 [] from True.intro)

end Rowsfffff0f0ccccc0c0h10

end SixInput128114
