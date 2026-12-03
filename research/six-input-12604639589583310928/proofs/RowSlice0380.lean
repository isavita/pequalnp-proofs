import RowSlice0379

namespace SixInput128114
open SynthesisBounds TableRestriction

namespace Rowsffffffffcccccccch11
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound844 : excluded 0xffffffffcccccccc target 7 nodeState844 :=
  joinSelected (ps := (group844_0States ++ ([nodeState845] ++ (group844_1States ++ [])))) (codes := (readCodes 138 0x8649261c7823bb01c7823926823864bb0863000d36d36000926926000d36d36000926926000000c334d8e3a4d8087926087087e3a0874d89264d84d88234d80879270870878230874d89274d80870000874970004974970004970870000874dc9264dc797b2e7977979267974dcb2e4dc4dc8234dc797a2b7977978237974dca2b4dc4dc0004dc7970007977970007974dc0004dc7970870874dc28f08f4dc08708779728f2871d89261d8000d36d360009269261d8d361d800000078f907000907d17000d17d17000d17907000907)) (by decide) (by decide) (by decide +kernel) (verified_append group844_0 (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState845] from ⟨nodeBound845, True.intro⟩) (verified_append group844_1 (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro))))

def group819_3States : List Position := (readCodes 5 0xc32f51e51d51c51).map (stepNumber 0xffffffffcccccccc nodeState819)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group819_3 : verifiedNodes 0xffffffffcccccccc target 7 group819_3States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 33 [5, 1088], .cut 73 [], .cut 15 [5, 1088], .cut 34 [5, 1088], .cut 50 [5, 1088]] (by decide +kernel)

def nodeState846 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0xfff0fff0ccc0ccc, 0x3333333344444444, 0x5555555544444444], 1152657617735912652, 71777214291247308, 1085102592520621068, 1)

def group846_0States : List Position := (readCodes 18 0x454054b43743a62962b42742b32632741641541441740640540440).map (stepNumber 0xffffffffcccccccc nodeState846)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group846_0 : verifiedNodes 0xffffffffcccccccc target 6 group846_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 51 [5, 1088], .cut 9 [5, 1088], .cut 69 [5, 1088], .cut 9 [5, 1088], .cut 3 [68, 38, 1120], .cut 13 [5, 1088], .cut 3 [2116, 38, 1120], .cut 13 [5, 1088], .cut 8 [5, 1088], .cut 38 [5, 1088], .cut 1 [3139, 38, 1120], .cut 38 [5, 1088], .cut 77 [2053, 1088], .cut 56 [1091, 38, 1120], .cut 1 [2115, 38, 1120], .cut 8 [5, 1088], .cut 78 [34], .cut 78 [34]] (by decide +kernel)

def nodeState847 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0x333033304440444, 0xf0f0f0f0c0c0c0c, 0x3333333344444444, 0x5555555544444444], 230531523575809092, 1152657617735912652, 3689348815028241476, 0)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound847 : excluded 0xffffffffcccccccc target 6 nodeState847 :=
  joinSelected (ps := []) (codes := (readCodes 25 0x3cf3cf926bae926b2e926b2e82308728f0874d8797797c7a4dc78fa7aa7a78fb0f907907b0f)) (by decide) (by decide) (by decide +kernel) (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro)

def group846_1States : List Position := (readCodes 3 0x654254954).map (stepNumber 0xffffffffcccccccc nodeState846)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group846_1 : verifiedNodes 0xffffffffcccccccc target 6 group846_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 55 [5, 1088], .cut 51 [2082], .cut 78 [2082]] (by decide +kernel)

def nodeState848 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xccc0ccc08880888, 0xf0f0f0f0c0c0c0c, 0x3333333344444444, 0x5555555544444444], 922126094160103560, 1152657617735912652, 3689348815028241476, 2)

def group848_0States : List Position := (readCodes 2 0x363163).map (stepNumber 0xffffffffcccccccc nodeState848)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group848_0 : verifiedNodes 0xffffffffcccccccc target 5 group848_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 93 [5, 1088, 1092], .cut 72 [1056]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound848 : excluded 0xffffffffcccccccc target 6 nodeState848 :=
  joinSelected (ps := (group848_0States ++ [])) (codes := (readCodes 25 0x3cf3cf926bae0009260009268234d80874d80877974dc4dc79778f1d81d878f9070e40e4907)) (by decide) (by decide) (by decide +kernel) (verified_append group848_0 (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro))

def group846_2States : List Position := (readCodes 5 0xb64a64964864b54).map (stepNumber 0xffffffffcccccccc nodeState846)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group846_2 : verifiedNodes 0xffffffffcccccccc target 6 group846_2States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 55 [5, 1088], .cut 79 [5, 1088], .cut 27 [2053, 1088], .cut 27 [2053, 1088], .cut 55 [5, 1088]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound846 : excluded 0xffffffffcccccccc target 7 nodeState846 :=
  joinSelected (ps := (group846_0States ++ ([nodeState847] ++ (group846_1States ++ ([nodeState848] ++ (group846_2States ++ [])))))) (codes := (readCodes 120 0x8649261c7823bb01c7823926823864bb0863000926926000b2eb2e000926926000b2eb2e0008238230000000000008238230000000004d8e3a4d8087926087087e3a0874d89264d84d88234d80879270870878230874d89274d800000028f4dc9264dc000b2eb2e0009269264dcb2e4dc4dc8234dcc7aa2b82bc7a8238234dca2b4dc0000007970000870874dc0004dc78f00078f1d80001d81d80001d878f00078fb0f000b0f907000907907000907b0f000b0f)) (by decide) (by decide) (by decide +kernel) (verified_append group846_0 (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState847] from ⟨nodeBound847, True.intro⟩) (verified_append group846_1 (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState848] from ⟨nodeBound848, True.intro⟩) (verified_append group846_2 (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro))))))

def group819_4States : List Position := (readCodes 1 0xe32).map (stepNumber 0xffffffffcccccccc nodeState819)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group819_4 : verifiedNodes 0xffffffffcccccccc target 7 group819_4States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 8 [5, 1088]] (by decide +kernel)

def nodeState849 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf000f000c000c00, 0xf0f0f0f0c0c0c0c, 0x3333333344444444, 0x5555555544444444], 1080880403444665344, 71777214291247308, 1085102592520621068, 3)

def group849_0States : List Position := (readCodes 15 0x853b43743b62862932532731631531431730630530430).map (stepNumber 0xffffffffcccccccc nodeState849)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group849_0 : verifiedNodes 0xffffffffcccccccc target 6 group849_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 12 [5, 1088], .cut 9 [5, 1088], .cut 12 [5, 1088], .cut 9 [5, 1088], .cut 3 [68, 38, 1120], .cut 103 [5, 1088], .cut 3 [2116, 38, 1120], .cut 6 [3139, 38, 1120], .cut 1 [1091, 38, 1120], .cut 38 [5, 1088], .cut 41 [3139, 38, 1120], .cut 77 [2053, 1088], .cut 50 [5, 1088], .cut 1 [67, 38, 1120], .cut 38 [5, 1088]] (by decide +kernel)

def nodeState850 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x3333333344444444, 0x3f333f334c444c44, 0x5555555544444444], 4554053137757129796, 1080880403444665344, 3689348815028241476, 1)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound850 : excluded 0xffffffffcccccccc target 6 nodeState850 :=
  joinSelected (ps := []) (codes := (readCodes 33 0x926bb0926bb069c69c926a6b8234d80870874d84d80870874d84d80870874d8ba77977974dc1d878f78f1d80e49079070e4)) (by decide) (by decide) (by decide +kernel) (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro)

def group849_1States : List Position := (readCodes 1 0xa53).map (stepNumber 0xffffffffcccccccc nodeState849)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group849_1 : verifiedNodes 0xffffffffcccccccc target 6 group849_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 38 [5, 1088]] (by decide +kernel)

def nodeState851 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x3033303340444044, 0x3333333344444444, 0x5555555544444444], 3473172734312464452, 1080880403444665344, 3689348815028241476, 3)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound851 : excluded 0xffffffffcccccccc target 6 nodeState851 :=
  joinSelected (ps := []) (codes := (readCodes 33 0x69c69c926a6b926bb0926bb08234d80870874d84d80870874d84d808708728f4dc7977974dc1d878f78f1d80e49079070e4)) (by decide) (by decide) (by decide +kernel) (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro)

def group849_2States : List Position := (readCodes 4 0xb63a63963863).map (stepNumber 0xffffffffcccccccc nodeState849)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group849_2 : verifiedNodes 0xffffffffcccccccc target 6 group849_2States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 26 [5, 1088], .cut 104 [2053, 1088], .cut 46 [3232, 1088], .cut 26 [5, 1088]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound849 : excluded 0xffffffffcccccccc target 7 nodeState849 :=
  joinSelected (ps := (group849_0States ++ ([nodeState850] ++ (group849_1States ++ ([nodeState851] ++ (group849_2States ++ [])))))) (codes := (readCodes 114 0x8649261c7823bb01c7823926823864bb08634d8e3a4d8087926087087e3a0874d89264d84d88234d80879270870878230874d89274d8000e3ae3a000926926000e3ae3a000926926000a2ba2b000823823000a2ba2b00082382300000028f000926926797b2e797797926797000b2eb26ba7823823797a2b797797823797ba7a2bb270000004dc78f00078f2dc0002dc2dc0002dc78f00078f9070009072ec0002ec2ec0002ec907000907)) (by decide) (by decide) (by decide +kernel) (verified_append group849_0 (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState850] from ⟨nodeBound850, True.intro⟩) (verified_append group849_1 (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState851] from ⟨nodeBound851, True.intro⟩) (verified_append group849_2 (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro))))))

end Rowsffffffffcccccccch11

end SixInput128114
