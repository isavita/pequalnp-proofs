import RowSlice0409

namespace SixInput128114
open SynthesisBounds TableRestriction

namespace Rowsffffffffcccccccch11
def group0_5States : List Position := (readCodes 11 0xc51f41e41d41c41f31e31d31c31f21e21).map (stepNumber 0xffffffffcccccccc nodeState0)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group0_5 : verifiedNodes 0xffffffffcccccccc target 9 group0_5States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 3 [], .cut 3 [], .cut 6 [], .cut 13 [], .cut 6 [], .cut 6 [], .cut 48 [], .cut 48 [], .cut 19 [], .cut 48 [], .cut 33 []] (by decide +kernel)

def nodeState1018 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x3333333300000000, 0x5555555544444444, 0x5555ffff4444cccc], 6149102338071383244, 281470681795788, 6148914690950186052, 1)

def group1018_0States : List Position := (readCodes 16 0xc32f61b61761f51b51e51651f60760e60660d60560c60460).map (stepNumber 0xffffffffcccccccc nodeState1018)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group1018_0 : verifiedNodes 0xffffffffcccccccc target 8 group1018_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 0 [], .cut 45 [], .cut 36 [], .cut 36 [2176], .cut 0 [], .cut 0 [1028], .cut 36 [], .cut 45 [], .cut 15 [], .cut 15 [], .cut 34 [], .cut 34 [], .cut 1 [3076], .cut 34 [], .cut 34 [], .cut 50 [1028]] (by decide +kernel)

def nodeState1019 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0xfff0fff0ccc0ccc, 0x3333333300000000, 0x5555555544444444, 0x5555ffff4444cccc], 1152657617735912652, 71777214291247308, 1085102592520621068, 1)

def group1019_0States : List Position := (readCodes 25 0xa72672272972572172472a62962b42742b32632741a41641241941541141441740640540440).map (stepNumber 0xffffffffcccccccc nodeState1019)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group1019_0 : verifiedNodes 0xffffffffcccccccc target 7 group1019_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 51 [1028], .cut 9 [1028], .cut 141 [2117], .cut 9 [1028], .cut 3 [68, 1061], .cut 13 [1028], .cut 13 [1028], .cut 13 [2146, 1061], .cut 3 [2116, 1061], .cut 3 [2116, 1061], .cut 4 [1091, 1061], .cut 13 [1028], .cut 8 [1028], .cut 38 [1028], .cut 1 [3139, 1061], .cut 38 [1028], .cut 96 [1091], .cut 56 [1091, 1061], .cut 3 [3, 1124], .cut 45 [1091], .cut 80 [1027], .cut 45 [1091], .cut 3 [2051, 1124], .cut 3 [2051, 1124], .cut 56 [1091, 1061]] (by decide +kernel)

def group1019_1States : List Position := (readCodes 4 0x563b43743772).map (stepNumber 0xffffffffcccccccc nodeState1019)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group1019_1 : verifiedNodes 0xffffffffcccccccc target 7 group1019_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 80 [1027], .cut 1 [2115, 1061], .cut 8 [1028], .cut 27 [1091, 3109]] (by decide +kernel)

def nodeState1020 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0xfff0fff0ccc0ccc, 0x3333333300000000, 0x5050505040404040, 0x5555ffff4444cccc], 5787213826776645696, 1085102592520621068, 6148914690950186052, 3)

def group1020_0States : List Position := (readCodes 1 0x54).map (stepNumber 0xffffffffcccccccc nodeState1020)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group1020_0 : verifiedNodes 0xffffffffcccccccc target 6 group1020_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 1 [3074, 1061]] (by decide +kernel)

def nodeState1021 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xccc0ccc0ccc0ccc, 0xf0f0f0f0c0c0c0c, 0x5050505040404040, 0x5555ffff4444cccc], 922126094231669964, 1152657617735912652, 3689348813882916864, 2)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound1021 : excluded 0xffffffffcccccccc target 6 nodeState1021 :=
  joinSelected (ps := []) (codes := (readCodes 25 0x7a069c82369cc341c73cf1c73cf4d88234d88267977974dc82b78fc2382378f9079070a3b0f)) (by decide) (by decide) (by decide +kernel) (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro)

def group1020_1States : List Position := (readCodes 2 0x274074).map (stepNumber 0xffffffffcccccccc nodeState1020)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group1020_1 : verifiedNodes 0xffffffffcccccccc target 6 group1020_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 38 [3074], .cut 27 [3076]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound1020 : excluded 0xffffffffcccccccc target 7 nodeState1020 :=
  joinSelected (ps := (group1020_0States ++ ([nodeState1021] ++ (group1020_1States ++ [])))) (codes := (readCodes 38 0x7a0c3469c82369c8231c79261c769c00069c0001c73cf1c73cf82300082300049849869c4d80871c73cf1c73cf1c778f1c71d71c7b8f1c70a3)) (by decide) (by decide) (by decide +kernel) (verified_append group1020_0 (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState1021] from ⟨nodeBound1021, True.intro⟩) (verified_append group1020_1 (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro))))

def group1019_2States : List Position := (readCodes 8 0x954854454054773673573473).map (stepNumber 0xffffffffcccccccc nodeState1019)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group1019_2 : verifiedNodes 0xffffffffcccccccc target 7 group1019_2States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 6 [2, 1124], .cut 27 [1091], .cut 6 [2050, 1124], .cut 27 [1091], .cut 1 [1028], .cut 1 [1091, 1061], .cut 1 [1028], .cut 1 [1091, 1061]] (by decide +kernel)

def nodeState1022 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xccc0ccc0ccc0ccc, 0xf0f0f0f0c0c0c0c, 0x5555555544444444, 0x5555ffff4444cccc], 922126094231669964, 1152657617735912652, 3689348813882916864, 2)

def group1022_0States : List Position := (readCodes 3 0x931730530).map (stepNumber 0xffffffffcccccccc nodeState1022)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group1022_0 : verifiedNodes 0xffffffffcccccccc target 6 group1022_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 9 [1028], .cut 9 [1061, 1061], .cut 47 [1091, 2112]] (by decide +kernel)

def nodeState1023 : Position := ([0xcccccccc, 0xf3330000c000, 0xff00ff00cc00cc, 0xccc0ccc0ccc0ccc, 0xf0f0f0f0c0c0c0c, 0x5555555544444444, 0x5555ffff4444cccc], 267400368930816, 281470681795788, 922126094231669964, 2)

def group1023_0States : List Position := (readCodes 1 0x121).map (stepNumber 0xffffffffcccccccc nodeState1023)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group1023_0 : verifiedNodes 0xffffffffcccccccc target 5 group1023_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 6 [1124, 1124, 2144, 1127]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound1023 : excluded 0xffffffffcccccccc target 6 nodeState1023 :=
  joinSelected (ps := (group1023_0States ++ [])) (codes := (readCodes 55 0x29c0d80870871d84d80870870c71d8c231d8c741c73cf1c73cf087c230878661d80dc1d82dc1c73cf1c73cf0874dc0872877877874dcc2b3e03cf1c73cf1c778f08786608782378f4dc00078f78fb0f78f0a3)) (by decide) (by decide) (by decide +kernel) (verified_append group1023_0 (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro))

def group1022_1States : List Position := (readCodes 3 0x663563463).map (stepNumber 0xffffffffcccccccc nodeState1022)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group1022_1 : verifiedNodes 0xffffffffcccccccc target 6 group1022_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 38 [2083], .cut 45 [1091, 2112], .cut 195 [1091, 2112]] (by decide +kernel)

def nodeState1024 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xccc0ccc0ccc0ccc, 0xf0f0f0f0c0c0c0c, 0x5111f3334000c000, 0x5555555544444444], 5841717593118916608, 922126094231669964, 6149102338071383244, 3)

def group1024_0States : List Position := (readCodes 2 0x252152).map (stepNumber 0xffffffffcccccccc nodeState1024)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group1024_0 : verifiedNodes 0xffffffffcccccccc target 5 group1024_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 38 [2083, 1061], .cut 48 [3169, 1124, 2144]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound1024 : excluded 0xffffffffcccccccc target 6 nodeState1024 :=
  joinSelected (ps := (group1024_0States ++ [])) (codes := (readCodes 25 0x3cf1c73cf1c74980870870c70878668660878234dc0000004dc1d878f78f1d80a3b0fb0f0a3)) (by decide) (by decide) (by decide +kernel) (verified_append group1024_0 (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro))

def group1022_2States : List Position := (readCodes 2 0xb65765).map (stepNumber 0xffffffffcccccccc nodeState1022)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group1022_2 : verifiedNodes 0xffffffffcccccccc target 6 group1022_2States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 1 [2052, 1124, 2144], .cut 15 [1091, 2112]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound1022 : excluded 0xffffffffcccccccc target 7 nodeState1022 :=
  joinSelected (ps := (group1022_0States ++ ([nodeState1023] ++ (group1022_1States ++ ([nodeState1024] ++ (group1022_2States ++ [])))))) (codes := (readCodes 75 0x69cc74000c74823000823823000823c74000c748641c71c78233cf3cf8231c71c78643cf3cf92708708782386628f823087087927866866c7a8237974dca2b7974dc8234dcc7aa2b82b78f82378f000c33c2300082382378fc3378fb0f0009070a38239070a30000a3b0f823b0f)) (by decide) (by decide) (by decide +kernel) (verified_append group1022_0 (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState1023] from ⟨nodeBound1023, True.intro⟩) (verified_append group1022_1 (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState1024] from ⟨nodeBound1024, True.intro⟩) (verified_append group1022_2 (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro))))))

end Rowsffffffffcccccccch11

end SixInput128114
