import RowSlice0415

namespace SixInput128114
open SynthesisBounds TableRestriction

namespace Rowsffffffffcccccccch11
def nodeState1054 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xccc0ccc00000000, 0xf0f0f0f0c0c0c0c, 0x5111511140004000, 0x5555555544444444], 5841539326206296064, 922126094231669964, 6148914690950186052, 3)

def group1054_0States : List Position := (readCodes 2 0x254252).map (stepNumber 0xffffffffcccccccc nodeState1054)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group1054_0 : verifiedNodes 0xffffffffcccccccc target 5 group1054_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 64 [1091, 2112, 3079], .cut 64 [1091, 2112, 3079]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound1054 : excluded 0xffffffffcccccccc target 6 nodeState1054 :=
  joinSelected (ps := (group1054_0States ++ [])) (codes := (readCodes 22 0x3cf4980870870c708700028f0878234dc0007977971d878f78f1d81e6b0f907907)) (by decide) (by decide) (by decide +kernel) (verified_append group1054_0 (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound1043 : excluded 0xffffffffcccccccc target 7 nodeState1043 :=
  joinSelected (ps := (group1043_0States ++ ([nodeState1044] ++ (group1043_1States ++ ([nodeState1046] ++ ([nodeState1047] ++ (group1043_2States ++ (group1043_3States ++ ([nodeState1048] ++ (group1043_4States ++ ([nodeState1050] ++ (group1043_5States ++ ([nodeState1052] ++ ([nodeState1053] ++ (group1043_6States ++ ([nodeState1054] ++ [])))))))))))))))) (codes := (readCodes 198 0x4d869c4980871c708708769c0874d81c70c70001c71c70003cf3cf0001c71c70003cf3cf00008708700086628f0000870870008668660000000000001c71c70000000000001c71c70000000000000870870000000000000870870000008234dc1c71c70003cf3cf0001c71c74dc3cf3cf0000870874dca6e4dc4dc087087000a6e287c7a0007974dc0007974dc0004dcc7a000c7a4dc0004dc0000000000000000004dc0004dc1d81c71c778f69c78f78f1c71c71d869c1d778f0870872dc4970972dc08708778f49748778f00078f1d80001d81d80001d878f00078f78f00078f00000000000000000078f00078f78f00078f1d84dc1d81d80001d878f4dc78f3ee1c71c7b0f926b0fb0f1c71c73ee926f20b0f087087000866866000087087b0f866a0f0000000a3)) (by decide) (by decide) (by decide +kernel) (verified_append group1043_0 (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState1044] from ⟨nodeBound1044, True.intro⟩) (verified_append group1043_1 (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState1046] from ⟨nodeBound1046, True.intro⟩) (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState1047] from ⟨nodeBound1047, True.intro⟩) (verified_append group1043_2 (verified_append group1043_3 (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState1048] from ⟨nodeBound1048, True.intro⟩) (verified_append group1043_4 (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState1050] from ⟨nodeBound1050, True.intro⟩) (verified_append group1043_5 (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState1052] from ⟨nodeBound1052, True.intro⟩) (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState1053] from ⟨nodeBound1053, True.intro⟩) (verified_append group1043_6 (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState1054] from ⟨nodeBound1054, True.intro⟩) (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro))))))))))))))))

def group1042_1States : List Position := (readCodes 1 0xc31).map (stepNumber 0xffffffffcccccccc nodeState1042)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group1042_1 : verifiedNodes 0xffffffffcccccccc target 7 group1042_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 102 [2082]] (by decide +kernel)

def nodeState1055 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xccc0ccc0ccc0ccc, 0xcccffff0ccccccc, 0xf0f0f0f0c0c0c0c, 0x5555555544444444], 922393494600600780, 281470681795788, 922126094231669964, 1)

def group1055_0States : List Position := (readCodes 25 0x854b43743a62962b52852742642542442a61961b41741b31631b40740340640540840440040).map (stepNumber 0xffffffffcccccccc nodeState1055)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group1055_0 : verifiedNodes 0xffffffffcccccccc target 6 group1055_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 13 [2146, 1088], .cut 13 [2146, 1088], .cut 43 [1091, 2112], .cut 7 [1091, 2112], .cut 13 [2146, 1088], .cut 7 [1091, 2112], .cut 7 [1091, 2112], .cut 43 [1091, 2112], .cut 43 [1091, 2112], .cut 82 [1091, 64], .cut 87 [3140, 3170], .cut 82 [1091, 64], .cut 47 [1091, 2112], .cut 15 [1091, 2112, 1030], .cut 48 [1091, 2112], .cut 48 [1091, 2112, 1030], .cut 1 [3108, 1124, 2144], .cut 146 [2082, 1029], .cut 8 [3137, 1029], .cut 38 [2083, 1029], .cut 77 [2083, 1029], .cut 56 [1091, 2112, 1030], .cut 105 [2116, 2115], .cut 43 [1091, 2112], .cut 48 [1091, 2112]] (by decide +kernel)

def group1055_1States : List Position := (readCodes 5 0x964864b54a54954).map (stepNumber 0xffffffffcccccccc nodeState1055)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group1055_1 : verifiedNodes 0xffffffffcccccccc target 6 group1055_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 48 [1091, 2112, 1030], .cut 8 [2116, 3170], .cut 48 [1091, 2112], .cut 34 [1091, 2112], .cut 45 [1091, 2112]] (by decide +kernel)

def nodeState1056 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0x888aaaa08888888, 0xccc0ccc0ccc0ccc, 0xf0f0f0f0c0c0c0c, 0x5555555544444444], 614928996400400520, 922393494600600780, 6148914690950186052, 2)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound1056 : excluded 0xffffffffcccccccc target 6 nodeState1056 :=
  joinSelected (ps := []) (codes := (readCodes 25 0x4d80870874d81c74d80874d8087864823864823c7a4dc4dcc7a78f1d81d878fb0f0e40e4b0f)) (by decide) (by decide) (by decide +kernel) (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro)

def group1055_2States : List Position := (readCodes 1 0xb64).map (stepNumber 0xffffffffcccccccc nodeState1055)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group1055_2 : verifiedNodes 0xffffffffcccccccc target 6 group1055_2States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 34 [1091, 2112]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound1055 : excluded 0xffffffffcccccccc target 7 nodeState1055 :=
  joinSelected (ps := (group1055_0States ++ (group1055_1States ++ ([nodeState1056] ++ (group1055_2States ++ []))))) (codes := (readCodes 156 0x4d869c4980871c708708769c0874d81c70c70001c71c70007a07a00001c71c70007a07a0000087087000c76c76000087087000c76c768641c71c78233cf3cf8231c71c78643cf3cf92708708782386628f823087087927866866000000c334dc1c71c70003cf3cf0001c71c74dc3cf3cf0000870874dca6e4dc4dc087087000a6e287c7a000c7a4dc0004dc4dc0004dcc7a000c7ac7a8238234dca2b4dc4dc8234dcc7aa2b82b1d81c71c700069c29c0001c71c71d869c1d71d80870872dc4970972dc0870871d849748700000078f0008238231d80001d8000000000b0f000b0fb0f000b0f000000000)) (by decide) (by decide) (by decide +kernel) (verified_append group1055_0 (verified_append group1055_1 (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState1056] from ⟨nodeBound1056, True.intro⟩) (verified_append group1055_2 (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro)))))

def nodeState1057 : Position := ([0xcccccccc, 0xf3330000c000, 0xffff0000cccc, 0xff00ff00cc00cc, 0xccc0ccc0ccc0ccc, 0xf0f0f0f0c0c0c0c, 0x5555555544444444], 267400368930816, 281470681795788, 922126094231669964, 2)

def group1057_0States : List Position := (readCodes 25 0x742b61a61961861b51a51951851941541b31731331a31931531131831b21721710610510410).map (stepNumber 0xffffffffcccccccc nodeState1057)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group1057_0 : verifiedNodes 0xffffffffcccccccc target 6 group1057_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 4 [1091, 2112], .cut 2 [1091, 2112], .cut 4 [1091, 2112], .cut 2 [1091, 2112], .cut 208 [1091, 2112], .cut 105 [68, 2115], .cut 1 [36, 1124, 2144], .cut 6 [1124, 1124, 2144], .cut 227 [1091, 2112], .cut 6 [1124, 1124, 2144], .cut 19 [1091, 2112, 2054], .cut 48 [3169, 1124, 2144], .cut 19 [1091, 2112, 2054], .cut 48 [3169, 1124, 2144], .cut 43 [1091, 2112], .cut 87 [3137, 1125], .cut 48 [65, 1124, 2144], .cut 3 [1091, 2112, 1158], .cut 19 [1091, 2112, 2054], .cut 48 [1091, 2112, 3203], .cut 33 [1091, 2112], .cut 15 [1091, 2112], .cut 15 [1091, 2112], .cut 33 [1091, 2112], .cut 126 [65, 2053]] (by decide +kernel)

def group1057_1States : List Position := (readCodes 1 0xb42).map (stepNumber 0xffffffffcccccccc nodeState1057)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group1057_1 : verifiedNodes 0xffffffffcccccccc target 6 group1057_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 126 [65, 2053]] (by decide +kernel)

def nodeState1058 : Position := ([0xcccccccc, 0xf3330000c000, 0xff00ff00cc00cc, 0xccc0ccc0ccc0ccc, 0xf0f0f0f0c0c0c0c, 0x5555555544444444, 0x5555ffff4444cccc], 6149102338071383244, 281470681795788, 6148914690950186052, 1)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound1058 : excluded 0xffffffffcccccccc target 6 nodeState1058 :=
  joinSelected (ps := []) (codes := (readCodes 42 0x29c0d80870871d84d80870870c71d8c231d8c741c73cf1c73cf087c230878661d80dc1d82dc1c73cf1c73cf0874dc0872877877874dcc2b3e01d8b0fb0f4e4)) (by decide) (by decide) (by decide +kernel) (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro)

def group1057_2States : List Position := (readCodes 5 0xa63963b53853a62).map (stepNumber 0xffffffffcccccccc nodeState1057)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group1057_2 : verifiedNodes 0xffffffffcccccccc target 6 group1057_2States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 15 [1091, 2112, 2054], .cut 8 [3137, 2053], .cut 38 [2083, 2053], .cut 77 [2083, 2053], .cut 56 [1091, 2112, 2054]] (by decide +kernel)

end Rowsffffffffcccccccch11

end SixInput128114
