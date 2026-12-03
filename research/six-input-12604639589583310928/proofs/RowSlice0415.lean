import RowSlice0414

namespace SixInput128114
open SynthesisBounds TableRestriction

namespace Rowsffffffffcccccccch11
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound1046 : excluded 0xffffffffcccccccc target 6 nodeState1046 :=
  joinSelected (ps := (group1046_0States ++ [])) (codes := (readCodes 50 0x4980870870c71c77a01c77a0087c76087c768631c78231c7923087823087c331c73c71c71cf08708f0872877977974dcc7a4dca238234dc1c729c1c71d708709708748778fd17907907000)) (by decide) (by decide) (by decide +kernel) (verified_append group1046_0 (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro))

def nodeState1047 : Position := ([0xcccccccc, 0xf3330000c000, 0xffff0000cccc, 0xff00ff00cc00cc, 0xccc0ccc00000000, 0xf0f0f0f0c0c0c0c, 0x5555555544444444], 267400368930816, 281470681795788, 922126094231669964, 2)

def group1047_0States : List Position := (readCodes 2 0x331131).map (stepNumber 0xffffffffcccccccc nodeState1047)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group1047_0 : verifiedNodes 0xffffffffcccccccc target 5 group1047_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 6 [1124, 1124, 2144, 3080], .cut 48 [3169, 1124, 2144, 3080]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound1047 : excluded 0xffffffffcccccccc target 6 nodeState1047 :=
  joinSelected (ps := (group1047_0States ++ [])) (codes := (readCodes 50 0x4980870870c7c731c7c331c7d33087c330871c73cf1c73cf0874dc087287797e33c337971c729c1c71d70870970874873cf1c73cf1c786608728f08782300079700079778fd17b0f907907)) (by decide) (by decide) (by decide +kernel) (verified_append group1047_0 (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro))

def group1043_2States : List Position := (readCodes 25 0x353a53953553153853b43743a62962b52852742642542442732a32632232932532132432741).map (stepNumber 0xffffffffcccccccc nodeState1043)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group1043_2 : verifiedNodes 0xffffffffcccccccc target 6 group1043_2States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 126 [65, 3078], .cut 40 [3173, 1124, 2144], .cut 9 [2115, 1088], .cut 9 [2115, 1088], .cut 29 [1091, 64], .cut 40 [101, 1124, 2144], .cut 40 [101, 1124, 2144], .cut 8 [3137, 3078], .cut 8 [3137, 3078], .cut 40 [1091, 2112, 3079], .cut 1 [1091, 2112, 3079], .cut 1 [1091, 2112, 3079], .cut 8 [3137, 3078], .cut 8 [3137, 3078], .cut 38 [2083, 3078], .cut 77 [2083, 3078], .cut 56 [1091, 2112, 3079], .cut 51 [2082], .cut 8 [69, 3170], .cut 25 [3141, 1124, 2144], .cut 8 [3137], .cut 8 [3137, 3078], .cut 8 [3137], .cut 8 [3137], .cut 25 [69, 1124, 2144]] (by decide +kernel)

def group1043_3States : List Position := (readCodes 7 0xa63963563163863b53753).map (stepNumber 0xffffffffcccccccc nodeState1043)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group1043_3 : verifiedNodes 0xffffffffcccccccc target 6 group1043_3States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 29 [1091, 64], .cut 25 [69, 1124, 2144], .cut 72 [1091, 2112], .cut 36 [1091, 2112], .cut 29 [1091, 64], .cut 36 [1091, 2112], .cut 36 [1091, 2112]] (by decide +kernel)

def nodeState1048 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xccc0ccc0ccc0ccc, 0xf0f0f0f0c0c0c0c, 0x5111511144444444], 5841539326277862468, 922126094016970752, 6148914690950186052, 3)

def group1048_0States : List Position := (readCodes 4 0xb43843a52952).map (stepNumber 0xffffffffcccccccc nodeState1048)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group1048_0 : verifiedNodes 0xffffffffcccccccc target 5 group1048_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 77 [2083, 3078, 1088], .cut 193 [2082, 3078, 3136], .cut 25 [1091, 2112, 3079, 3168], .cut 24 [1091, 2112, 3079, 3168]] (by decide +kernel)

def nodeState1049 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x5111511144444444, 0x5ddd5ddd4ccc4ccc], 6763665420437966028, 922126094231669964, 5841539326277862468, 1)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound1049 : excluded 0xffffffffcccccccc target 5 nodeState1049 :=
  joinSelected (ps := []) (codes := (readCodes 21 0x3cf8630870878664980870870c786379779786b3e078f78f3e01e6907907863)) (by decide) (by decide) (by decide +kernel) (show verifiedNodes 0xffffffffcccccccc target 4 [] from True.intro)

def group1048_1States : List Position := (readCodes 1 0xa53).map (stepNumber 0xffffffffcccccccc nodeState1048)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group1048_1 : verifiedNodes 0xffffffffcccccccc target 5 group1048_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 51 [2082, 3104]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound1048 : excluded 0xffffffffcccccccc target 6 nodeState1048 :=
  joinSelected (ps := (group1048_0States ++ ([nodeState1049] ++ (group1048_1States ++ [])))) (codes := (readCodes 72 0x4d869c4980871c708708769c0874d81c70c78631c71c70003cf3cf0001c71c78633cf3cf00008708786386628f8630870870008668664dc1c71c70003cf3cf0001c71c74dc3cf3cf1d81c71c778f69c78f78f1c71c71d869c1d70e31c71c7b0f926b0fb0f1c71c70e3926f20)) (by decide) (by decide) (by decide +kernel) (verified_append group1048_0 (verified_append (show verifiedNodes 0xffffffffcccccccc target 5 [nodeState1049] from ⟨nodeBound1049, True.intro⟩) (verified_append group1048_1 (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro))))

def group1043_4States : List Position := (readCodes 1 0x763).map (stepNumber 0xffffffffcccccccc nodeState1043)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group1043_4 : verifiedNodes 0xffffffffcccccccc target 6 group1043_4States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 29 [1091, 64]] (by decide +kernel)

def nodeState1050 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xccc0ccc0ccc0ccc, 0xf0f0f0f0c0c0c0c, 0x5111511144444444, 0x5555555544444444], 5841539326277862468, 922126094016970752, 6148914690950186052, 3)

def group1050_0States : List Position := (readCodes 3 0x253252152).map (stepNumber 0xffffffffcccccccc nodeState1050)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group1050_0 : verifiedNodes 0xffffffffcccccccc target 5 group1050_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 26 [1091, 2112, 1093], .cut 8 [2051, 3170], .cut 38 [2083, 3078]] (by decide +kernel)

def nodeState1051 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x5111511144444444, 0x5ddd5ddd4ccc4ccc], 6763665420437966028, 922126094231669964, 6148914690950186052, 1)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound1051 : excluded 0xffffffffcccccccc target 5 nodeState1051 :=
  joinSelected (ps := []) (codes := (readCodes 21 0x3cf8630870878664980870870c786379779786b3e078f78f3e01e6907907863)) (by decide) (by decide) (by decide +kernel) (show verifiedNodes 0xffffffffcccccccc target 4 [] from True.intro)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound1050 : excluded 0xffffffffcccccccc target 6 nodeState1050 :=
  joinSelected (ps := (group1050_0States ++ ([nodeState1051] ++ []))) (codes := (readCodes 33 0x1c74d80870874d84d80870874d886386300086486400082382308728f0878664dc0000004dc1d878f78f1d80a3b0fb0f0e4)) (by decide) (by decide) (by decide +kernel) (verified_append group1050_0 (verified_append (show verifiedNodes 0xffffffffcccccccc target 5 [nodeState1051] from ⟨nodeBound1051, True.intro⟩) (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro)))

def group1043_5States : List Position := (readCodes 4 0xb54a54954854).map (stepNumber 0xffffffffcccccccc nodeState1043)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group1043_5 : verifiedNodes 0xffffffffcccccccc target 6 group1043_5States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 25 [1091, 2112, 3079], .cut 24 [1091, 2112, 3079], .cut 8 [3137, 3078], .cut 24 [1091, 2112, 3079]] (by decide +kernel)

def nodeState1052 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0x444044404440444, 0xccc0ccc00000000, 0xf0f0f0f0c0c0c0c, 0x5555555544444444], 307375364743889988, 922126094231669964, 6148914690950186052, 0)

def group1052_0States : List Position := (readCodes 5 0x143132231131130).map (stepNumber 0xffffffffcccccccc nodeState1052)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group1052_0 : verifiedNodes 0xffffffffcccccccc target 5 group1052_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 65 [1029, 1094], .cut 34 [1091, 2112, 3079], .cut 33 [1091, 2112, 3079], .cut 26 [1091, 2112, 3079], .cut 36 [1091, 2112, 2112]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound1052 : excluded 0xffffffffcccccccc target 6 nodeState1052 :=
  joinSelected (ps := (group1052_0States ++ [])) (codes := (readCodes 25 0x4d80870872cf1c708728f0874d88238230008647977970004dc78f00000078f907907000b0f)) (by decide) (by decide) (by decide +kernel) (verified_append group1052_0 (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro))

def nodeState1053 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xccc0ccc00000000, 0xf0f0f0f0c0c0c0c, 0x5555555544444444, 0x5ddd5ddd4ccc4ccc], 6763665420437966028, 922126094231669964, 6148914690950186052, 1)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound1053 : excluded 0xffffffffcccccccc target 6 nodeState1053 :=
  joinSelected (ps := []) (codes := (readCodes 22 0x3cf8660870878664980870870c7864c7a797797c7a3e078f78f3e01e69079073ee)) (by decide) (by decide) (by decide +kernel) (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro)

def group1043_6States : List Position := (readCodes 1 0xa64).map (stepNumber 0xffffffffcccccccc nodeState1043)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group1043_6 : verifiedNodes 0xffffffffcccccccc target 6 group1043_6States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 38 [2083, 3078]] (by decide +kernel)

end Rowsffffffffcccccccch11

end SixInput128114
